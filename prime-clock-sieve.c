/*
 * Prime Clock Sieve, version 013
 *
 * Project origin: Pietro Onofri's Excel sheets treated the remainders of
 * successive integers as clocks and examined how their resets change
 * the sum of remainders. The subsequent experiments kept only
 * prime-period clocks and used p*p as the activation point.
 *
 * This program turns the clock idea into scheduled composite markings.
 * It uses established segmented sieving, a modulo-30 wheel, and the
 * fact that a composite with least prime factor p > cbrt(N) is a
 * product of two primes. The spreadsheet's K column motivated the
 * experiments; the production generator works with marking events.
 */
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) && (defined(__x86_64__) || defined(__i386__)) && !defined(DISABLE_AVX2)
#include <immintrin.h>
#define HAVE_AVX2_EXTRACTION 1
#else
#define HAVE_AVX2_EXTRACTION 0
#endif

#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#include <windows.h>
#endif

#ifndef USE_PREFIXES
#define USE_PREFIXES 1
#endif
#ifndef USE_DIRECT_CRLF
#define USE_DIRECT_CRLF 1
#endif

#define EXPERIMENTAL_LIMIT UINT64_C(10000000000)

enum {
    MAX_BLOCK_SIZE = 32768, CYCLE_THRESHOLD = 4096, LINE_BUFFER_SIZE = 65536,
    LAST_MASKED_PRIME = 43, BASE_SIEVE_BYTES = 6251, EXTRACTION_BYTES = 512
};
static const unsigned residues[] = {1, 7, 11, 13, 17, 19, 23, 29};
static const unsigned wheel_steps[] = {6, 4, 2, 4, 2, 4, 6, 2};
static uint8_t residue_bit[30];
typedef struct { unsigned primes[4]; size_t period; uint8_t *data; } MaskGroup;
static MaskGroup groups[] = {
    {{7, 11}, 0, NULL}, {{13, 17, 19}, 0, NULL}, {{23, 29, 31}, 0, NULL},
    {{37, 41, 43}, 0, NULL}
};
typedef struct {
    uint32_t next;
    uint16_t p;
    uint8_t phase, residue_class;
    uint16_t step[8], distance[8];
} CompactClock;
static uint8_t class_bit[30][8];

static const char *line_ending = "\n";
static unsigned line_ending_length = 1;

static void prepare_stdout(void)
{
#if defined(_WIN32) && USE_DIRECT_CRLF
    // NUL is a character device, but it is not a console.
    const int fd = _fileno(stdout);
    DWORD mode;
    const intptr_t handle = _get_osfhandle(fd);
    if (handle != -1 && !GetConsoleMode((HANDLE)handle, &mode) && _setmode(fd, _O_BINARY) != -1) {
        line_ending = "\r\n";
        line_ending_length = 2;
    }
#endif
}

static void print_line(const char *text)
{
    fputs(text, stdout);
    fputs(line_ending, stdout);
}

static int read_limit(uint64_t *limit)
{
    char line[128];
    for (;;) {
        fputs("Find primes up to which number? ", stdout);
        fflush(stdout);
        if (!fgets(line, sizeof line, stdin)) {
            return 0;
        }
        if (!strchr(line, '\n') && !feof(stdin)) {
            int character;
            do {
                character = getchar();
            } while (character != '\n' && character != EOF);
        } else {
            char *start = line;
            while (isspace((unsigned char)*start)) {
                ++start;
            }
            if (isdigit((unsigned char)*start)) {
                char *end;
                errno = 0;
                uintmax_t value = strtoumax(start, &end, 10);
                while (isspace((unsigned char)*end)) {
                    ++end;
                }
                if (errno == 0 && *end == '\0' && value <= EXPERIMENTAL_LIMIT) {
                    *limit = (uint64_t)value;
                    return 1;
                }
            }
        }
        print_line("Enter an integer from 0 to 10000000000.");
    }
}

static int prepare_masks(uint64_t limit)
{
    for (unsigned i = 0; i < 8; i++) residue_bit[residues[i]] = (uint8_t)(1u << i);
    for (unsigned c = 0; c < 8; c++)
        for (unsigned i = 0; i < 8; i++)
            class_bit[residues[c]][i] = residue_bit[(residues[c] * residues[i]) % 30];
    for (size_t g = 0; g < sizeof groups / sizeof *groups; g++) {
        MaskGroup *group = &groups[g];
        size_t period = 1;
        for (unsigned i = 0; group->primes[i] && group->primes[i] * group->primes[i] <= limit; i++)
            period *= group->primes[i];
        if (period == 1) continue;
        group->period = period;
        group->data = calloc(period + MAX_BLOCK_SIZE, 1);
        if (!group->data) return 0;
        for (unsigned i = 0; group->primes[i] && group->primes[i] * group->primes[i] <= limit; i++) {
            const unsigned p = group->primes[i];
            for (size_t n = p; n < 30 * period; n += p)
                group->data[n / 30] |= residue_bit[n % 30];
        }
        for (size_t i = 0; i < MAX_BLOCK_SIZE; i++)
            group->data[period + i] = group->data[i % period];
    }
    return 1;
}

static unsigned integer_square_root(uint64_t limit)
{
    unsigned low = 0, high = 100001;
    while (high - low > 1) {
        const unsigned middle = low + (high - low) / 2;
        if ((uint64_t)middle * middle <= limit) low = middle;
        else high = middle;
    }
    return low;
}

static int marked_in_base(const uint8_t *composites, unsigned odd)
{
    return (composites[odd >> 4] & (1u << ((odd >> 1) & 7))) != 0;
}

typedef struct {
    uint64_t next;
    uint32_t index, p;
} Semiprime;

static unsigned cube_root_threshold(uint64_t limit)
{
    unsigned low = 0, high = 4096;
    while (high - low > 1) {
        const unsigned middle = low + (high - low) / 2;
        if ((uint64_t)middle * middle * middle <= limit) low = middle;
        else high = middle;
    }
    const unsigned threshold = low + 1;
    return threshold < 47 ? 47 : threshold;
}

static uint32_t *prepare_cofactors(uint32_t minimum, uint32_t maximum, uint32_t *count)
{
    *count = 0;
    if (minimum > maximum) return NULL;
    uint8_t *composite = calloc((size_t)(maximum >> 1) + 1, 1);
    if (!composite) return NULL;
    for (uint32_t p = 3; p * p <= maximum; p += 2)
        if (!composite[p >> 1])
            for (uint32_t n = p * p; n <= maximum; n += 2 * p) composite[n >> 1] = 1;
    for (uint32_t n = minimum | 1u; n <= maximum; n += 2)
        if (!composite[n >> 1]) ++*count;
    uint32_t *list = malloc(*count * sizeof *list);
    if (list) {
        uint32_t i = 0;
        for (uint32_t n = minimum | 1u; n <= maximum; n += 2)
            if (!composite[n >> 1]) list[i++] = n;
    }
    free(composite);
    return list;
}

static int prepare_compact_clocks(uint64_t limit, unsigned threshold, CompactClock **clocks,
                             size_t *count, Semiprime **semiprime, size_t *semiprime_count,
                             uint32_t **cofactors, uint32_t *cofactor_count)
{
    *count = 0;
    *clocks = NULL;
    const unsigned root = integer_square_root(limit);
    if (root <= LAST_MASKED_PRIME) return 1;

    // One bit per odd number through the square root. This table is temporary.
    uint8_t composite[BASE_SIEVE_BYTES] = {0};
    for (unsigned p = 3; p * p <= root; p += 2)
        if (!marked_in_base(composite, p))
            for (unsigned n = p * p; n <= root; n += 2 * p)
                composite[n >> 4] |= (uint8_t)(1u << ((n >> 1) & 7));

    for (unsigned p = LAST_MASKED_PRIME + 2; p <= root; p += 2)
        if (!marked_in_base(composite, p)) {
            if (p < threshold) ++*count;
            else ++*semiprime_count;
        }
    if (*count) {
        *clocks = malloc(*count * sizeof **clocks);
        if (!*clocks) return 0;
    }
    if (*semiprime_count) {
        *semiprime = malloc(*semiprime_count * sizeof **semiprime);
        *cofactors = prepare_cofactors(threshold, (uint32_t)(limit / threshold), cofactor_count);
        if (!*semiprime || !*cofactors) return 0;
    }

    size_t number = 0, semiprime_index = 0;
    uint32_t index = 0;
    for (unsigned p = LAST_MASKED_PRIME + 2; p <= root; p += 2) {
        if (marked_in_base(composite, p)) continue;
        if (p >= threshold) {
            while (index < *cofactor_count && (*cofactors)[index] < p) index++;
            if (index == *cofactor_count) return 0;
            (*semiprime)[semiprime_index++] = (Semiprime){(uint64_t)p * p, index, p};
            continue;
        }
        const unsigned remainder = p % 30;
        CompactClock *o = &(*clocks)[number++];
        o->p = (uint16_t)p;
        o->residue_class = (uint8_t)remainder;
        o->next = p * p / 30;
        o->phase = 0;
        for (unsigned i = 0; i < 8; i++) {
            const unsigned product = p * residues[i];
            o->step[i] = (uint16_t)((product % 30 + p * wheel_steps[i]) / 30);
            o->distance[i] = (uint16_t)(product / 30 - p / 30);
            if (residues[i] == remainder) o->phase = (uint8_t)i;
        }
    }
    return 1;
}

static void mark_compact_clock(uint8_t *block, uint32_t start, uint32_t end, CompactClock *o, int cycle)
{
    uint32_t n = o->next - start;
    const uint32_t length = end - start;
    unsigned phase = o->phase;
    const uint8_t *bit = class_bit[o->residue_class];
    if (cycle) {
        while (phase && n < length) {
            block[n] |= bit[phase];
            n += o->step[phase];
            phase = (phase + 1) & 7;
        }
        // The eight phases advance by p bytes and keep fixed spacing.
        if (!phase)
            while (n + o->distance[7] < length) {
                for (unsigned i = 0; i < 8; i++)
                    block[n + o->distance[i]] |= bit[i];
                n += o->p;
            }
    }
    while (n < length) {
        block[n] |= bit[phase];
        n += o->step[phase];
        phase = (phase + 1) & 7;
    }
    o->next = n + start;
    o->phase = (uint8_t)phase;
}

static const char decimal_pairs[] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static char *write_two_digits(char *destination, uint32_t number)
{
    memcpy(destination, decimal_pairs + 2 * number, 2);
    return destination + 2;
}

static char *write_four_digits(char *destination, uint32_t number)
{
    destination = write_two_digits(destination, number / 100);
    return write_two_digits(destination, number % 100);
}

static char *write_decimal(char *destination, uint64_t number)
{
    uint32_t tail = 0, mid = 0;
    unsigned groups = 0;
    // Write the leading group without padding, then write four-digit groups.
    if (number >= 10000) {
        tail = (uint32_t)(number % 10000);
        number /= 10000;
        groups = 1;
        if (number >= 10000) {
            mid = (uint32_t)(number % 10000);
            number /= 10000;
            groups = 2;
        }
    }
    if (number >= 100) {
        const uint32_t head = (uint32_t)(number / 100);
        if (head < 10) *destination++ = (char)('0' + head);
        else destination = write_two_digits(destination, head);
        destination = write_two_digits(destination, (uint32_t)(number % 100));
    } else if (number >= 10) {
        destination = write_two_digits(destination, (uint32_t)number);
    } else {
        *destination++ = (char)('0' + number);
    }
    if (groups == 2) destination = write_four_digits(destination, mid);
    if (groups != 0) destination = write_four_digits(destination, tail);
    memcpy(destination, line_ending, line_ending_length);
    return destination + line_ending_length;
}

#if HAVE_AVX2_EXTRACTION && USE_PREFIXES
enum { DECIMAL_BASE = 10000 };
static uint32_t suffixes[DECIMAL_BASE];

typedef struct {
    uint64_t base, limit;
    char text[8];
    size_t length;
} DecimalPrefix;

static void prepare_suffixes(void)
{
    for (uint32_t n = 0; n < DECIMAL_BASE; n++)
        write_four_digits((char *)&suffixes[n], n);
}

static char *write_batch(char *destination, uint64_t block_base,
                         const uint32_t *primes, size_t count, DecimalPrefix *prefix)
{
    size_t i = 0;
    while (i < count) {
        const uint64_t n = block_base + primes[i];
        if (n < DECIMAL_BASE) {
            destination = write_decimal(destination, n);
            i++;
            continue;
        }
        if (n >= prefix->limit) {
            const uint64_t head = n / DECIMAL_BASE;
            char text[12] = {0};
            char *end = write_decimal(text, head);
            prefix->base = head * DECIMAL_BASE;
            prefix->limit = prefix->base + DECIMAL_BASE;
            prefix->length = (size_t)(end - text) - line_ending_length;
            memcpy(prefix->text, text, sizeof prefix->text);
        }
        const size_t length = prefix->length;
        const uint64_t threshold = prefix->limit - block_base;
        do {
            const size_t tail = (size_t)(block_base + primes[i] - prefix->base);
            memcpy(destination, prefix->text, sizeof prefix->text);
            memcpy(destination + length, &suffixes[tail], sizeof suffixes[tail]);
            memcpy(destination + length + 4, line_ending, 2);
            destination += length + 4 + line_ending_length;
            i++;
        } while (i < count && primes[i] < threshold);
    }
    return destination;
}
#endif

static int append_line(char *lines, char **next_line, uint64_t number)
{
    const size_t used = (size_t)(*next_line - lines);
    if (used > LINE_BUFFER_SIZE - 12) {
        if (fwrite(lines, 1, used, stdout) != used) return 0;
        *next_line = lines;
    }
    *next_line = write_decimal(*next_line, number);
    return 1;
}

#if HAVE_AVX2_EXTRACTION
static uint32_t offsets[256][8];
static uint8_t bit_counts[256];

static void prepare_offsets(void)
{
    for (unsigned m = 1; m < 256; m++) {
        unsigned count = 0;
        for (unsigned b = 0; b < 8; b++)
            if (m & (1u << b)) offsets[m][count++] = residues[b];
        bit_counts[m] = (uint8_t)count;
    }
}

// The destination has space for eight integers per byte plus seven spare slots.
__attribute__((target("avx2")))
static size_t extract_avx2(const uint8_t *marked, uint32_t length,
                         uint32_t first_byte, uint32_t *primes)
{
    size_t count = 0;
    for (uint32_t i = 0; i < length; i++) {
        const unsigned candidates = (uint8_t)~marked[i];
        const __m256i base = _mm256_set1_epi32((int32_t)(30 * (first_byte + i)));
        const __m256i offset = _mm256_loadu_si256((const __m256i *)(const void *)offsets[candidates]);
        _mm256_storeu_si256((__m256i *)(void *)(primes + count), _mm256_add_epi32(base, offset));
        count += bit_counts[candidates];
    }
    return count;
}

__attribute__((target("popcnt")))
static unsigned count_block_popcnt(const uint8_t *block, uint32_t length)
{
    uint32_t i = 0;
    unsigned prime_count = 0;
    for (; i + 8 <= length; i += 8) {
        uint64_t word;
        memcpy(&word, block + i, sizeof word);
        prime_count += 64u - (unsigned)__builtin_popcountll(word);
    }
    for (; i < length; i++) prime_count += 8u - (unsigned)__builtin_popcount(block[i]);
    return prime_count;
}
#endif

static unsigned count_block_scalar(const uint8_t *block, uint32_t length)
{
    unsigned prime_count = 0;
    for (uint32_t i = 0; i < length; i++)
        prime_count += 8u - (unsigned)__builtin_popcount(block[i]);
    return prime_count;
}

static int list_primes(uint64_t limit, int count_only)
{
    if (limit < 2) {
        if (fprintf(stderr, "Primes: 0\n") < 0) return 0;
        if (!count_only) {
            fputs(line_ending, stdout);
            print_line("No primes found.");
        }
        return fflush(stdout) == 0 && !ferror(stdout);
    }

    const uint32_t total = (uint32_t)(limit / 30 + 1);
    uint64_t prime_count = 0;
    CompactClock *clocks = NULL;
    Semiprime *semiprimes = NULL;
    uint32_t *cofactors = NULL;
    size_t number = 0, semiprime_index = 0;
    uint32_t cofactor_count = 0;
    uint8_t block[MAX_BLOCK_SIZE];
    char lines[LINE_BUFFER_SIZE];
    char *next_output_line = lines;
    int success = 0;

    if (limit >= 7 && (!prepare_masks(limit) || !prepare_compact_clocks(limit, cube_root_threshold(limit), &clocks, &number,
                           &semiprimes, &semiprime_index, &cofactors, &cofactor_count))) {
        fputs("\nOut of memory.\n", stderr);
        goto end;
    }

    if (!count_only) printf("%sPrimes up to %" PRIu64 ":%s", line_ending, limit, line_ending);
    if (limit >= 2) { prime_count++; if (!count_only) print_line("2"); }
    if (limit >= 3) { prime_count++; if (!count_only) print_line("3"); }
    if (limit >= 5) { prime_count++; if (!count_only) print_line("5"); }
    if (limit < 7) {
        success = fflush(stdout) == 0 && !ferror(stdout);
        goto end;
    }

    size_t cyclic_clocks = 0;
    while (cyclic_clocks < number && clocks[cyclic_clocks].p < CYCLE_THRESHOLD) cyclic_clocks++;
#if HAVE_AVX2_EXTRACTION
    const int avx2 = __builtin_cpu_supports("avx2") != 0;
    const int popcnt = __builtin_cpu_supports("popcnt") != 0;
    if (avx2 && !count_only) prepare_offsets();
#if USE_PREFIXES
    DecimalPrefix prefix = {0};
    if (avx2 && !count_only) prepare_suffixes();
#endif
#endif

    size_t active_clocks = 0, active_semiprimes = 0;
    for (uint32_t start = 0; start < total; start += MAX_BLOCK_SIZE) {
        const uint32_t length = total - start < MAX_BLOCK_SIZE ? total - start : MAX_BLOCK_SIZE;
        const uint32_t block_end = start + length;
        if (groups[0].data)
            memcpy(block, groups[0].data + start % groups[0].period, length);
        else
            memset(block, 0, length);
        for (size_t g = 1; g < sizeof groups / sizeof *groups; g++) {
            if (!groups[g].data) break;
            const uint8_t *mask = groups[g].data + start % groups[g].period;
            for (uint32_t i = 0; i < length; i++) block[i] |= mask[i];
        }

        if (start == 0) {
            block[0] |= 1;  // Exclude the number 1.
            for (size_t g = 0; g < sizeof groups / sizeof *groups; g++)
                for (unsigned i = 0; groups[g].primes[i]; i++) {
                    const unsigned p = groups[g].primes[i];
                    if (p <= limit) block[p / 30] &= (uint8_t)~residue_bit[p % 30];
                }
        }
        if (block_end == total)
            for (unsigned i = 0; i < 8; i++)
                if (residues[i] > limit % 30) block[length - 1] |= (uint8_t)(1u << i);

        while (active_clocks < number && clocks[active_clocks].next < block_end) active_clocks++;
        const size_t cycle_end = cyclic_clocks < active_clocks ? cyclic_clocks : active_clocks;
        for (size_t i = 0; i < cycle_end; i++)
            if (clocks[i].next < block_end)
                mark_compact_clock(block, start, block_end, &clocks[i], 1);
        for (size_t i = cycle_end; i < active_clocks; i++)
            if (clocks[i].next < block_end)
                mark_compact_clock(block, start, block_end, &clocks[i], 0);

        // If p is the least prime factor and exceeds the cube root, its cofactor is prime.
        uint64_t integers_end = (uint64_t)block_end * 30;
        if (integers_end > (uint64_t)limit + 1) integers_end = (uint64_t)limit + 1;
        while (active_semiprimes < semiprime_index && semiprimes[active_semiprimes].next < integers_end)
            active_semiprimes++;
        for (size_t i = 0; i < active_semiprimes; i++) {
            Semiprime *semiprime = &semiprimes[i];
            uint64_t next = semiprime->next;
            if (next == 0 || next >= integers_end) continue;
            uint32_t index = semiprime->index;
            do {
                const uint64_t n = next;
                block[n / 30 - start] |= residue_bit[n % 30];
                if (++index == cofactor_count) {
                    next = 0;
                    break;
                }
                next = (uint64_t)semiprime->p * cofactors[index];
            } while (next < integers_end);
            semiprime->index = index;
            semiprime->next = next <= limit ? next : 0;
        }

        if (count_only) {
#if HAVE_AVX2_EXTRACTION
            if (popcnt) {
                prime_count += count_block_popcnt(block, length);
                continue;
            }
#endif
            prime_count += count_block_scalar(block, length);
            continue;
        }

#if HAVE_AVX2_EXTRACTION
        if (avx2) {
            uint32_t primes[EXTRACTION_BYTES * 8 + 7];
            for (uint32_t i = 0; i < length; i += EXTRACTION_BYTES) {
                const uint32_t block_residues = length - i;
                const uint32_t byte = block_residues < EXTRACTION_BYTES ? block_residues : EXTRACTION_BYTES;
                const size_t count = extract_avx2(block + i, byte, i, primes);
                // The buffer can hold the entire batch even with 11 bytes per line.
                const size_t used = (size_t)(next_output_line - lines);
                if (sizeof lines - used < count * 12 + 8) {
                    if (fwrite(lines, 1, used, stdout) != used) goto end;
                    next_output_line = lines;
                }
                prime_count += count;
                const uint64_t base = (uint64_t)start * 30;
#if USE_PREFIXES
                next_output_line = write_batch(next_output_line, base, primes, count, &prefix);
#else
                for (size_t p = 0; p < count; p++)
                    next_output_line = write_decimal(next_output_line, base + primes[p]);
#endif
            }
            continue;
        }
#endif
        for (uint32_t i = 0; i < length; i++) {
            unsigned candidates = (uint8_t)~block[i];
            while (candidates) {
                unsigned bit = (unsigned)__builtin_ctz(candidates);
                if (!append_line(lines, &next_output_line, (uint64_t)30 * (start + i) + residues[bit])) goto end;
                prime_count++;
                candidates &= candidates - 1;
            }
        }
    }
    const size_t remaining = (size_t)(next_output_line - lines);
    success = fwrite(lines, 1, remaining, stdout) == remaining
        && fflush(stdout) == 0 && !ferror(stdout);
end:
    if (success) fprintf(stderr, "Primes: %" PRIu64 "\n", prime_count);
    free(cofactors);
    free(semiprimes);
    free(clocks);
    for (size_t g = 0; g < sizeof groups / sizeof *groups; g++) free(groups[g].data);
    return success;
}

int main(int argc, char **argv)
{
    const int count_only = argc == 2 && (strcmp(argv[1], "--count") == 0 || strcmp(argv[1], "--conta") == 0);
    if (argc != 1 && !count_only) {
        fputs("Usage: prime-clock-sieve.exe [--count]\n", stderr);
        return EXIT_FAILURE;
    }
    prepare_stdout();
    uint64_t limit;
    if (!read_limit(&limit)) {
        return EXIT_FAILURE;
    }
    const int success = list_primes(limit, count_only);
#ifdef _WIN32
    if (_isatty(_fileno(stdin)) && _isatty(_fileno(stdout))) {
        fputs("\nPress Enter to close.", stdout);
        fflush(stdout);
        (void)getchar();
    }
#endif
    return success ? EXIT_SUCCESS : EXIT_FAILURE;
}
