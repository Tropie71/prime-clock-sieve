/*
 * Prime Clock Sieve, version 013
 *
 * Project origin: the author's Excel sheets treated the remainders of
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

#if defined(__GNUC__) && (defined(__x86_64__) || defined(__i386__)) && !defined(SENZA_AVX2)
#include <immintrin.h>
#define ESTRAZIONE_AVX2 1
#else
#define ESTRAZIONE_AVX2 0
#endif

#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#include <windows.h>
#endif

#ifndef USA_PREFISSI
#define USA_PREFISSI 1
#endif
#ifndef USA_CRLF_DIRETTO
#define USA_CRLF_DIRETTO 1
#endif

#define LIMITE_SPERIMENTALE UINT64_C(10000000000)

enum {
    MAX_BLOCCO = 32768, SOGLIA_CICLI = 4096, BUFFER_RIGHE = 65536,
    ULTIMO_PRIMO_MASCHERATO = 43, BYTE_CRIVELLO_BASE = 6251, BYTE_ESTRAZIONE = 512
};
static const unsigned residui[] = {1, 7, 11, 13, 17, 19, 23, 29};
static const unsigned salti[] = {6, 4, 2, 4, 2, 4, 6, 2};
static uint8_t bit_residuo[30];
typedef struct { unsigned primi[4]; size_t periodo; uint8_t *dati; } Gruppo;
static Gruppo gruppi[] = {
    {{7, 11}, 0, NULL}, {{13, 17, 19}, 0, NULL}, {{23, 29, 31}, 0, NULL},
    {{37, 41, 43}, 0, NULL}
};
typedef struct {
    uint32_t prossimo;
    uint16_t p;
    uint8_t fase, classe;
    uint16_t salto[8], distanza[8];
} OrologioCompatto;
static uint8_t bit_classe[30][8];

static const char *fine_riga = "\n";
static unsigned lunghezza_fine_riga = 1;

static void prepara_stdout(void)
{
#if defined(_WIN32) && USA_CRLF_DIRETTO
    // NUL è un dispositivo a caratteri ma non è una console.
    const int fd = _fileno(stdout);
    DWORD modo;
    const intptr_t handle = _get_osfhandle(fd);
    if (handle != -1 && !GetConsoleMode((HANDLE)handle, &modo) && _setmode(fd, _O_BINARY) != -1) {
        fine_riga = "\r\n";
        lunghezza_fine_riga = 2;
    }
#endif
}

static void riga_stdout(const char *testo)
{
    fputs(testo, stdout);
    fputs(fine_riga, stdout);
}

static int leggi_limite(uint64_t *limite)
{
    char riga[128];
    for (;;) {
        fputs("Fino a quale numero vuoi cercare i primi? ", stdout);
        fflush(stdout);
        if (!fgets(riga, sizeof riga, stdin)) {
            return 0;
        }
        if (!strchr(riga, '\n') && !feof(stdin)) {
            int carattere;
            do {
                carattere = getchar();
            } while (carattere != '\n' && carattere != EOF);
        } else {
            char *inizio = riga;
            while (isspace((unsigned char)*inizio)) {
                ++inizio;
            }
            if (isdigit((unsigned char)*inizio)) {
                char *fine;
                errno = 0;
                uintmax_t valore = strtoumax(inizio, &fine, 10);
                while (isspace((unsigned char)*fine)) {
                    ++fine;
                }
                if (errno == 0 && *fine == '\0' && valore <= LIMITE_SPERIMENTALE) {
                    *limite = (uint64_t)valore;
                    return 1;
                }
            }
        }
        riga_stdout("Inserisci un intero da 0 a 10000000000.");
    }
}

static int prepara_maschere(uint64_t limite)
{
    for (unsigned i = 0; i < 8; i++) bit_residuo[residui[i]] = (uint8_t)(1u << i);
    for (unsigned c = 0; c < 8; c++)
        for (unsigned i = 0; i < 8; i++)
            bit_classe[residui[c]][i] = bit_residuo[(residui[c] * residui[i]) % 30];
    for (size_t g = 0; g < sizeof gruppi / sizeof *gruppi; g++) {
        Gruppo *gruppo = &gruppi[g];
        size_t periodo = 1;
        for (unsigned i = 0; gruppo->primi[i] && gruppo->primi[i] * gruppo->primi[i] <= limite; i++)
            periodo *= gruppo->primi[i];
        if (periodo == 1) continue;
        gruppo->periodo = periodo;
        gruppo->dati = calloc(periodo + MAX_BLOCCO, 1);
        if (!gruppo->dati) return 0;
        for (unsigned i = 0; gruppo->primi[i] && gruppo->primi[i] * gruppo->primi[i] <= limite; i++) {
            const unsigned p = gruppo->primi[i];
            for (size_t n = p; n < 30 * periodo; n += p)
                gruppo->dati[n / 30] |= bit_residuo[n % 30];
        }
        for (size_t i = 0; i < MAX_BLOCCO; i++)
            gruppo->dati[periodo + i] = gruppo->dati[i % periodo];
    }
    return 1;
}

static unsigned radice_intera(uint64_t limite)
{
    unsigned basso = 0, alto = 100001;
    while (alto - basso > 1) {
        const unsigned medio = basso + (alto - basso) / 2;
        if ((uint64_t)medio * medio <= limite) basso = medio;
        else alto = medio;
    }
    return basso;
}

static int marcato_base(const uint8_t *composti, unsigned dispari)
{
    return (composti[dispari >> 4] & (1u << ((dispari >> 1) & 7))) != 0;
}

typedef struct {
    uint64_t prossimo;
    uint32_t indice, p;
} Semiprimo;

static unsigned soglia_cubica(uint64_t limite)
{
    unsigned basso = 0, alto = 4096;
    while (alto - basso > 1) {
        const unsigned medio = basso + (alto - basso) / 2;
        if ((uint64_t)medio * medio * medio <= limite) basso = medio;
        else alto = medio;
    }
    const unsigned soglia = basso + 1;
    return soglia < 47 ? 47 : soglia;
}

static uint32_t *prepara_cofattori(uint32_t minimo, uint32_t massimo, uint32_t *quanti)
{
    *quanti = 0;
    if (minimo > massimo) return NULL;
    uint8_t *composto = calloc((size_t)(massimo >> 1) + 1, 1);
    if (!composto) return NULL;
    for (uint32_t p = 3; p * p <= massimo; p += 2)
        if (!composto[p >> 1])
            for (uint32_t n = p * p; n <= massimo; n += 2 * p) composto[n >> 1] = 1;
    for (uint32_t n = minimo | 1u; n <= massimo; n += 2)
        if (!composto[n >> 1]) ++*quanti;
    uint32_t *lista = malloc(*quanti * sizeof *lista);
    if (lista) {
        uint32_t i = 0;
        for (uint32_t n = minimo | 1u; n <= massimo; n += 2)
            if (!composto[n >> 1]) lista[i++] = n;
    }
    free(composto);
    return lista;
}

static int prepara_compatti(uint64_t limite, unsigned soglia, OrologioCompatto **orologi,
                             size_t *quanti, Semiprimo **semi, size_t *quanti_semi,
                             uint32_t **cofattori, uint32_t *quanti_cofattori)
{
    *quanti = 0;
    *orologi = NULL;
    const unsigned radice = radice_intera(limite);
    if (radice <= ULTIMO_PRIMO_MASCHERATO) return 1;

    // Un bit per dispari fino alla radice. Questa tabella vive solo durante la preparazione.
    uint8_t composto[BYTE_CRIVELLO_BASE] = {0};
    for (unsigned p = 3; p * p <= radice; p += 2)
        if (!marcato_base(composto, p))
            for (unsigned n = p * p; n <= radice; n += 2 * p)
                composto[n >> 4] |= (uint8_t)(1u << ((n >> 1) & 7));

    for (unsigned p = ULTIMO_PRIMO_MASCHERATO + 2; p <= radice; p += 2)
        if (!marcato_base(composto, p)) {
            if (p < soglia) ++*quanti;
            else ++*quanti_semi;
        }
    if (*quanti) {
        *orologi = malloc(*quanti * sizeof **orologi);
        if (!*orologi) return 0;
    }
    if (*quanti_semi) {
        *semi = malloc(*quanti_semi * sizeof **semi);
        *cofattori = prepara_cofattori(soglia, (uint32_t)(limite / soglia), quanti_cofattori);
        if (!*semi || !*cofattori) return 0;
    }

    size_t numero = 0, numero_semi = 0;
    uint32_t indice = 0;
    for (unsigned p = ULTIMO_PRIMO_MASCHERATO + 2; p <= radice; p += 2) {
        if (marcato_base(composto, p)) continue;
        if (p >= soglia) {
            while (indice < *quanti_cofattori && (*cofattori)[indice] < p) indice++;
            if (indice == *quanti_cofattori) return 0;
            (*semi)[numero_semi++] = (Semiprimo){(uint64_t)p * p, indice, p};
            continue;
        }
        const unsigned resto = p % 30;
        OrologioCompatto *o = &(*orologi)[numero++];
        o->p = (uint16_t)p;
        o->classe = (uint8_t)resto;
        o->prossimo = p * p / 30;
        o->fase = 0;
        for (unsigned i = 0; i < 8; i++) {
            const unsigned prodotto = p * residui[i];
            o->salto[i] = (uint16_t)((prodotto % 30 + p * salti[i]) / 30);
            o->distanza[i] = (uint16_t)(prodotto / 30 - p / 30);
            if (residui[i] == resto) o->fase = (uint8_t)i;
        }
    }
    return 1;
}

static void marca_compatto(uint8_t *blocco, uint32_t inizio, uint32_t fine, OrologioCompatto *o, int ciclo)
{
    uint32_t n = o->prossimo - inizio;
    const uint32_t lunghezza = fine - inizio;
    unsigned fase = o->fase;
    const uint8_t *bit = bit_classe[o->classe];
    if (ciclo) {
        while (fase && n < lunghezza) {
            blocco[n] |= bit[fase];
            n += o->salto[fase];
            fase = (fase + 1) & 7;
        }
        // Le otto fasi avanzano di p byte e le loro distanze sono fisse.
        if (!fase)
            while (n + o->distanza[7] < lunghezza) {
                for (unsigned i = 0; i < 8; i++)
                    blocco[n + o->distanza[i]] |= bit[i];
                n += o->p;
            }
    }
    while (n < lunghezza) {
        blocco[n] |= bit[fase];
        n += o->salto[fase];
        fase = (fase + 1) & 7;
    }
    o->prossimo = n + inizio;
    o->fase = (uint8_t)fase;
}

static const char coppie_decimali[] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static char *scrivi_due(char *destinazione, uint32_t numero)
{
    memcpy(destinazione, coppie_decimali + 2 * numero, 2);
    return destinazione + 2;
}

static char *scrivi_quattro(char *destinazione, uint32_t numero)
{
    destinazione = scrivi_due(destinazione, numero / 100);
    return scrivi_due(destinazione, numero % 100);
}

static char *scrivi_decimale(char *destinazione, uint64_t numero)
{
    uint32_t coda = 0, centro = 0;
    unsigned gruppi = 0;
    // Prima parte senza zeri iniziali, poi gruppi da quattro cifre.
    if (numero >= 10000) {
        coda = (uint32_t)(numero % 10000);
        numero /= 10000;
        gruppi = 1;
        if (numero >= 10000) {
            centro = (uint32_t)(numero % 10000);
            numero /= 10000;
            gruppi = 2;
        }
    }
    if (numero >= 100) {
        const uint32_t testa = (uint32_t)(numero / 100);
        if (testa < 10) *destinazione++ = (char)('0' + testa);
        else destinazione = scrivi_due(destinazione, testa);
        destinazione = scrivi_due(destinazione, (uint32_t)(numero % 100));
    } else if (numero >= 10) {
        destinazione = scrivi_due(destinazione, (uint32_t)numero);
    } else {
        *destinazione++ = (char)('0' + numero);
    }
    if (gruppi == 2) destinazione = scrivi_quattro(destinazione, centro);
    if (gruppi != 0) destinazione = scrivi_quattro(destinazione, coda);
    memcpy(destinazione, fine_riga, lunghezza_fine_riga);
    return destinazione + lunghezza_fine_riga;
}

#if ESTRAZIONE_AVX2 && USA_PREFISSI
enum { BASE_DECIMALE = 10000 };
static uint32_t suffissi[BASE_DECIMALE];

typedef struct {
    uint64_t base, limite;
    char testo[8];
    size_t lunghezza;
} Prefisso;

static void prepara_suffissi(void)
{
    for (uint32_t n = 0; n < BASE_DECIMALE; n++)
        scrivi_quattro((char *)&suffissi[n], n);
}

static char *scrivi_lotto(char *destinazione, uint64_t base_blocco,
                         const uint32_t *primi, size_t quanti, Prefisso *prefisso)
{
    size_t i = 0;
    while (i < quanti) {
        const uint64_t n = base_blocco + primi[i];
        if (n < BASE_DECIMALE) {
            destinazione = scrivi_decimale(destinazione, n);
            i++;
            continue;
        }
        if (n >= prefisso->limite) {
            const uint64_t testa = n / BASE_DECIMALE;
            char testo[12] = {0};
            char *fine = scrivi_decimale(testo, testa);
            prefisso->base = testa * BASE_DECIMALE;
            prefisso->limite = prefisso->base + BASE_DECIMALE;
            prefisso->lunghezza = (size_t)(fine - testo) - lunghezza_fine_riga;
            memcpy(prefisso->testo, testo, sizeof prefisso->testo);
        }
        const size_t lunghezza = prefisso->lunghezza;
        const uint64_t soglia = prefisso->limite - base_blocco;
        do {
            const size_t coda = (size_t)(base_blocco + primi[i] - prefisso->base);
            memcpy(destinazione, prefisso->testo, sizeof prefisso->testo);
            memcpy(destinazione + lunghezza, &suffissi[coda], sizeof suffissi[coda]);
            memcpy(destinazione + lunghezza + 4, fine_riga, 2);
            destinazione += lunghezza + 4 + lunghezza_fine_riga;
            i++;
        } while (i < quanti && primi[i] < soglia);
    }
    return destinazione;
}
#endif

static int accoda_riga(char *righe, char **prossima, uint64_t numero)
{
    const size_t usati = (size_t)(*prossima - righe);
    if (usati > BUFFER_RIGHE - 12) {
        if (fwrite(righe, 1, usati, stdout) != usati) return 0;
        *prossima = righe;
    }
    *prossima = scrivi_decimale(*prossima, numero);
    return 1;
}

#if ESTRAZIONE_AVX2
static uint32_t scarti[256][8];
static uint8_t numerosita[256];

static void prepara_scarti(void)
{
    for (unsigned m = 1; m < 256; m++) {
        unsigned quanti = 0;
        for (unsigned b = 0; b < 8; b++)
            if (m & (1u << b)) scarti[m][quanti++] = residui[b];
        numerosita[m] = (uint8_t)quanti;
    }
}

// Destinazione con spazio per otto interi per byte, più sette di margine.
__attribute__((target("avx2")))
static size_t estrai_avx2(const uint8_t *marcati, uint32_t lunghezza,
                         uint32_t primo_byte, uint32_t *primi)
{
    size_t quanti = 0;
    for (uint32_t i = 0; i < lunghezza; i++) {
        const unsigned candidati = (uint8_t)~marcati[i];
        const __m256i base = _mm256_set1_epi32((int32_t)(30 * (primo_byte + i)));
        const __m256i offset = _mm256_loadu_si256((const __m256i *)(const void *)scarti[candidati]);
        _mm256_storeu_si256((__m256i *)(void *)(primi + quanti), _mm256_add_epi32(base, offset));
        quanti += numerosita[candidati];
    }
    return quanti;
}

__attribute__((target("popcnt")))
static unsigned conta_blocco_popcnt(const uint8_t *blocco, uint32_t lunghezza)
{
    uint32_t i = 0;
    unsigned contati = 0;
    for (; i + 8 <= lunghezza; i += 8) {
        uint64_t parola;
        memcpy(&parola, blocco + i, sizeof parola);
        contati += 64u - (unsigned)__builtin_popcountll(parola);
    }
    for (; i < lunghezza; i++) contati += 8u - (unsigned)__builtin_popcount(blocco[i]);
    return contati;
}
#endif

static unsigned conta_blocco_scalare(const uint8_t *blocco, uint32_t lunghezza)
{
    unsigned contati = 0;
    for (uint32_t i = 0; i < lunghezza; i++)
        contati += 8u - (unsigned)__builtin_popcount(blocco[i]);
    return contati;
}

static int elenca_primi(uint64_t limite, int solo_conteggio)
{
    if (limite < 2) {
        if (fprintf(stderr, "Primi: 0\n") < 0) return 0;
        if (!solo_conteggio) {
            fputs(fine_riga, stdout);
            riga_stdout("Nessun numero primo.");
        }
        return fflush(stdout) == 0 && !ferror(stdout);
    }

    const uint32_t totale = (uint32_t)(limite / 30 + 1);
    uint64_t contati = 0;
    OrologioCompatto *orologi = NULL;
    Semiprimo *semiprimi = NULL;
    uint32_t *cofattori = NULL;
    size_t numero = 0, numero_semi = 0;
    uint32_t quanti_cofattori = 0;
    uint8_t blocco[MAX_BLOCCO];
    char righe[BUFFER_RIGHE];
    char *prossima_riga = righe;
    int riuscito = 0;

    if (limite >= 7 && (!prepara_maschere(limite) || !prepara_compatti(limite, soglia_cubica(limite), &orologi, &numero,
                           &semiprimi, &numero_semi, &cofattori, &quanti_cofattori))) {
        fputs("\nMemoria insufficiente.\n", stderr);
        goto fine;
    }

    if (!solo_conteggio) printf("%sNumeri primi fino a %" PRIu64 ":%s", fine_riga, limite, fine_riga);
    if (limite >= 2) { contati++; if (!solo_conteggio) riga_stdout("2"); }
    if (limite >= 3) { contati++; if (!solo_conteggio) riga_stdout("3"); }
    if (limite >= 5) { contati++; if (!solo_conteggio) riga_stdout("5"); }
    if (limite < 7) {
        riuscito = fflush(stdout) == 0 && !ferror(stdout);
        goto fine;
    }

    size_t ciclici = 0;
    while (ciclici < numero && orologi[ciclici].p < SOGLIA_CICLI) ciclici++;
#if ESTRAZIONE_AVX2
    const int avx2 = __builtin_cpu_supports("avx2") != 0;
    const int popcnt = __builtin_cpu_supports("popcnt") != 0;
    if (avx2 && !solo_conteggio) prepara_scarti();
#if USA_PREFISSI
    Prefisso prefisso = {0};
    if (avx2 && !solo_conteggio) prepara_suffissi();
#endif
#endif

    size_t attivi = 0, attivi_semi = 0;
    for (uint32_t inizio = 0; inizio < totale; inizio += MAX_BLOCCO) {
        const uint32_t lunghezza = totale - inizio < MAX_BLOCCO ? totale - inizio : MAX_BLOCCO;
        const uint32_t fine_blocco = inizio + lunghezza;
        if (gruppi[0].dati)
            memcpy(blocco, gruppi[0].dati + inizio % gruppi[0].periodo, lunghezza);
        else
            memset(blocco, 0, lunghezza);
        for (size_t g = 1; g < sizeof gruppi / sizeof *gruppi; g++) {
            if (!gruppi[g].dati) break;
            const uint8_t *maschera = gruppi[g].dati + inizio % gruppi[g].periodo;
            for (uint32_t i = 0; i < lunghezza; i++) blocco[i] |= maschera[i];
        }

        if (inizio == 0) {
            blocco[0] |= 1;  // Esclude il numero 1.
            for (size_t g = 0; g < sizeof gruppi / sizeof *gruppi; g++)
                for (unsigned i = 0; gruppi[g].primi[i]; i++) {
                    const unsigned p = gruppi[g].primi[i];
                    if (p <= limite) blocco[p / 30] &= (uint8_t)~bit_residuo[p % 30];
                }
        }
        if (fine_blocco == totale)
            for (unsigned i = 0; i < 8; i++)
                if (residui[i] > limite % 30) blocco[lunghezza - 1] |= (uint8_t)(1u << i);

        while (attivi < numero && orologi[attivi].prossimo < fine_blocco) attivi++;
        const size_t fine_cicli = ciclici < attivi ? ciclici : attivi;
        for (size_t i = 0; i < fine_cicli; i++)
            if (orologi[i].prossimo < fine_blocco)
                marca_compatto(blocco, inizio, fine_blocco, &orologi[i], 1);
        for (size_t i = fine_cicli; i < attivi; i++)
            if (orologi[i].prossimo < fine_blocco)
                marca_compatto(blocco, inizio, fine_blocco, &orologi[i], 0);

        // Se p > radice cubica ed è il minimo fattore, il suo cofattore è primo.
        uint64_t fine_interi = (uint64_t)fine_blocco * 30;
        if (fine_interi > (uint64_t)limite + 1) fine_interi = (uint64_t)limite + 1;
        while (attivi_semi < numero_semi && semiprimi[attivi_semi].prossimo < fine_interi)
            attivi_semi++;
        for (size_t i = 0; i < attivi_semi; i++) {
            Semiprimo *semi = &semiprimi[i];
            uint64_t prossimo = semi->prossimo;
            if (prossimo == 0 || prossimo >= fine_interi) continue;
            uint32_t indice = semi->indice;
            do {
                const uint64_t n = prossimo;
                blocco[n / 30 - inizio] |= bit_residuo[n % 30];
                if (++indice == quanti_cofattori) {
                    prossimo = 0;
                    break;
                }
                prossimo = (uint64_t)semi->p * cofattori[indice];
            } while (prossimo < fine_interi);
            semi->indice = indice;
            semi->prossimo = prossimo <= limite ? prossimo : 0;
        }

        if (solo_conteggio) {
#if ESTRAZIONE_AVX2
            if (popcnt) {
                contati += conta_blocco_popcnt(blocco, lunghezza);
                continue;
            }
#endif
            contati += conta_blocco_scalare(blocco, lunghezza);
            continue;
        }

#if ESTRAZIONE_AVX2
        if (avx2) {
            uint32_t primi[BYTE_ESTRAZIONE * 8 + 7];
            for (uint32_t i = 0; i < lunghezza; i += BYTE_ESTRAZIONE) {
                const uint32_t residui_blocco = lunghezza - i;
                const uint32_t byte = residui_blocco < BYTE_ESTRAZIONE ? residui_blocco : BYTE_ESTRAZIONE;
                const size_t quanti = estrai_avx2(blocco + i, byte, i, primi);
                // Il buffer può contenere l'intero batch anche con righe da 11 byte.
                const size_t usati = (size_t)(prossima_riga - righe);
                if (sizeof righe - usati < quanti * 12 + 8) {
                    if (fwrite(righe, 1, usati, stdout) != usati) goto fine;
                    prossima_riga = righe;
                }
                contati += quanti;
                const uint64_t base = (uint64_t)inizio * 30;
#if USA_PREFISSI
                prossima_riga = scrivi_lotto(prossima_riga, base, primi, quanti, &prefisso);
#else
                for (size_t p = 0; p < quanti; p++)
                    prossima_riga = scrivi_decimale(prossima_riga, base + primi[p]);
#endif
            }
            continue;
        }
#endif
        for (uint32_t i = 0; i < lunghezza; i++) {
            unsigned candidati = (uint8_t)~blocco[i];
            while (candidati) {
                unsigned bit = (unsigned)__builtin_ctz(candidati);
                if (!accoda_riga(righe, &prossima_riga, (uint64_t)30 * (inizio + i) + residui[bit])) goto fine;
                contati++;
                candidati &= candidati - 1;
            }
        }
    }
    const size_t restanti = (size_t)(prossima_riga - righe);
    riuscito = fwrite(righe, 1, restanti, stdout) == restanti
        && fflush(stdout) == 0 && !ferror(stdout);
fine:
    if (riuscito) fprintf(stderr, "Primi: %" PRIu64 "\n", contati);
    free(cofattori);
    free(semiprimi);
    free(orologi);
    for (size_t g = 0; g < sizeof gruppi / sizeof *gruppi; g++) free(gruppi[g].dati);
    return riuscito;
}

int main(int argc, char **argv)
{
    const int solo_conteggio = argc == 2 && strcmp(argv[1], "--conta") == 0;
    if (argc != 1 && !solo_conteggio) {
        fputs("Uso: 013-Primi-orologi-prefissi.exe [--conta]\n", stderr);
        return EXIT_FAILURE;
    }
    prepara_stdout();
    uint64_t limite;
    if (!leggi_limite(&limite)) {
        return EXIT_FAILURE;
    }
    const int riuscito = elenca_primi(limite, solo_conteggio);
#ifdef _WIN32
    if (_isatty(_fileno(stdin)) && _isatty(_fileno(stdout))) {
        fputs("\nPremi Invio per chiudere.", stdout);
        fflush(stdout);
        (void)getchar();
    }
#endif
    return riuscito ? EXIT_SUCCESS : EXIT_FAILURE;
}
