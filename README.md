# Prime Clock Sieve

Prime Clock Sieve, version 013, generates all primes up to a user-supplied limit of 10 billion. It writes one prime per line in ascending order.

## Research origin

The project began with my experiments on sums of remainders. Each divisor acts as a clock whose phase advances as the candidate increases. A zero remainder signals a multiple. The workbook's K column tracks changes in the sum of remainders. My proposal to use only prime-period clocks guided the tests that led to this generator.

The C implementation uses established techniques, including a segmented sieve and a modulo-30 wheel. It represents clock resets as composite markings, uses periodic masks for small primes, and restricts large-factor markings to prime cofactor pairs when the cube-root bound allows it. Version 013 also reuses decimal prefixes and writes CRLF directly on Windows when output is redirected. The contribution documented here is the design path from the spreadsheet experiments to this implementation and the measured performance of the resulting program.

## Build and run

Build on Windows x64 with GCC from MinGW-w64.

```powershell
gcc -std=c17 -O3 -mtune=haswell -Wall -Wextra -Wpedantic -static -o prime-clock-sieve.exe prime-clock-sieve.c
.\prime-clock-sieve.exe
```

Enter an integer from 0 to 10000000000 when prompted. Pass `--count` to count primes without printing the list. The earlier `--conta` option is also supported. The program writes its final count to standard error. The generator selects AVX2 at runtime and has a scalar fallback.

## Measured performance

Medians of 3–7 runs on the same Windows PC with one thread. The reference is [primesieve 12.18](https://github.com/kimwalisch/primesieve/releases/tag/v12.18) in print mode.

| Workload | Prime Clock Sieve 013 | primesieve 12.18 |
|---|---:|---:|
| Decimal text to a file, up to 100 million | 70.68 ms | 361.48 ms |
| Decimal text to a file, up to 1 billion | 0.574 s | 3.434 s |
| Decimal text to NUL, up to 10 billion | 2.798 s | 11.960 s |

The NUL trial measures generation and decimal formatting with the output discarded. File timings use normal Windows buffering. In a separate streaming check, the complete prime text through 10 billion matched primesieve byte for byte after the interactive header was removed. It contained 455,052,511 primes in 5,403,267,048 bytes.

See `benchmark-formatting.csv` and `benchmark-final.csv` for the measurements and the tests of individual formatting changes.


## Citation

If you reference this project, please cite **Prime Clock Sieve** by **Pietro Onofri** and link to [this repository](https://github.com/Tropie71/prime-clock-sieve).
