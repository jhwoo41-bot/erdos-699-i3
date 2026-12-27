# Erdős Problem #699, case i = 3: a partial result

Problem: <https://www.erdosproblems.com/699>

**This is not a solution of Problem #699, and it does not prove the case i = 3 in full.**

Claimed here, for i = 3 only:

- **Reduction.** Any counterexample must have 4 | n and lie in a sparse family in which the power of 2 dividing n is very large (about n^(2/3) or more).
- **Computation.** An exhaustive check of that family found no counterexample with n < 2^64.

Still open: n >= 2^64 for i = 3, and every other i beyond what was already known.

## Status and disclosure

- The argument, code and write-up were produced with AI (Claude, Anthropic).
- **The proof has not been independently checked line by line by a human or a second reviewer.** Treat it as a claim, not an established theorem.
- For 34 <= a <= 63 (a = v_2(n)) the computation was run only with the C# program; the separate Python/sympy implementation covers a <= 33.
- No full literature search was done. Novelty was compared only with the problem's discussion thread.

Corrections are welcome: please open an issue.

## Files

- `RESULT.md`: statements, proofs, computation, known gaps (short summary in Korean at the top)
- `fam/`: C# exhaustive check (.NET 10)
- `validate_lemmas.py`: brute-force check of the lemmas for small n
- `fam_crosscheck.py`: separate implementation (needs sympy)
- `logs/`: output of the original runs

## Running

```
python validate_lemmas.py 2500
python fam_crosscheck.py 33
dotnet run -c Release --project fam -- selftest 20000
dotnet run -c Release --project fam -- fam 63
```
