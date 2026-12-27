# Erdős #699, case i = 3 — result

## 요약 (Korean)

**결과: 부분결과** (i=3 완전증명은 실패). i=3 반례는 "n이 4의 배수이고 2-진 지수가 n의 약 2/3 제곱 이상인" 희박한 구조족(개수 O(X^{1/3}))에만 있을 수 있음을 엄밀히 증명했고, 그 구조족을 n < 2^64 (≈1.8·10^19) 까지 전수 계산해 반례가 없음을 확인함 (기존 계산 한계 10^7).

핵심 아이디어 3줄:
1. 반례라면 C(n,3) 의 홀수 소수 p 마다 Lucas 조건 때문에 `j mod p^e ∈ {0,…,ℓ}` (p^e ‖ n−ℓ). 이를 한 다항식으로 묶으면 `R0^3·R1·R2 | j(n−j)(n−2j)` (R_ℓ = n−ℓ 의 "유효 소수" 부분).
2. j < n/2 이면 j(n−j)(n−2j) ≤ n^3/(6√3) 이므로 n, n−1, n−2 의 {2,3}-매끄러운 부분이 커야 함 → n 홀수·n≡2(mod 4)·j=n/2 는 짧은 논증으로 전부 배제, 남는 건 `108(R1R2)^2 ≤ s0^6` 인 n=2^a·m (m ≤ 5·2^{a/2}) 뿐.
3. 남는 구조족은 2^64 미만에서 544만 5359개뿐이라, 64비트 소인수분해 + CRT 열거(C#)로 전수 검사 → 국소조건을 만족하는 j 조차 0개. sympy 기반 독립 구현(다른 CRT 경로)으로 a ≤ 33 구간 교차검증 일치.

---

## 1. Setting and notation

Fix i = 3. A *counterexample* is a pair (n, j) with 3 < j ≤ n/2 such that no prime p ≥ 3 divides both C(n,3) and C(n,j). Then n ≥ 2j ≥ 8.

Let T be the set of primes p ≥ 3 that divide C(n,3). For a prime p and integers 0 ≤ k ≤ n, write k ≼_p n if every base-p digit of k is ≤ the corresponding digit of n. By Lucas' theorem (equivalently Kummer's), p ∤ C(n,k) ⇔ k ≼_p n.

So (n, j) is a counterexample iff j ≼_p n for every p ∈ T.

For ℓ ∈ {0,1,2} define
- s_ℓ = 2^{v_2(n−ℓ)} · 3^{[v_3(n−ℓ)=1]}  (the 3 is included only when 3 ‖ n−ℓ),
- R_ℓ = (n−ℓ)/s_ℓ.

## 2. Lemmas

**Lemma 1 (the set T).** T is exactly the set of prime divisors of R_0R_1R_2. For p ∈ T with p | n−ℓ, the full power p^{v_p(n−ℓ)} divides R_ℓ.

*Proof.* For p ≥ 5, v_p(C(n,3)) = v_p(n(n−1)(n−2)) − v_p(6) = v_p(n−ℓ) for the unique ℓ with p | n−ℓ (p ≥ 3 divides at most one of three consecutive integers). So every prime p ≥ 5 dividing n(n−1)(n−2) is in T, with its full power in R_ℓ. For p = 3: by Lucas, 3 ∤ C(n,3) ⇔ 3 = (10)_3 ≼_3 n ⇔ the 3^1-digit of n is nonzero ⇔ n mod 9 ∉ {0,1,2} ⇔ v_3(n−ℓ_3) = 1, where ℓ_3 is the unique ℓ with 3 | n−ℓ. Hence 3 ∈ T ⇔ v_3(n−ℓ_3) ≥ 2 ⇔ (by definition of s_ℓ) 3 | R_{ℓ_3}, and then the full power 3^{v_3(n−ℓ_3)} is in R_{ℓ_3}. The prime 2 never lies in T and never divides R_ℓ. ∎

**Lemma 2 (local condition).** Let (n, j) be a counterexample and q = p^e ‖ R_ℓ (p prime). Then j mod q ∈ {0, 1, …, ℓ}.

*Proof.* p ∈ T by Lemma 1, so j ≼_p n. Since p ≥ 3 > ℓ and n ≡ ℓ (mod p^e), the lowest e base-p digits of n are (ℓ, 0, …, 0). Digit domination forces the lowest digit of j to be ≤ ℓ and the next e−1 digits to be 0, i.e. j mod p^e ≤ ℓ. ∎

**Lemma 3 (key divisibility).** If (n, j) is a counterexample then R_0^3 · R_1 · R_2 divides F(j) := j(n−j)(n−2j).

*Proof.* The R_ℓ are pairwise coprime (gcd(n−ℓ, n−ℓ') | 2 and R_ℓ is odd), so it suffices to show each prime power q ‖ R_ℓ divides the relevant factors.
- q ‖ R_0: j ≡ 0 and n ≡ 0 (mod q), so q divides each of j, n−j, n−2j; hence R_0^3 | F.
- q ‖ R_1: n ≡ 1; j ≡ 0 gives q | j, j ≡ 1 gives q | n−j.
- q ‖ R_2: n ≡ 2; j ≡ 0, 1, 2 give q | j, q | n−2j, q | n−j respectively. ∎

**Lemma 4.** For 0 ≤ j ≤ n/2, 0 ≤ F(j) ≤ n^3/(6√3), i.e. 108·F(j)^2 ≤ n^6.

*Proof.* F(j) = n^3 g(t), t = j/n ∈ [0,1/2], g(t) = t(1−t)(1−2t). g'(t) = 1 − 6t + 6t^2 vanishes in [0,1/2] only at t* = (3−√3)/6, where t*(1−t*) = 1/6 and 1−2t* = 1/√3, so max g = 1/(6√3); g(0)=g(1/2)=0. ∎ (numerically checked: max on a 10^6-grid = 0.0962250448649…, 1/(6√3) = 0.0962250448649…)

## 3. Main theorem (rigorous)

**Theorem A.** Let (n, j) be a counterexample for i = 3. Then
1. j < n/2 (the case n = 2j is impossible — reproved here independently of Price/GPT);
2. 4 | n;
3. writing j = u·R_0, we have 1 ≤ u < s_0/2 and R_1R_2 | u(s_0−u)(s_0−2u);
4. 108·(R_1R_2)^2 ≤ s_0^6. ("family condition")

Consequently, with a = v_2(n) and m = n/2^a:
- (n−1)(n−2) ≤ 9√3·2^{3a}, i.e. v_2(n) ≥ (1/3)·log_2((n−1)(n−2)) − log_2(9√3)/3 ≈ (2/3)·log_2 n − 1.32;
- m^2 ≤ 25·2^a;
- the number of n ≤ X that can carry a counterexample is at most 8·X^{1/3} + log_2 X.

*Proof.*

(1) j = n/2. If R_1 > 1 take q = p^e ‖ R_1. By Lemma 2, j ≡ 0 or 1 (mod q), while 2j = n ≡ 1 (mod q): j ≡ 0 gives q | 1, j ≡ 1 gives q | 1. Contradiction, so R_1 = 1, i.e. n−1 = s_1. As n = 2j is even, n−1 is odd, so s_1 ∈ {1,3} and n ≤ 4 < 8. Contradiction.

So j < n/2 and F(j) > 0. By Lemma 2 with ℓ = 0, R_0 | j; put j = uR_0 (u ≥ 1). As n = s_0R_0 and j < n/2, u < s_0/2, so in particular s_0 ≥ 3. Dividing Lemma 3 by R_0^3 gives R_1R_2 | u(s_0−u)(s_0−2u) (item 3), whose right side is positive.

(2a) n odd. Then s_0 ∈ {1,3}, so s_0 = 3 (3 ‖ n) and u = 1, j = n/3. Now n−2 is odd and prime to 3, so R_2 = n−2 ≥ 6 > 1; take q = p^e ‖ R_2 (p ≥ 5). Lemma 2: j ≡ k (mod q), k ∈ {0,1,2}, while 3j = n ≡ 2 (mod q). So q | 3k−2 ∈ {−2, 1, 4}, impossible.

(2b) n ≡ 2 (mod 4). Then s_0 ∈ {2,6}, so s_0 = 6 (3 ‖ n) and u ∈ {1,2}. Since 3 | n, n−1 is prime to 6, so R_1 = n−1, and item 3 gives n−1 | u(6−u)(6−2u) ∈ {20, 16}. Hence n ≤ 21, n ≡ 6 (mod 12), n ≥ 8 → n = 18, but 17 ∤ 20, 17 ∤ 16. Contradiction. So 4 | n.

(4) Lemmas 3–4: R_0^3R_1R_2 ≤ F(j) ≤ n^3/(6√3), so 108(R_0^3R_1R_2)^2 ≤ n^6 = s_0^6R_0^6, i.e. 108(R_1R_2)^2 ≤ s_0^6.

Consequences. With a ≥ 2: v_2(n−2) = 1, n−1 odd; only one of n, n−1, n−2 is divisible by 3, so s_1s_2 ≤ 6 and s_0 ≤ 3·2^a. Then R_1R_2 ≥ (n−1)(n−2)/6 and (4) gives 3(n−1)^2(n−2)^2 ≤ 729·2^{6a}, i.e. (n−1)(n−2) ≤ 9√3·2^{3a}. Using n^2 ≤ (64/42)(n−1)(n−2) for n ≥ 8: 2^{2a}m^2 ≤ (64/42)·9√3·2^{3a} < 23.8·2^a·2^{2a}, so m^2 < 23.8·2^a ≤ 25·2^a. Counting: for each a, the number of odd m ≤ min(5·2^{a/2}, X/2^a) is ≤ min(…)/2 + 1. Let a_0 be the largest a with 5·2^{a/2} ≤ X·2^{−a}; then 2^{a_0/2} ≤ (X/5)^{1/3} and 2^{a_0} > (X/5)^{2/3}/2. So Σ_{a≤a_0} 5·2^{a/2} ≤ 5·2^{a_0/2}/(1−2^{−1/2}) ≤ 9.98·X^{1/3}, Σ_{a>a_0} X2^{−a} ≤ X2^{−a_0} < 2·5^{2/3}X^{1/3} ≤ 5.85·X^{1/3}. Halving and adding the +1's: ≤ 7.92·X^{1/3} + log_2 X. ∎

**Remark (what is left).** For the surviving n the reduction cannot be closed by size alone: e.g. for n = 2^a we have R_0 = 1, u = j, and item 3 is just a restatement. The residual question is an abc/S-unit-flavoured one: u + (s_0−u) = s_0 = 2^a·3^{δ}, with the rough parts of u, s_0−u, s_0−2u forced to absorb R_1R_2 ≈ n^2/6 in a prescribed (prime-power by prime-power) way. I did not find an argument for this; note that the divisibility is by possibly powerful numbers, so even abc does not obviously apply.

## 4. Computation (Theorem B)

**Theorem B (computational).** There is no counterexample for i = 3 with n < 2^64 (≈ 1.8·10^19).

Method. By Theorem A it suffices to examine n = m·2^a, 2 ≤ a ≤ 63, m odd, m^2 ≤ 25·2^a, n < 2^64, satisfying 108(R_1R_2)^2 ≤ s_0^6 (exact test: double-precision log comparison with ±10^{−6} guard band, exact BigInteger comparison inside the band). For each such n: factor R_0, R_1, R_2 completely (trial division to 2000, deterministic Miller–Rabin with the first 12 prime bases — valid for all n < 3.3·10^24 — and Pollard–Brent rho; the factor product is asserted to equal R_ℓ and every factor is asserted to be ≥ 5 or a 3-power with exponent ≥ 2). Enumerate all u with 1 ≤ u < s_0/2 satisfying the local conditions of Lemma 2 translated to u:
- q ‖ R_1: u ≡ 0 or s_0 (mod q)  (since j = uR_0, R_0 ≡ s_0^{−1});
- q ‖ R_2: u ≡ 0, s_0/2 or s_0 (mod q)  (since R_0 ≡ 2s_0^{−1});

via CRT over the prime powers of R_1 (2^{ω(R_1)} residues; R_1 ≥ (n−1)/3 so ≤ 2 lifts each), filtered by the R_2 conditions; every survivor j = uR_0 ≥ 4 would then be tested against the full Lucas condition for every p ∈ T.

Results:
- 16,851,723 pairs (a, m) tested; **5,445,359** n satisfy the family condition; **0** of them admit even a j satisfying the local conditions of Lemma 2 (so no Lucas test was ever needed); **0 counterexamples**. Runtime 12.5 s (32 threads). Log: `logs/fam63.log`.
- Independent cross-check (Python + sympy `factorint`, different enumeration: CRT over the prime powers of R_2 with 3 options each, filtered by R_1): for 2 ≤ a ≤ 33 the per-a family counts agree exactly with the C# run (cumulative 156,708), again 0 local-condition candidates. Log: `logs/crosscheck33.log`.
- The same C# pipeline without the family filter, on every n ≡ 0 (mod 4) with 8 ≤ n ≤ 10^7 (2,499,999 values): 0 local-condition candidates (n odd and n ≡ 2 mod 4 are excluded by Theorem A). Log: `logs/range1e7.log`.

Empirical side-observation (not proved): in every n checked, the *local* conditions of Lemma 2 alone (without the higher Lucas digits) already have no solution j ∈ (3, n/2).

## 5. Scripts and what they verified

All in this repository (logs are in `logs/`).
1. `validate_lemmas.py` — pure-Python brute force over all 8 ≤ n ≤ 2500 and 3 < j ≤ n/2: T equals the prime set of R_0R_1R_2 (Lemma 1); exact counterexample ⇒ local condition (Lemma 2); local condition at j = n/2 ⇒ n < 8; local condition with j < n/2 ⇒ 4 | n, Lemma 3 divisibility and the family inequality; no exact counterexample (i = 3, n ≤ 2500). Because the full local condition turned out to have no solutions at all in this range, a non-vacuous variant checks the partial divisibilities R_0^3R_1 | F (dropping ℓ = 2 conditions; 24 pairs) and R_0^3R_2 | F (dropping ℓ = 1; 1367 pairs). Log: `validate2500.log`.
2. `fam/Program.cs` (+ `fam/fam.csproj`, .NET 10) — modes:
   - `selftest N`: for every n ≡ 0 (mod 4), 8 ≤ n ≤ 20000, compares the CRT enumeration of u (R_1 conditions) and the final local-condition set against brute force over all u and all j — identical; plus 200,000 random 64-bit factorizations checked (product equality, small factors prime). Log: `logs/selftest.log`.
   - `range 8 10000000`: see §4. Log: `logs/range1e7.log`.
   - `fam 63`: Theorem B. Log: `logs/fam63.log`.
3. `fam_crosscheck.py` (run with the sympy-equipped interpreter Python with sympy) — independent re-implementation, a ≤ 33. Log: `crosscheck33.log`.

## 6. Relation to known results (novelty check against the forum thread f699.html)

- Forum/known: j ≤ 3i/2 and n = 2j (Price/GPT, via EEES78); j ≤ J_1(i) with J_1(3) = 5 (Del Pin); j ≤ C·i·log^2 i via U_i(n) ≤ n^{π(i−1)} plus prime gaps (MaxDKaos); computation n ≤ 10^7, n = 2^k (k ≤ 27), n = 3^m + 1 (m ≤ 17) (Cong Lu). All forum results restrict **j relative to i**.
- New here (for i = 3): a restriction on **n itself**, uniform in j — counterexamples need 4 | n and v_2(n) ≳ (2/3)·log_2 n (an O(X^{1/3}) set), proved by the polynomial packaging R_0^3R_1R_2 | j(n−j)(n−2j) of the Lucas constraints. A self-contained proof of the n = 2j case for i = 3 (only n = 3^d+1 passes the R_1-test, and there 3 divides both binomials, matching the known p = i strong-form failures 10, 28, 244, 2188, …). Computational range extended for i = 3 from 10^7 to 2^64 (the family is tiny, so this is cheap).

## 7. Gaps / unverified

- **The i = 3 case is NOT proved in full.** Open: n = m·2^a ≥ 2^64 with m^2 ≤ 25·2^a and 108(R_1R_2)^2 ≤ s_0^6 (including the pure powers n = 2^a, a ≥ 64).
- Theorem B relies on the correctness of my C# code (Montgomery arithmetic, Miller–Rabin base set {2,…,37} which is a published deterministic set for n < 3.3·10^24, Pollard–Brent). Mitigations: self-tests against brute force, random factorization test, and an independent sympy implementation agreeing on all a ≤ 33 (156,708 n); the range a = 34…63 was checked only by the C# program.
- The double-precision prefilter for the family condition uses a ±10^{−6} log_2 guard band; values up to ~400 in log_2 have double error ~10^{−13}, so this is safe, but it is a floating-point step (inside the band the test is exact).
- i = 4, 5 were not attempted beyond a sketch: the same packaging gives R_1R_2R_3 | u(s_0−u)(s_0−2u)(s_0−3u)(2s_0−3u) for i = 4, but now the prime 3 is also "free", and the resulting size condition (s_0^5·s_1s_2s_3 ≳ n^3) leaves a much larger family; not worked out.
