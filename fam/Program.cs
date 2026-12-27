// Erdos #699, case i = 3.  Exhaustive check of the "structured family" left open by the
// theoretical reduction (see ../RESULT.md).
//
// Notation (n even, a = v2(n) >= 2):
//   s_l = 2^{v2(n-l)} * (3 if v3(n-l)==1 else 1),  R_l = (n-l)/s_l     (l = 0,1,2)
//   T   = primes of R0*R1*R2  = { primes p>=3 dividing C(n,3) }
// A counterexample (n,j), 3<j<n/2, forces (proved):  j = u*R0 with 1 <= u < s0/2 and
//   108*(R1*R2)^2 <= s0^6                                   ("family condition")
//   for q=p^e || R1 :  u mod q in {0, s0}
//   for q=p^e || R2 :  u mod q in {0, s0/2, s0}
// and finally j <=_p n digitwise (Lucas) for every p in T.
//
// Modes:
//   fam  AMAX            : all n = m*2^a < 2^64 (2<=a<=AMAX, m odd) satisfying the family condition
//   range N1 N2          : every n in [N1,N2] with 4|n (no family filter) through the same pipeline
//   selftest N           : compares CRT enumeration against brute force for every n<=N, 4|n
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Threading;
using System.Threading.Tasks;

static class Mont64
{
    // Montgomery arithmetic modulo odd N < 2^64
    public struct M
    {
        public ulong N, Np, R1, R2;
        public M(ulong n)
        {
            N = n; ulong inv = n;
            for (int i = 0; i < 7; i++) inv *= 2 - n * inv;   // n^-1 mod 2^64
            Np = 0 - inv;                                    // -n^-1
            R1 = (ulong)(((UInt128)1 << 64) % n);
            R2 = (ulong)(((UInt128)R1 * R1) % n);
        }
        public ulong Red(UInt128 t)
        {
            ulong lo = (ulong)t, hi = (ulong)(t >> 64);
            ulong m = lo * Np;
            UInt128 mn = (UInt128)m * N;
            UInt128 r = (UInt128)hi + (ulong)(mn >> 64) + (lo != 0 ? 1UL : 0UL);
            if (r >= N) r -= N;
            return (ulong)r;
        }
        public ulong Mul(ulong a, ulong b) => Red((UInt128)a * b);
        public ulong To(ulong x) => Mul(x % N, R2);
        public ulong Pow(ulong b, ulong e) { ulong r = R1; while (e > 0) { if ((e & 1) != 0) r = Mul(r, b); b = Mul(b, b); e >>= 1; } return r; }
    }

    static readonly ulong[] Bases = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
    public static bool IsPrime(ulong n)
    {
        if (n < 2) return false;
        foreach (var p in Bases) { if (n == p) return true; if (n % p == 0) return false; }
        var M = new M(n);
        ulong d = n - 1; int s = 0; while ((d & 1) == 0) { d >>= 1; s++; }
        ulong one = M.R1, mone = n - M.R1;
        foreach (var a in Bases)
        {
            ulong x = M.Pow(M.To(a), d);
            if (x == one || x == mone) continue;
            bool ok = false;
            for (int r = 1; r < s; r++) { x = M.Mul(x, x); if (x == mone) { ok = true; break; } }
            if (!ok) return false;
        }
        return true;
    }
    static ulong Gcd(ulong a, ulong b) { while (b != 0) { var t = a % b; a = b; b = t; } return a; }
    static ulong Rho(ulong n)
    {
        if ((n & 1) == 0) return 2;
        var M = new M(n);
        for (ulong c0 = 1; ; c0++)
        {
            ulong c = M.To(c0), y = M.To(2), x = 0, ys = 0, q = M.R1, g = 1; int r = 1; const int mm = 128;
            do
            {
                x = y; for (int i = 0; i < r; i++) { y = M.Mul(y, y) + c; if (y >= n) y -= n; }
                int k = 0;
                do
                {
                    ys = y; int lim = Math.Min(mm, r - k);
                    for (int i = 0; i < lim; i++) { y = M.Mul(y, y) + c; if (y >= n) y -= n; q = M.Mul(q, x > y ? x - y : y - x); }
                    g = Gcd(q, n); k += mm;
                } while (k < r && g == 1);
                r <<= 1;
            } while (g == 1);
            if (g == n)
            {
                do { ys = M.Mul(ys, ys) + c; if (ys >= n) ys -= n; g = Gcd(x > ys ? x - ys : ys - x, n); } while (g == 1);
            }
            if (g != n && g != 1) return g;
        }
    }
    static readonly int[] SmallPrimes = MakePrimes(2000);
    static int[] MakePrimes(int lim) { var l = new List<int>(); for (int i = 2; i < lim; i++) { bool p = true; for (int d = 2; d * d <= i; d++) if (i % d == 0) { p = false; break; } if (p) l.Add(i); } return l.ToArray(); }
    public static void Factor(ulong n, SortedDictionary<ulong, int> f)
    {
        foreach (int p in SmallPrimes)
        {
            if ((ulong)p * (ulong)p > n) break;
            while (n % (ulong)p == 0) { n /= (ulong)p; f[(ulong)p] = f.GetValueOrDefault((ulong)p) + 1; }
        }
        if (n > 1) FactorRec(n, f);
    }
    static void FactorRec(ulong n, SortedDictionary<ulong, int> f)
    {
        if (n == 1) return;
        if (IsPrime(n)) { f[n] = f.GetValueOrDefault(n) + 1; return; }
        ulong d = Rho(n);
        FactorRec(d, f); FactorRec(n / d, f);
    }
}

static class Prog
{
    static int V(ulong x, ulong p) { int c = 0; while (x % p == 0) { x /= p; c++; } return c; }
    static ulong ModInv(ulong a, ulong m)
    {
        Int128 t = 0, nt = 1, r = m, nr = a % m;
        while (nr != 0) { var qq = r / nr; (t, nt) = (nt, t - qq * nt); (r, nr) = (nr, r - qq * nr); }
        if (r != 1) throw new Exception("noninvertible");
        if (t < 0) t += m; return (ulong)t;
    }
    static ulong MulMod(ulong a, ulong b, ulong m) => (ulong)(((UInt128)a * b) % m);
    static bool LucasLE(ulong j, ulong n, ulong p) { while (j > 0) { if (j % p > n % p) return false; j /= p; n /= p; } return true; }

    // returns (s, R) for x = n-l
    static (ulong s, ulong R) SR(ulong x)
    {
        int e2 = System.Numerics.BitOperations.TrailingZeroCount(x);
        ulong s = 1UL << e2; ulong y = x >> e2;
        if (y % 3 == 0 && (y / 3) % 3 != 0) { s *= 3; y /= 3; }
        return (s, y);
    }

    public static bool FamilyCond(ulong s0, ulong R1, ulong R2)
    {
        // 108*(R1*R2)^2 <= s0^6
        double lhs = Math.Log2(108) + 2 * (Math.Log2(R1) + Math.Log2(R2)), rhs = 6 * Math.Log2(s0);
        if (lhs > rhs + 1e-6) return false;
        if (lhs < rhs - 1e-6) return true;
        BigInteger P = (BigInteger)R1 * R2;
        return 108 * P * P <= BigInteger.Pow(s0, 6);
    }

    public class Stats { public long nFam, wCand, cex; public List<string> notes = new List<string>(); }

    // full pipeline for one n (4|n). Returns list of W-candidate j and counterexamples.
    public static void Process(ulong n, Stats st, bool collectAllW, List<ulong> wOut = null, List<ulong> r1Out = null)
    {
        var (s0, R0) = SR(n); var (s1, R1) = SR(n - 1); var (s2, R2) = SR(n - 2);
        var f0 = new SortedDictionary<ulong, int>(); var f1 = new SortedDictionary<ulong, int>(); var f2 = new SortedDictionary<ulong, int>();
        Mont64.Factor(R0, f0); Mont64.Factor(R1, f1); Mont64.Factor(R2, f2);
        // sanity
        foreach (var (f, R) in new[] { (f0, R0), (f1, R1), (f2, R2) })
        {
            ulong prod = 1; foreach (var kv in f) { if (kv.Key == 2 || (kv.Key == 3 && kv.Value < 2)) throw new Exception("bad R " + n); for (int i = 0; i < kv.Value; i++) prod *= kv.Key; }
            if (prod != R) throw new Exception("factor mismatch " + n);
        }
        ulong U = s0 / 2; // u <= U-1
        var mods1 = new List<(ulong q, ulong o)>();
        foreach (var kv in f1) { ulong q = 1; for (int i = 0; i < kv.Value; i++) q *= kv.Key; mods1.Add((q, s0 % q)); }
        var mods2 = new List<(ulong q, ulong o1, ulong o2)>();
        foreach (var kv in f2) { ulong q = 1; for (int i = 0; i < kv.Value; i++) q *= kv.Key; ulong sq = s0 % q; mods2.Add((q, MulMod(sq, (q + 1) / 2, q), sq)); }
        var primes = new List<ulong>(); primes.AddRange(f0.Keys); primes.AddRange(f1.Keys); primes.AddRange(f2.Keys);
        // DFS over CRT residues mod R1
        void Dfs(int idx, ulong r, ulong M)
        {
            if (idx == mods1.Count)
            {
                ulong u = (r == 0 ? M : r); bool first = true;
                while (true)
                {
                    if (!first) { if (U - u <= M) break; u += M; }
                    first = false;
                    if (u >= U) break;
                    r1Out?.Add(u);
                    bool ok = true;
                    foreach (var (q, o1, o2) in mods2) { ulong x = u % q; if (x != 0 && x != o1 && x != o2) { ok = false; break; } }
                    if (!ok) continue;
                    ulong j = u * R0;
                    if (j < 4) continue;
                    Interlocked.Increment(ref st.wCand);
                    wOut?.Add(j);
                    bool cex = true;
                    foreach (var p in primes) if (!LucasLE(j, n, p)) { cex = false; break; }
                    lock (st.notes) st.notes.Add($"W-candidate n={n} j={j} u={u} exact_counterexample={cex}");
                    if (cex) Interlocked.Increment(ref st.cex);
                }
                return;
            }
            var (qq, o) = mods1[idx];
            ulong invM = ModInv(M % qq, qq);
            foreach (ulong target in new[] { 0UL, o })
            {
                ulong diff = (target + qq - r % qq) % qq;
                ulong t = MulMod(diff, invM, qq);
                Dfs(idx + 1, r + M * t, M * qq);
            }
        }
        Dfs(0, 0, 1);
    }

    static void Main(string[] args)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        string mode = args[0];
        if (mode == "selftest")
        {
            ulong N = ulong.Parse(args[1]); long checkedN = 0, wtot = 0;
            for (ulong n = 8; n <= N; n += 4)
            {
                var st = new Stats(); var w = new List<ulong>(); var r1 = new List<ulong>();
                Process(n, st, true, w, r1);
                var (s0, R0) = SR(n); var (s1, R1) = SR(n - 1); var (s2, R2) = SR(n - 2);
                // brute force over u with R1-conditions, and full W over j
                var bf1 = new List<ulong>(); var bfw = new List<ulong>();
                var f1 = new SortedDictionary<ulong, int>(); Mont64.Factor(R1, f1);
                var f2 = new SortedDictionary<ulong, int>(); Mont64.Factor(R2, f2);
                var f0 = new SortedDictionary<ulong, int>(); Mont64.Factor(R0, f0);
                ulong Q(KeyValuePair<ulong, int> kv) { ulong q = 1; for (int i = 0; i < kv.Value; i++) q *= kv.Key; return q; }
                for (ulong u = 1; u < s0 / 2; u++)
                {
                    bool ok = true; foreach (var kv in f1) { ulong q = Q(kv); if (u % q != 0 && u % q != s0 % q) ok = false; }
                    if (ok) bf1.Add(u);
                }
                for (ulong j = 4; 2 * j < n; j++)
                {
                    bool ok = true;
                    foreach (var kv in f0) if (j % Q(kv) > 0) ok = false;
                    foreach (var kv in f1) if (j % Q(kv) > 1) ok = false;
                    foreach (var kv in f2) if (j % Q(kv) > 2) ok = false;
                    if (ok) bfw.Add(j);
                }
                r1.Sort(); w.Sort();
                if (string.Join(",", r1) != string.Join(",", bf1)) throw new Exception($"R1 enum mismatch n={n}: [{string.Join(",", r1)}] vs [{string.Join(",", bf1)}]");
                if (string.Join(",", w) != string.Join(",", bfw)) throw new Exception($"W enum mismatch n={n}");
                checkedN++; wtot += bfw.Count;
            }
            Console.WriteLine($"selftest OK up to {N}: {checkedN} values of n (4|n), total R1-only u-candidates matched, W-pairs={wtot}, {sw.Elapsed}");
            // Montgomery / factor test vs naive
            var rnd = new Random(12345);
            for (int i = 0; i < 200000; i++)
            {
                ulong x = (ulong)rnd.NextInt64() | 1UL; x = (i % 2 == 0) ? x : (x >> rnd.Next(0, 40)) | 1UL;
                var f = new SortedDictionary<ulong, int>(); Mont64.Factor(x, f);
                BigInteger pr = 1; foreach (var kv in f) { pr *= BigInteger.Pow(kv.Key, kv.Value); if (kv.Key < 4000000 && kv.Key > 1) { for (ulong d = 2; d * d <= kv.Key; d++) if (kv.Key % d == 0) throw new Exception("composite factor"); } }
                if (pr != x) throw new Exception("factor product mismatch");
            }
            Console.WriteLine("random factorization test OK (200000 numbers)");
            return;
        }
        if (mode == "range")
        {
            ulong N1 = ulong.Parse(args[1]), N2 = ulong.Parse(args[2]);
            var st = new Stats(); long cnt = 0;
            ulong start = Math.Max(8, (N1 + 3) / 4 * 4);
            Parallel.For(0L, (long)((N2 - start) / 4 + 1), new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, k =>
            {
                ulong n = start + 4 * (ulong)k; Process(n, st, false); Interlocked.Increment(ref cnt);
            });
            foreach (var s in st.notes) Console.WriteLine(s);
            Console.WriteLine($"range [{N1},{N2}] 4|n: n checked={cnt}, W-candidates={st.wCand}, exact counterexamples={st.cex}, {sw.Elapsed}");
            return;
        }
        if (mode == "fam")
        {
            int AMAX = int.Parse(args[1]);
            var st = new Stats(); long tested = 0, fam = 0;
            var perA = new long[64];
            for (int a = 2; a <= AMAX; a++)
            {
                // m odd, m^2 <= 25*2^a (valid superset bound, see proof), and m*2^a < 2^64
                UInt128 mb2 = (UInt128)25 << a;
                ulong mmax = (ulong)Math.Floor(Math.Sqrt((double)mb2)) + 2;
                while ((UInt128)mmax * mmax > mb2) mmax--;
                if (a < 64) { ulong lim = (a == 0) ? ulong.MaxValue : (ulong.MaxValue >> a); if (mmax > lim) mmax = lim; }
                long cntM = (long)((mmax + 1) / 2);
                long famA = 0;
                Parallel.For(0L, cntM, new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, () => 0L, (k, _, loc) =>
                {
                    ulong m = 2 * (ulong)k + 1;
                    ulong n = m << a;
                    Interlocked.Increment(ref tested);
                    if (n < 8) return loc;
                    var (s0, R0) = SR(n); var (s1, R1) = SR(n - 1); var (s2, R2) = SR(n - 2);
                    if (!FamilyCond(s0, R1, R2)) return loc;
                    Process(n, st, false);
                    return loc + 1;
                }, loc => Interlocked.Add(ref famA, loc));
                perA[a] = famA; fam += famA;
                Console.WriteLine($"a={a,2} mmax={mmax,10} family members={famA,9}  cumulative={fam,10}  W-cand={st.wCand} cex={st.cex}  t={sw.Elapsed}");
            }
            foreach (var s in st.notes) Console.WriteLine(s);
            Console.WriteLine($"DONE fam AMAX={AMAX}: tested (a,m)={tested}, family members={fam}, W-candidates={st.wCand}, exact counterexamples={st.cex}, {sw.Elapsed}");
        }
    }
}
