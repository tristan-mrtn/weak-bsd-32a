"""Numerical and symbolic checks of Razar (1974), sections III-IV, used by
docs/razar-annotated/razar-annotated.tex.

Razar's paper has no item numbered "Lemma 4.1". The lemma-like step of section IV is the 2-adic
estimate (R 4.14)-(R 4.16) for the sums
    S_nu = sum_{beta in B_nu} 1/(x_beta - i),  x_beta = wp(beta varpi / p),
B_nu = {beta in (Z[i]/p)^x : (beta/p)_4 = i^nu}. For p = +-3 (mod 8) Razar states (R 4.16):
    S_nu == N'' u 2^(1/4)  (mod 2)   and   S_nu +- S_{nu+2} == N'' u sqrt2  (mod 2),
N'' = #B_nu / 2, "where u is in each case an odd algebraic number independent of nu and Q".
The annotated reading labels this "Lemma 4.1". This script tests it and the facts it rests on.

Part 1 (sympy, exact). Razar's model (R 3.5) Y^2 + Y = X^3 + iX^2 + (1+i)XY versus the substitution
  (R 3.6) x = (1 - 2iX)/(1-2i)^(1/2), y = (1+i)/(1-2i)^(3/4) (1 - (1-i)X + 2Y) applied to y^2 = x^3 - x:
  1a. j-invariant and discriminant of (R 3.5) as printed (j = 1728, Delta = 11 - 2i: a good model);
  1b. the equation actually produced by (R 3.6): E' : Y^2 + (i-1)XY + Y = X^3 + 2iX^2 - iX, which is
      not (R 3.5); (R 3.5) is E' after Y -> Y - iX, i.e. (R 3.6) with (1+i)X in place of (1-i)X;
  1c. (R 3.7b) X(iQ) = -X(Q) - i and (R 3.7c) X((1+i)Q) = -(X^2 + (1+i)X)/(1 - 2iX), both derived
      from x(iQ) = -x(Q), x((1+i)Q) = (x^2 - 1)/(2ix).
Part 2 (mpmath). The point with X = 0 (x = +-(1-2i)^(-1/2)) is a (2+i)-division point, not a
  (1+2i)-division point as Razar says (p. 116): compare with wp(varpi/(2+i)), wp(varpi/(1+2i)).
Part 3 (mpmath, p = 3, 11, 19, 43, 59, i.e. p = 3 mod 8, D = p^2: Razar's Theorem 1(iii)).
  S_nu computed from division values (50 digits). Checks: (R 4.5) sum S_nu = ip(1+p)/2;
  P(T) = prod (T - S_nu) and P_-(T) = prod_nu (T - (S_nu - S_{nu+2})) and
  P_+(T) = prod_nu (T - (S_nu + S_{nu+2})) have Z[i] coefficients (rounding residual reported);
  their Newton polygons at 1+i give v(S_nu), v(S_nu - S_{nu+2}), v(S_nu + S_{nu+2}) (v(2) = 1).
  Razar's first congruence with u independent of nu forces v(S_0 - S_2) >= 1; the second forces
  v(S_0 - S_2) = v(S_0 + S_2) = 1/2 (N'' odd). Result: v(S_nu - S_nu+2) = 1/2, so the first
  congruence is false modulo 2 (true modulo 2^(1/2)); the second (the one Theorem 1(iii) uses) holds.
  Same for T_nu = sum_{B_nu} (x+1)/(x^2-2x-1) and (R 4.17) (via the algebraic integers 2T_nu).
Part 4 (mpmath, p = 5, 13, 29, 37, 53: Razar's Theorem 3(iii), D = p or p^3). Razar uses
  "by (4.16) S_0 is even"; we compute v(S_nu) and check (R 4.7). Result: v(S_nu) = 1/2, so S_0 is
  NOT even; v(S_0) > 0 is all Theorem 3(iii) needs, and that does hold.

Usage: python3 scripts/check_razar_lemma41.py   (about 1-2 minutes)
"""
import sys
import time

import mpmath
from mpmath import mp, mpf, mpc

mp.dps = 50
VARPI = mpf("2.622057554292119810464839589891119413682754951431623162816821703")
Q = mp.exp(-mp.pi)
T2 = mpmath.jtheta(2, 0, Q)
T3 = mpmath.jtheta(3, 0, Q)
FAIL = []


def check(cond, msg):
    print(("  ok   " if cond else "  FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def wp(z):
    """Weierstrass wp of the lattice varpi Z[i] (g2 = 4, g3 = 0), via theta functions."""
    v = mp.pi * z / VARPI
    th = mpmath.jtheta(4, v, Q) * T2 * T3 / mpmath.jtheta(1, v, Q)
    return (mp.pi / VARPI) ** 2 * (th ** 2 - (T2 ** 4 + T3 ** 4) / 3)


# ------------------------------------------------------------------ Part 1
def part1():
    import sympy as sp
    I = sp.I
    X, Y, t, x0 = sp.symbols("X Y t x0")
    print("Part 1a: j-invariant of Razar's (3.5) as printed")
    # Y^2 + a1 XY + a3 Y = X^3 + a2 X^2 + a4 X + a6
    a1, a2, a3, a4, a6 = -(1 + I), I, 1, 0, 0
    b2 = a1 ** 2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 ** 2 + 4 * a6
    b8 = a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
    c4 = sp.expand(b2 ** 2 - 24 * b4)
    disc = sp.expand(-b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6)
    j = sp.nsimplify(sp.simplify(c4 ** 3 / disc))
    print(f"       c4 = {c4}, Delta = {disc}, j = {sp.simplify(j)}")
    check(sp.simplify(j - 1728) == 0 and disc == 11 - 2 * I,
          "(3.5) as printed has j = 1728 and Delta = 11 - 2i (a unit at 1+i): a good model")

    print("Part 1b: the curve actually produced by the substitution (3.6)")
    x = (1 - 2 * I * X) / t ** 2
    y = (1 + I) / t ** 3 * (1 - (1 - I) * X + 2 * Y)
    expr = sp.expand((y ** 2 - x ** 3 + x) * t ** 6)
    expr = sp.expand(expr.subs(t ** 4, 1 - 2 * I))
    # expr is c * (Y^2 + a1' XY + a3' Y - X^3 - a2' X^2 - a4' X - a6')
    c = sp.Poly(expr, Y).coeff_monomial(Y ** 2)
    eqn = sp.expand(sp.simplify(expr / c))
    print(f"       (y^2 - x^3 + x) t^6 / ({c}) = {eqn}")
    target = sp.expand(Y ** 2 + (I - 1) * X * Y + Y - X ** 3 - 2 * I * X ** 2 + I * X)
    check(sp.simplify(eqn - target) == 0, "(3.6) gives E': Y^2 + (i-1)XY + Y = X^3 + 2iX^2 - iX")
    printed = sp.expand(Y ** 2 + Y - X ** 3 - I * X ** 2 - (1 + I) * X * Y)
    check(sp.simplify(eqn - printed) != 0, "(3.6) does NOT give (3.5) as printed")
    # (3.5) = E' after Y -> Y - iX; equivalently (3.6) with (1+i)X in place of (1-i)X:
    y2 = (1 + I) / t ** 3 * (1 - (1 + I) * X + 2 * Y)
    expr2 = sp.expand(sp.expand((y2 ** 2 - x ** 3 + x) * t ** 6).subs(t ** 4, 1 - 2 * I))
    eqn2 = sp.expand(sp.simplify(expr2 / sp.Poly(expr2, Y).coeff_monomial(Y ** 2)))
    check(sp.simplify(eqn2 - printed) == 0,
          "with y = (1+i)(1-2i)^(-3/4)(1 - (1+i)X + 2Y) (sign of one term changed) one gets (3.5); "
          "X, hence every x-coordinate statement, is unchanged")

    print("Part 1c: (3.7b), (3.7c)")
    s = sp.symbols("s")  # s^2 = 1 - 2i
    xs = (1 - 2 * I * X) / s

    def X_of(xv):
        return (1 - s * xv) / (2 * I)

    def red(e):
        e = sp.together(sp.expand(e))
        n, d = sp.fraction(e)
        n = sp.rem(sp.expand(n), s ** 2 - (1 - 2 * I), s)
        d = sp.rem(sp.expand(d), s ** 2 - (1 - 2 * I), s)
        return sp.simplify(n / d)

    Xi = red(X_of(-xs))
    check(sp.simplify(Xi - (-X - I)) == 0, f"(3.7b) X(iQ) = -X - i  [got {Xi}]")
    X1i = red(X_of((xs ** 2 - 1) / (2 * I * xs)))
    razar = -(X ** 2 + (1 + I) * X) / (1 - 2 * I * X)
    ok = sp.simplify(X1i - razar) == 0
    print(f"       derived X((1+i)Q) = {sp.factor(X1i)}")
    check(ok, "(3.7c) X((1+i)Q) = -(X^2 + (1+i)X)/(1 - 2iX) as printed")


# ------------------------------------------------------------------ Part 2
def part2():
    print("Part 2: which division point has X = 0, i.e. x = +-(1-2i)^(-1/2)?")
    r = 1 / mp.sqrt(mpc(1, -2))
    for name, d in (("2+i", mpc(2, 1)), ("1+2i", mpc(1, 2))):
        vals = [wp(b * VARPI / d) for b in (1, 1j, 2, 2j)]
        hit = min(min(abs(v - r), abs(v + r)) for v in vals)
        print(f"       wp(beta varpi/({name})) = {mpmath.nstr(vals[0], 12)}, ..."
              f"  min |wp -+ r| = {mpmath.nstr(hit, 3)}")
        if name == "2+i":
            check(hit < mpf(10) ** -40, "x = +-(1-2i)^(-1/2) are the (2+i)-division values")
        else:
            check(hit > mpf(10) ** -3, "they are not (1+2i)-division values (Razar p. 116 says 1+2i)")


# ------------------------------------------------------------------ helpers
def v_gauss(re, im):
    """v(a + bi), v(2) = 1, for Gaussian integers; None for 0."""
    n = re * re + im * im
    if n == 0:
        return None
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return mpf(k) / 2


def poly_from_roots(roots):
    c = [mpc(1)]
    for rt in roots:
        new = [mpc(0)] * (len(c) + 1)
        for k, a in enumerate(c):
            new[k] += a
            new[k + 1] -= a * rt
        c = new
    return c  # c[0] T^n + c[1] T^(n-1) + ...


def gauss_round(coeffs):
    out, res = [], mpf(0)
    for a in coeffs:
        re, im = int(mpmath.nint(a.real)), int(mpmath.nint(a.imag))
        res = max(res, abs(a - mpc(re, im)))
        out.append((re, im))
    return out, res


def newton_root_vals(gc):
    """Valuations of the roots of sum gc[k] T^(n-k) (Gaussian integer coefficients)."""
    n = len(gc) - 1
    pts = [(n - k, v_gauss(*gc[k])) for k in range(n + 1)]
    pts = [(d, v) for d, v in pts if v is not None]
    pts.sort()
    if pts[0][0] > 0:  # T^m divides: m roots equal to 0
        zero = pts[0][0]
    else:
        zero = 0
    hull = []
    for pnt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pnt[0] - x1) >= (pnt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pnt)
    vals = ["inf"] * zero
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        slope = (y2 - y1) / (x2 - x1)
        vals += [-slope] * (x2 - x1)
    return vals


def gmul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def gpow(a, e, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = gmul(r, a, p)
        a = gmul(a, a, p)
        e >>= 1
    return r


def quartic_symbol_inert(beta, p):
    """(beta/p)_4 for p = 3 mod 4: beta^((p^2-1)/4) mod p, returned as nu with value i^nu."""
    w = gpow(beta, (p * p - 1) // 4, p)
    for nu, u in enumerate([(1, 0), (0, 1), (p - 1, 0), (0, p - 1)]):
        if w == u:
            return nu
    raise ValueError


def quartic_symbol_split(beta, p, r):
    """(beta/p)_4 = (beta/pi)_4 (beta/pibar)_4 for p = 1 mod 4, i == r mod pi, i == -r mod pibar."""
    a, b = beta
    tot = 0
    for rr in (r, (-r) % p):
        z = (a + b * rr) % p
        if z == 0:
            return None
        w = pow(z, (p - 1) // 4, p)
        k = [pow(rr, j, p) for j in range(4)].index(w)
        tot += k
    return tot % 4


def S_values(p, with_T=False):
    S = [mpc(0)] * 4
    T = [mpc(0)] * 4
    cnt = [0] * 4
    if p % 4 == 3:
        sym = lambda be: quartic_symbol_inert(be, p)
    else:
        r = next(t for t in range(2, p) if (t * t + 1) % p == 0)
        sym = lambda be: quartic_symbol_split(be, p, r)
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0):
                continue
            nu = sym((a, b))
            if nu is None:
                continue
            xb = wp(mpc(a, b) * VARPI / p)
            S[nu] += 1 / (xb - 1j)
            T[nu] += (xb + 1) / (xb * xb - 2 * xb - 1)
            cnt[nu] += 1
    return (S, cnt, T) if with_T else (S, cnt)


def report(p, S, label, nmS="S"):
    rows = {}
    for nm, roots in ((f"{nmS}_nu", S),
                      (f"{nmS}_nu - {nmS}_nu+2", [S[k] - S[(k + 2) % 4] for k in range(4)]),
                      (f"{nmS}_nu + {nmS}_nu+2", [S[k] + S[(k + 2) % 4] for k in range(4)])):
        gc, res = gauss_round(poly_from_roots(roots))
        vals = newton_root_vals(gc)
        rows[nm] = (vals, res)
        print(f"       {label} {nm:>14}: root valuations {[str(v) for v in vals]}, "
              f"Z[i]-rounding residual {mpmath.nstr(res, 2)}")
    return rows


# ------------------------------------------------------------------ Part 3
def part3():
    print("Part 3: p = 3 (mod 8), Razar Theorem 1(iii) (D = p^2) and (4.16)")
    for p in (3, 11, 19, 43, 59):
        S, cnt, T = S_values(p, with_T=True)
        Npp = cnt[0] // 2
        tot = sum(S)
        check(abs(tot - 1j * p * (1 + p) / 2) < mpf(10) ** -30,
              f"p={p}: (4.5) S0+S1+S2+S3 = ip(1+p)/2; #B_nu = {cnt}, N'' = {Npp} (odd: {Npp % 2 == 1})")
        rows = report(p, S, f"p={p}:")
        vS, rS = rows["S_nu"]
        vm, rm = rows["S_nu - S_nu+2"]
        vp, rp = rows["S_nu + S_nu+2"]
        small = max(rS, rm, rp) < mpf(10) ** -20
        check(small, f"p={p}: the three polynomials have Z[i] coefficients (residual < 1e-20)")
        check(all(v == mpf(1) / 4 for v in vS), f"p={p}: v(S_nu) = 1/4 for all nu (first half of 4.16, mod 2^(1/2))")
        check(all(v == mpf(1) / 2 for v in vp), f"p={p}: v(S_nu + S_nu+2) = 1/2 (used in Thm 1(iii)) ")
        check(all(v == mpf(1) / 2 for v in vm),
              f"p={p}: v(S_nu - S_nu+2) = 1/2, so S_nu != S_nu+2 (mod 2): first half of (4.16) "
              f"with u independent of nu is FALSE")
        # (4.17): T_nu == N'' u 2^(-1/4) (mod 1) and T_nu +- T_nu+2 == N'' u (mod 2^(1/2)).
        # 2 T_nu are algebraic integers; valuations below are those of 2 T_nu, minus 1.
        rowsT = report(p, [2 * t for t in T], f"p={p}:", nmS="2T")
        vT, rT = rowsT["2T_nu"]
        vTm, rTm = rowsT["2T_nu - 2T_nu+2"]
        vTp, rTp = rowsT["2T_nu + 2T_nu+2"]
        check(max(rT, rTm, rTp) < mpf(10) ** -20
              and all(v == mpf(3) / 4 for v in vT)
              and all(v == 1 for v in vTm) and all(v == 1 for v in vTp),
              f"p={p}: v(T_nu) = -1/4 (so v(2T_nu) = 3/4, as Thm 1(iv) uses) and "
              f"v(T_nu +- T_nu+2) = 0: the first half of (4.17) with u independent of nu "
              f"(T_0 == T_2 mod 1) is FALSE as well; the second half holds")


# ------------------------------------------------------------------ Part 4
def part4():
    print("Part 4: p = 5 (mod 8), Razar Theorem 3(iii): 'by (4.16), S_0 is even'")
    for p in (5, 13, 29, 37, 53):
        S, cnt = S_values(p)
        # primary pi = a + bi == 1 mod (2+2i) with p = pi pibar
        pi = None
        for a in range(-p, p + 1):
            for b in range(-p, p + 1):
                if a * a + b * b == p and (a - 1) % 4 == 0 and b % 4 == 0 or \
                   a * a + b * b == p and (a - 3) % 4 == 0 and (b - 2) % 4 == 0:
                    pi = (a, b)
        pred = 1j * (p * p - 3 * p + 2 * pi[0]) / 2
        check(abs(sum(S) - pred) < mpf(10) ** -30,
              f"p={p}: (4.7) sum S_nu = (i/2)(p^2 - 3p + 2 Re pi), pi = {pi}; #B_nu = {cnt}")
        rows = report(p, S, f"p={p}:")
        vS, rS = rows["S_nu"]
        check(rS < mpf(10) ** -20 and all(v == mpf(1) / 2 for v in vS),
              f"p={p}: N'' = {cnt[0] // 2} (even); v(S_nu) = 1/2 for all nu: S_0 is NOT even "
              f"(Razar Thm 3(iii) claims it), but v(S_0) > 0, which suffices there")


def main():
    t0 = time.perf_counter()
    assert abs(wp(VARPI / 2) - 1) < mpf(10) ** -40
    assert abs(wp(VARPI / mpc(2, 2)) - 1j) < mpf(10) ** -40
    part1()
    part2()
    part3()
    part4()
    print(f"run time {time.perf_counter() - t0:.0f} s")
    print("ALL CHECKS AS EXPECTED" if not FAIL else f"UNEXPECTED: {FAIL}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
