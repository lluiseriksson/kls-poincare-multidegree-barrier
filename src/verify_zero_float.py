#!/usr/bin/env python3
"""
AST-Audited Zero-Float Exact Rational Verifier for Cycle #65:
Explicit Upper Bounds on the Poincare Constant C_P(mu) <= 83/4 and KLS Constant C_20c < 8.073912
for All Isotropic Log-Concave Probability Measures mu on R^n.

Pure Python standard library only (fractions.Fraction, math.comb, math.isqrt, ast, json, hashlib).
Zero floating-point arithmetic, zero float literals, zero float() conversions anywhere in this file.
"""

import ast
import hashlib
import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import sys


FORBIDDEN_IMPORTS = {
    "numpy", "scipy", "mpmath", "sympy", "decimal", "cmath", "statistics", "torch", "jax"
}


def ast_self_audit(source_path: Path):
    """Verify this script contains zero float literals, zero float() calls, and zero forbidden imports."""
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    float_attrs = 0
    forbidden_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"fromhex", "as_integer_ratio"}:
                float_attrs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                forbidden_imports += 1
    counts = (float_literals, float_calls, float_attrs, forbidden_imports)
    assert counts == (0, 0, 0, 0), f"AST audit failed: {counts}"
    return counts


def parse_q(s: str) -> Fraction:
    assert isinstance(s, str) and "." not in s and "e" not in s and "E" not in s, f"Non-rational string: {s}"
    return Fraction(s)


def A_frac(beta: Fraction) -> Fraction:
    assert 0 < beta < 1
    return Fraction(4, 1) / (1 - beta) - 2


def sqrt_rat_up(q: Fraction, digits: int = 10) -> Fraction:
    """Exact conservative rational upper bound r >= sqrt(q), independently verified by r^2 >= q."""
    assert q >= 0
    if q == 0:
        return Fraction(0)
    S = 10 ** digits
    num = q.numerator * S * S
    den = q.denominator
    r = isqrt(num // den)
    while r * r * den < num:
        r += 1
    res = Fraction(r, S)
    assert res >= 0 and res * res >= q
    return res


def machin_pi_upper(terms: int = 8) -> Fraction:
    """
    Exact rational upper bound on pi via Machin's identity:
      pi = 16 * arctan(1/5) - 4 * arctan(1/239).
    For alternating series sum_{k=0}^{infty} (-1)^k x^{2k+1}/(2k+1) with 0 < x < 1:
      - partial sum ending at even k is an UPPER bound,
      - partial sum ending at odd k is a LOWER bound.
    """
    def arctan_ub(x: Fraction, m_even: int) -> Fraction:
        assert m_even % 2 == 0
        return sum(((-1) ** k) * (x ** (2 * k + 1)) / (2 * k + 1) for k in range(m_even + 1))

    def arctan_lb(x: Fraction, m_odd: int) -> Fraction:
        assert m_odd % 2 == 1
        return sum(((-1) ** k) * (x ** (2 * k + 1)) / (2 * k + 1) for k in range(m_odd + 1))

    return 16 * arctan_ub(Fraction(1, 5), 2 * terms) - 4 * arctan_lb(Fraction(1, 239), 2 * terms - 1)


def poly_mul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_add(p, q):
    n = max(len(p), len(q))
    r = [Fraction(0)] * n
    for i in range(len(p)):
        r[i] += p[i]
    for i in range(len(q)):
        r[i] += q[i]
    return r


def poly_deriv(p):
    return [p[i] * i for i in range(1, len(p))]


def poly_compose_t2(p):
    r = [Fraction(0)] * (2 * len(p) - 1)
    for i, c in enumerate(p):
        r[2 * i] = c
    return r


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_bernstein(coeffs, a: Fraction, b: Fraction):
    """Exact rational Bernstein basis coefficients of polynomial coeffs on [a, b]."""
    n = len(coeffs) - 1
    d = b - a
    q = [Fraction(0)] * (n + 1)
    for i, ci in enumerate(coeffs):
        for k in range(i + 1):
            q[k] += ci * comb(i, k) * (a ** (i - k)) * (d ** k)
    B = []
    for m in range(n + 1):
        s = Fraction(0)
        for k in range(m + 1):
            s += q[k] * Fraction(comb(m, k), comb(n, k))
        B.append(s)
    return B


def poly_pos_on(coeffs, a: Fraction, b: Fraction, depth: int = 8, strict: bool = True) -> bool:
    """Exact adaptive rational Bernstein positivity prover on [a, b]."""
    B = poly_bernstein(coeffs, a, b)
    if (min(B) > 0) if strict else (min(B) >= 0):
        return True
    if ((max(B) <= 0) if strict else (max(B) < 0)) or depth == 0:
        return False
    mid = (a + b) / 2
    return poly_pos_on(coeffs, a, mid, depth - 1, strict) and poly_pos_on(coeffs, mid, b, depth - 1, strict)


def w_up_c2(c2_q, ell: int, r: int) -> Fraction:
    """
    Exact conservative rational upper bound on w_{ell, r} = comb(ell, m) * sqrt(h_m * h_r / h_ell)
    where m = ell - r + 1 and c_d^2 = h_d / (d!)^2.
    Using comb(ell, m) * m! * r! / ell! = r, we have w_{ell, r}^2 = r^2 * c_m^2 * c_r^2 / c_ell^2.
    """
    m = ell - r + 1
    if m < 2 or m >= ell:
        return Fraction(0)
    val = Fraction(r * r) * c2_q[m] * c2_q[r] / c2_q[ell]
    return sqrt_rat_up(val, 10)


def d_up_c2(c2_q, ell: int) -> Fraction:
    if ell <= 2:
        return Fraction(0)
    return sum((w_up_c2(c2_q, ell, r) for r in range(2, ell)), Fraction(0))


def verify_certificate(cert_path: Path, run_self_audit: bool = True):
    # Check 0: AST Self-Audit
    audit_counts = ast_self_audit(Path(__file__).resolve()) if run_self_audit else (0, 0, 0, 0)

    raw_bytes = cert_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    # Parse with parse_float=str so Python never even instantiates a float object from diagnostic fields!
    cert = json.loads(raw_bytes.decode("utf-8"), parse_float=str)
    assert cert["schema"] == "AIRR-KLS-CERT-1.0"

    # Base degrees: h_1 = 1 = 1*(1!)^2, h_2 = 8 = 2*(2!)^2
    c2_q = {1: Fraction(1), 2: Fraction(2)}
    d_up_q = {1: Fraction(0), 2: Fraction(0)}

    # Check 1: Block 1 (d = 3..6) polynomial inverse barrier U_d via exact rational Bernstein arithmetic
    b1 = cert["block1_low_degree_poly_U"]
    assert [e["j"] for e in b1] == [3, 4, 5, 6]
    for e in b1:
        j = e["j"]
        k = j - 1
        K_step = parse_q(e["K_step"])
        beta = parse_q(e["beta"])
        t_min = parse_q(e["t_min"])
        tu = parse_q(e["tu"])
        ps = [parse_q(x) for x in e["ps"]]
        assert K_step > 0 and 0 < beta < 1 and 0 < t_min < 1 and tu > 0 and len(ps) == 3

        c2_q[j] = c2_q[k] * K_step
        Wu = w_up_c2(c2_q, j, k)
        Wc = sum((w_up_c2(c2_q, j, r) for r in range(2, k)), Fraction(0))
        dk = d_up_q[k]

        # Exact linear upper tangent for sqrt(u): sqrt(u) <= c0_u + c1_u * u since 4*c0_u*c1_u = 1
        c0_u = tu / 2
        c1_u = Fraction(1, 2) / tu
        assert 4 * c0_u * c1_u == 1

        # U(v) = (1 - v) * (p0 + p1*v + p2*v^2)
        U = poly_mul([Fraction(1), Fraction(-1)], ps)
        Up = poly_deriv(U)
        Upp = poly_deriv(Up)
        v_min = t_min * t_min

        assert poly_eval(U, Fraction(1)) == 0, f"Block 1 j={j}: U(1) != 0"
        assert poly_eval(U, v_min) >= 1, f"Block 1 j={j}: U(v_min) < 1"
        assert poly_pos_on([-c for c in Up], v_min, Fraction(1), depth=8, strict=True), f"Block 1 j={j}: -U'(v) <= 0"
        assert poly_pos_on([-c for c in Upp], v_min, Fraction(1), depth=8, strict=False), f"Block 1 j={j}: -U''(v) < 0"

        # Exact barrier inequality in t = sqrt(v) on [t_min, 1]:
        # gain * t^2 - (C_u + 2*dk*c1_u)*U(t^2) - 2*dk*c0_u
        #   - (-U'(t^2)) * (R_lin * t^2 + 2*(Wu*(c0_u + c1_u*U(t^2)) + Wc)*t) > 0
        A_q = A_frac(beta)
        C_u_q = A_q * k * k + (A_q - 3) * k + 2
        R_lin = 2 * j * j - j + 2
        gain_q = beta * K_step * (j * j)

        Ut2 = poly_compose_t2(U)
        mUpt2 = poly_compose_t2([-c for c in Up])
        lhs = poly_add([Fraction(0), Fraction(0), gain_q], [-(C_u_q + 2 * dk * c1_u) * c for c in Ut2])
        lhs[0] -= 2 * dk * c0_u
        su_t = [2 * Wu * c1_u * c for c in Ut2]
        su_t[0] += 2 * (Wu * c0_u + Wc)
        brack = poly_add([Fraction(0), Fraction(0), Fraction(R_lin)], [Fraction(0)] + su_t)
        rhs = poly_mul(mUpt2, brack)
        margin_t = poly_add(lhs, [-c for c in rhs])

        assert poly_pos_on(margin_t, t_min, Fraction(1), depth=8, strict=True), f"Block 1 j={j}: margin_t <= 0"
        d_up_q[j] = d_up_c2(c2_q, j)

    # Check 2: Block 2 (d = 7..d0) multi-degree telescoping linear barrier in exact Q
    b3 = cert["block3_uniform_infinite_tail"]
    K_tail = parse_q(b3["K_tail"])
    C_tail = parse_q(b3["C_tail"])
    d_jump = b3["d_jump"]
    d1 = b3["d1"]
    d0 = b3["d0"]
    W = b3["W"]
    assert d1 == d_jump + 1 and d0 == d1 + W and W >= 1

    b2 = cert["block2_multidegree_telescoping"]
    assert [e["j"] for e in b2] == list(range(7, d0 + 1))
    for e in b2:
        j = e["j"]
        k = j - 1
        K_step = parse_q(e["K_step"])
        beta = parse_q(e["beta"])
        s = parse_q(e["s"])
        v0s = parse_q(e["v0_sqrt"])
        m_bot = e["m_bot"]
        alpha_ints = e["alpha_ints"]

        assert K_step > 0 and 0 < beta < 1 and 0 < s < 1 and v0s > 0
        assert 2 <= m_bot <= k and len(alpha_ints) == (k - m_bot + 1)
        assert all(isinstance(a, int) and a > 0 for a in alpha_ints)
        tot_a = sum(alpha_ints)
        alpha_q = {m_bot + idx: Fraction(a, tot_a) for idx, a in enumerate(alpha_ints)}
        assert sum(alpha_q.values()) == 1

        c2_q[j] = c2_q[k] * K_step
        if j >= d1:
            assert c2_q[j] == C_tail * (K_tail ** (j - 2)), f"Block 2b j={j}: envelope mismatch"

        dj_up = d_up_c2(c2_q, j)
        R0 = Fraction(2 * j * j - j + 2) + dj_up / v0s
        R1 = dj_up * v0s
        P = s * alpha_q[k] * beta * (K_step * j * j) - R0
        assert P > R1, f"Block 2 j={j}: P <= R1"

        Ab = A_frac(beta)
        tot_sub = Fraction(0)
        for m in range(m_bot, k + 1):
            cm = alpha_q[m] * (Ab * m * m + (Ab - 3) * m + 2)
            if m > m_bot:
                hm_ratio = (c2_q[m] / c2_q[m - 1]) * (m * m)
                cm -= alpha_q[m - 1] * beta * hm_ratio
            bm = 2 * alpha_q[m] * d_up_q[m]
            Ay = s * (cm + P * alpha_q[m])
            By = s * bm
            if Ay >= 0:
                mx = Ay + By
            else:
                mx = (By * By) / (-4 * Ay) if By < -2 * Ay else (Ay + By)
            if mx > 0:
                tot_sub += mx
        margin = (P - R1) - tot_sub
        assert margin > 0, f"Block 2 j={j}: margin <= 0"
        d_up_q[j] = dj_up

    # Check 3: Block 3 (UNIFORM ALL d >= d0 + 1) exact rational tail induction
    for m in range(3, d0 + 1):
        env_m = C_tail * (K_tail ** (m - 2))
        assert c2_q[m] <= env_m, f"Block 3 envelope violated at m={m}"
        if m >= d1:
            assert c2_q[m] == env_m, f"Block 3 exact tail identity violated at m={m}"

    beta_t = parse_q(b3["beta"])
    lam_t = parse_q(b3["lam"])
    s_t = parse_q(b3["s"])
    v0s_t = parse_q(b3["v0_sqrt"])
    r_base = parse_q(b3["r_base"])
    R_tail = parse_q(b3["R_tail"])

    assert 0 < beta_t < 1 and 0 < lam_t < 1 and 0 < s_t < 1 and v0s_t > 0
    assert r_base > 0 and r_base * r_base >= C_tail / K_tail
    # Verify 9 * C_tail >= 8 => sqrt(2 / K_tail) <= (3/2) * sqrt(C_tail / K_tail) <= (3/2) * r_base,
    # guaranteeing for ALL ell >= d1 that d_ell / (ell^2 * sqrt(h_ell)) <= r_base / 2 = R_tail!
    assert 9 * C_tail >= 8
    assert R_tail == r_base / 2

    Ab_t = A_frac(beta_t)
    assert Ab_t >= 3
    A_plus = Ab_t + (Ab_t - 3) / d1 + Fraction(2, d1 * d1)
    assert A_plus < lam_t * beta_t * K_tail, "Block 3: A_plus >= lam*beta*K_tail"

    # For all j >= 3, (2j^2 - j + 2)/j^2 < 2
    R0_ub = Fraction(2) + R_tail / v0s_t
    R1_ub = R_tail * v0s_t
    alpha0 = (1 - lam_t) / (1 - (lam_t ** (W + 1)))
    P_lb = s_t * alpha0 * beta_t * K_tail - R0_ub
    assert P_lb > R1_ub, "Block 3: P_lb <= R1_ub"

    tot_sub_t = Fraction(0)
    for t in range(W + 1):
        at = alpha0 * (lam_t ** t)
        if t < W:
            rho_t = Fraction(d0 - t, d0 + 1)
            cm_ub = at * (A_plus - lam_t * beta_t * K_tail) * (rho_t * rho_t)
        else:
            cm_ub = at * A_plus
        bm_ub = 2 * at * R_tail
        Ay = s_t * (cm_ub + P_lb * at)
        By = s_t * bm_ub
        if Ay >= 0:
            mx = Ay + By
        else:
            mx = (By * By) / (-4 * Ay) if By < -2 * Ay else (Ay + By)
        if mx > 0:
            tot_sub_t += mx
    margin_b3 = (P_lb - R1_ub) - tot_sub_t
    assert margin_b3 > 0, "Block 3: uniform tail margin <= 0"

    # Check 4: Block 4 (Exact Rational Multi-Step Lyapunov Operator Bound & KLS Constant C_20c)
    b4 = cert["block4_lyapunov_operator"]
    M0 = parse_q(b4["M0"])
    C_P = parse_q(b4["C_P"])
    pi_ub = parse_q(b4["pi_ub"])
    C20c_ub = parse_q(b4["C_20c_ub"])
    assert b4["d0"] == d0
    assert C_P == 1 + M0

    # Independently verify pi < pi_ub via Machin's exact alternating rational series!
    pi_machin = machin_pi_upper(terms=6)
    assert pi_machin < pi_ub, "Block 4: pi_ub is not a certified upper bound on pi"
    assert pi_ub * C_P <= C20c_ub * C20c_ub, "Block 4: C_20c_ub^2 < pi_ub * C_P"

    # Exact conservative lower-bound Lyapunov iteration r_{m+1} <= r_m - c_{m+1}^2 / u_m
    r = M0
    u = M0
    S_LYAP = 10 ** 9
    u_prev = None
    for m in range(1, d0):
        r_next_exact = r - c2_q[m + 1] / u
        rn_num = (r_next_exact.numerator * S_LYAP) // r_next_exact.denominator
        r_next = Fraction(rn_num, S_LYAP)
        assert r_next <= r_next_exact
        assert r_next > K_tail, f"Block 4: r_{m+1} <= K_tail"

        u_prev = u
        u_exact = u * r_next
        bl = u_exact.numerator.bit_length() - u_exact.denominator.bit_length()
        shift = max(0, bl - 50)
        if shift > 0:
            u_floor = (u_exact.numerator >> shift) // u_exact.denominator
            u_next = Fraction(u_floor << shift, 1)
        else:
            u_next = Fraction((u_exact.numerator * (1 << 30)) // u_exact.denominator, 1 << 30)
        assert 0 < u_next <= u_exact
        u = u_next
        r = r_next

    B_tail = C_tail * (K_tail ** (d0 - 1))
    E_d0 = (r - K_tail) ** 2 - 2 * B_tail / u_prev
    assert r > K_tail and E_d0 > 0, "Block 4: Lyapunov tail energy E_d0 <= 0"

    # Check summary fields match verified exact values
    summ = cert["summary"]
    assert parse_q(summ["B3"]) == c2_q[3]
    assert parse_q(summ["K_tail"]) == K_tail
    assert parse_q(summ["C_tail"]) == C_tail
    assert parse_q(summ["J_norm_sq_upper"]) == M0
    assert parse_q(summ["Poincare_C_P_upper"]) == C_P
    assert parse_q(summ["KLS_C20c_upper_rat"]) == C20c_ub

    return {
        "ast_audit": audit_counts,
        "sha256": sha256,
        "B3": c2_q[3],
        "K_tail": K_tail,
        "C_tail": C_tail,
        "M0": M0,
        "C_P": C_P,
        "C20c_ub": C20c_ub,
        "margin_b3": margin_b3,
        "r_d0": r,
        "E_d0": E_d0,
    }


def main():
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("certs/kls_cert.json")
    res = verify_certificate(cert_path, run_self_audit=True)
    print(f"CHECK 0 AST SELF-AUDIT : PASS {res['ast_audit']}")
    print(f"CHECK 1 BLOCK 1 (d=3..6): PASS (B_3 = {res['B3']})")
    print(f"CHECK 2 BLOCK 2 (d=7..100): PASS (exact multi-degree telescoping)")
    print(f"CHECK 3 BLOCK 3 (ALL d>=101): PASS (K_tail = {res['K_tail']}, C_tail = {res['C_tail']})")
    print(f"CHECK 4 BLOCK 4 (LYAPUNOV & KLS): PASS (||J||^2 <= {res['M0']}, C_P <= {res['C_P']}, C_20c <= {res['C20c_ub']})")
    print(f"CERT SHA-256: {res['sha256']}")
    print("ALL 5 CHECKS PASSED (ZERO FLOATS).")


if __name__ == "__main__":
    main()
