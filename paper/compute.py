"""Hermetic zero-float exact verifier and value emitter for badkobeh-ochem-word-b5."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter

F5 = ('01', '23', '4', '21', '0')
FIB = ('01', '0')
G_FIB = ('01', '0', '1', '0', '0')
G_RF = ('01', '10', '', '11', '00')
TAU = ('01', '2', '34', '0', '32')
DEC_TAU = ('0', '1', '23', '4', '21')
G_RF_DEC = ('01', '10', '11', '00', '10')
PI3 = ('1', '0', '2', '0', '0')
SIGMA01 = ('0', '01', '1')
SWAP34 = ('0', '1', '2', '4', '3')
PSI_WEIGHT = (1, -2, 1, 1, -1)
L_ZPHI = ((1, 0), (0, -1), (1, 1), (0, -1), (0, -1))
TWO_FACTORS = ('01', '04', '10', '12', '21', '23', '30', '34', '42')
TAU_PAIRS = ('01', '03', '10', '12', '20', '23', '32', '34', '40')
F5_FORBIDDEN = (
    '02', '03', '13', '14', '20', '24', '31', '32',
    '40', '41', '43', '121', '212', '304', '3423', '4234',
)
LAM_ZPHI = (5, 8)


def morph_word(word: str, morph: tuple[str, ...]) -> str:
    """Apply a morphism represented as a tuple indexed by digit characters."""
    return ''.join(morph[int(c)] for c in word)


def iter_morph(k: int, word: str, morph: tuple[str, ...]) -> str:
    """Iterate a morphism k times starting from word."""
    out = word
    for _ in range(k):
        out = morph_word(out, morph)
    return out


def z_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def z_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def z_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def z_is_pos(x: tuple[int, int]) -> bool:
    """Decide a + b*phi > 0 exactly via u = 2a + b, v = b."""
    u = 2 * x[0] + x[1]
    v = x[1]
    if u >= 0 and v >= 0:
        return u > 0 or v > 0
    if u > 0 and v < 0:
        return u * u > 5 * v * v
    if u < 0 and v > 0:
        return 5 * v * v > u * u
    return False


def q_add(
    x: tuple[Fraction, Fraction],
    y: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1])


def q_sub(
    x: tuple[Fraction, Fraction],
    y: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    return (x[0] - y[0], x[1] - y[1])


def q_mul(
    x: tuple[Fraction, Fraction],
    y: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def q_is_pos(x: tuple[Fraction, Fraction]) -> bool:
    den = math.lcm(x[0].denominator, x[1].denominator)
    return z_is_pos((int(x[0] * den), int(x[1] * den)))


def q_lt(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> bool:
    return q_is_pos(q_sub(y, x))


def fmt_zphi_dec(x: tuple[int, int], digits: int) -> str:
    """Format a + b*phi to fixed decimal places using exact integer isqrt."""
    u = 2 * x[0] + x[1]
    v = x[1]
    scale = 10 ** digits
    extra = 10 ** 18
    hi = scale * extra
    s_hi = math.isqrt(5 * hi * hi)
    num = u * hi + v * s_hi
    sign = '-' if num < 0 else ''
    q_val, rem = divmod(abs(num), 2 * extra)
    if 2 * rem >= 2 * extra:
        q_val += 1
    whole, frac = divmod(q_val, scale)
    return f'{sign}{whole}.{frac:0{digits}d}'


def fmt_qphi_dec(x: tuple[Fraction, Fraction], digits: int) -> str:
    """Format a + b*phi (a, b in Q) to fixed decimal places using exact isqrt."""
    den = math.lcm(x[0].denominator, x[1].denominator)
    a_int = int(x[0] * den)
    b_int = int(x[1] * den)
    u = 2 * a_int + b_int
    v = b_int
    scale = 10 ** digits
    extra = 10 ** 18
    hi = scale * extra
    s_hi = math.isqrt(5 * hi * hi)
    num = u * hi + v * s_hi
    sign = '-' if num < 0 else ''
    q_val, rem = divmod(abs(num), 2 * den * extra)
    if 2 * rem >= 2 * den * extra:
        q_val += 1
    whole, frac = divmod(q_val, scale)
    return f'{sign}{whole}.{frac:0{digits}d}'


def fmt_ratio_dec(num: int, den: int, digits: int) -> str:
    """Format num/den to fixed decimal places with exact half-up rounding."""
    scale = 10 ** digits
    q_val, rem = divmod(num * scale, den)
    if 2 * rem >= den:
        q_val += 1
    whole, frac = divmod(q_val, scale)
    return f'{whole}.{frac:0{digits}d}'


def parikh5(word: str) -> tuple[int, int, int, int, int]:
    cnt = [0, 0, 0, 0, 0]
    for c in word:
        cnt[int(c)] += 1
    return (cnt[0], cnt[1], cnt[2], cnt[3], cnt[4])


def step_m(vec: tuple[int, ...]) -> tuple[int, int, int, int, int]:
    v0, v1, v2, v3, v4 = vec
    return (v0 + v4, v0 + v3, v1 + v3, v1, v2)


def mat_mul(
    a_mat: tuple[tuple[int, ...], ...],
    b_mat: tuple[tuple[int, ...], ...],
) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(
            sum(a_mat[i][k] * b_mat[k][j] for k in range(5))
            for j in range(5)
        )
        for i in range(5)
    )


def interval_table() -> tuple[dict[int, tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]], dict[int, tuple[Fraction, Fraction]]]:
    h = Fraction(1, 2)
    z0 = Fraction(0)
    one = Fraction(1)
    intervals = {
        2: ((-h, -h), (-h, z0)),
        0: ((-h, z0), (-h, h)),
        4: ((-h, h), (z0, h)),
        1: ((z0, h), (z0, one)),
        3: ((z0, one), (h, one)),
    }
    shifts = {
        2: (one, one),
        0: (one, z0),
        4: (z0, -one),
        1: (z0, -one),
        3: (z0, -one),
    }
    return intervals, shifts


def ext_left(c: str, d: str) -> str:
    return '1' if {c, d} == {'0', '3'} else ''


def ext_right(a: str, b: str) -> str:
    pair = {a, b}
    if pair == {'0', '4'}:
        return '0'
    if pair == {'1', '3'}:
        return '2'
    return ''


def step_summary(
    s: tuple[str, str, str, str, tuple[int, ...], tuple[int, ...]],
) -> tuple[str, str, str, str, tuple[int, ...], tuple[int, ...]]:
    x_ctx, y_ctx, s_ctx, t_ctx, pv_u, pv_z = s
    el = ext_left(x_ctx[2], y_ctx[2])
    er = ext_right(s_ctx[0], t_ctx[0])
    fx = morph_word(x_ctx, F5)
    fy = morph_word(y_ctx, F5)
    fs = morph_word(s_ctx, F5)
    ft = morph_word(t_ctx, F5)
    nx = fx[:len(fx) - len(el)][-3:]
    ny = fy[:len(fy) - len(el)][-3:]
    ns = fs[len(er):][:3]
    nt = ft[len(er):][:3]
    pu_next = step_m(pv_u)
    pz_base = step_m(pv_z)
    p_ext = parikh5(el + er)
    pz_next = tuple(pz_base[j] + p_ext[j] for j in range(5))
    return (nx, ny, ns, nt, pu_next, pz_next)


def check_eigenvector(morph: tuple[str, ...]) -> bool:
    for a in range(5):
        lhs = (0, 0)
        for ch in morph[a]:
            lhs = z_add(lhs, L_ZPHI[int(ch)])
        rhs = z_mul((1, -1), L_ZPHI[a])
        if lhs != rhs:
            return False
    return True


def run_box1_check() -> tuple[str, str, str, str, list[int]]:
    """Verbatim Section 1 Box 1 zero-float check."""
    f5 = ('01', '23', '4', '21', '0')
    w = '0'
    for _ in range(7):
        w = ''.join(f5[int(c)] for c in w)
    p3 = ''.join(('1','0','2','0','0')[int(c)] for c in w)
    gf = ''.join(('01','0','1','0','0')[int(c)] for c in w)
    gr = ''.join(('01','10','','11','00')[int(c)] for c in w)
    f2 = lambda s: len({s[i:i+2] for i in range(len(s)-1)})
    c2 = [f2(s) for s in (w, p3, gr, gf)]
    assert len(w) == 44 and c2 == [9, 5, 4, 3]
    assert -144 * 55 + 89 * 89 == 1
    assert gr[:10] == '0110110010'
    return w, p3, gf, gr, c2


def main() -> None:
    e = Emitter()

    # 1. Section 1 instant exact check
    w7, p3_7, gf_7, gr_7, c2_vals = run_box1_check()
    c2_b5, c2_pi3, c2_grf, c2_gfib = c2_vals
    e.check('sec1_box_identities', len(w7) == 44 and c2_vals == [9, 5, 4, 3])
    e.check('sec1_unit_norm', -144 * 55 + 89 * 89 == 1)
    e.emit('box_len', len(w7), note='Length of f_5^7(0)')
    e.emit('box_c2_b5', c2_b5, note='p_{b_5}(2)')
    e.emit('box_c2_pi3', c2_pi3, note='p_{pi_3(b_5)}(2)')
    e.emit('box_c2_grf', c2_grf, note='p_{g_rf(b_5)}(2)')
    e.emit('box_c2_gfib', c2_gfib, note='p_{g_fib(b_5)}(2)')
    e.emit('box_grf10', gr_7[:10], note='Opening 10 bits of g_rf(b_5)')
    e.emit('b5_prefix_27', w7[:27], note='Opening 27 letters of b_5')

    # 2. Eigenvector, 8 inclusions, 10,000-letter exact coding, 17 orbit steps, XYX fragments
    e.check('eigenvector_lambda_prime', check_eigenvector(F5))
    intervals, shifts = interval_table()
    neg_inv_phi = (Fraction(1), Fraction(-1))
    inc_ok = 0
    for a in range(5):
        lo, hi = intervals[a]
        pref = (Fraction(0), Fraction(0))
        for ch_s in F5[a]:
            ch = int(ch_s)
            img_lo = q_add(q_mul(neg_inv_phi, hi), pref)
            img_hi = q_add(q_mul(neg_inv_phi, lo), pref)
            t_lo, t_hi = intervals[ch]
            assert not q_lt(img_lo, t_lo) and not q_lt(t_hi, img_hi)
            inc_ok += 1
            pref = q_add(pref, (Fraction(L_ZPHI[ch][0]), Fraction(L_ZPHI[ch][1])))
    e.check('coding_8_inclusions', inc_ok == 8)
    e.emit('coding_inclusions', inc_ok, note='Number of verified affine sub-interval inclusions')

    b5_long = iter_morph(19, '0', F5)
    coding_n = 10000
    assert len(b5_long) >= coding_n
    x_cur = (0, 0)
    coding_viols = 0
    orbit_17: list[tuple[int, int, str]] = []
    coding_checked = 0
    for p in range(coding_n):
        ch = int(b5_long[p])
        if p < 17:
            orbit_17.append((x_cur[0], x_cur[1], b5_long[p]))
        xq = (Fraction(x_cur[0]), Fraction(x_cur[1]))
        lo, hi = intervals[ch]
        if not (q_lt(lo, xq) and q_lt(xq, hi)):
            coding_viols += 1
        x_cur = z_add(x_cur, L_ZPHI[ch])
        coding_checked += 1
    e.check('coding_10000_exact', coding_viols == 0)
    e.emit('coding_check_len', coding_checked, note='Prefix length checked for 5-interval coding')
    e.emit('coding_violations', coding_viols, note='Violations in 10,000-letter coding check')

    for p in (0, 1, 2, 3, 4, 5, 16):
        ax, bx, _ = orbit_17[p]
        e.emit(f'orb_dec_{p}', fmt_zphi_dec((ax, bx), 4), note=f'4-dec approx of x_{p}')

    w8 = iter_morph(8, '0', F5)
    uvu_checked = 0
    uvu_viols = 0
    pref_z = [(0, 0)]
    for ch in w8:
        pref_z.append(z_add(pref_z[-1], L_ZPHI[int(ch)]))
    n8 = len(w8)
    for i in range(n8):
        for lu in range(1, n8):
            if i + 2 * lu >= n8:
                break
            u = w8[i:i + lu]
            for lv in range(1, n8 - i - 2 * lu + 1):
                j = i + lu + lv
                if w8[j:j + lu] == u:
                    uvu_checked += 1
                    lu_z = z_sub(pref_z[i + lu], pref_z[i])
                    lv_z = z_sub(pref_z[j], pref_z[i + lu])
                    prod = z_mul(lu_z, lv_z)
                    if z_is_pos(prod) or prod == (0, 0):
                        uvu_viols += 1
    e.check('xyx_f8_uvu_zero_viols', uvu_viols == 0 and uvu_checked == 1452)
    e.emit('xyx_f8_len', n8, note='Length of f_5^8(0)')
    e.emit('xyx_f8_count', uvu_checked, note='Number of uvu fragments checked in f_5^8(0)')

    # 3. Four-tier complexity (0..40) and Rote-Fibonacci 9-pair conjugacy
    for x in range(5):
        assert morph_word(TAU[x], DEC_TAU) == morph_word(DEC_TAU[x], F5)
        assert morph_word(DEC_TAU[x], G_RF) == G_RF_DEC[x]
        assert G_FIB[x] == SIGMA01[int(PI3[x])]
    for k in range(11):
        assert morph_word(iter_morph(k, '0', TAU), DEC_TAU) == iter_morph(k, '0', F5)

    ov_l = ('', '0', '', '', '')
    ov_r = ('', '', '1', '', '1')

    def phi_pair(x: int, y: int) -> str:
        gx, gy = G_RF_DEC[x], G_RF_DEC[y]
        return ('1' if gx[0] == gx[1] else '0') + ('1' if gx[1] == gy[0] else '0')

    def phi_chain(word: str) -> str:
        return ''.join(phi_pair(int(word[i]), int(word[i + 1])) for i in range(len(word) - 1))

    pair_ok = 0
    for pair in TAU_PAIRS:
        x, y = int(pair[0]), int(pair[1])
        w_pair = TAU[x] + TAU[y][0]
        ph = phi_pair(x, y)
        ch = phi_chain(w_pair)
        assert ov_l[x] + ch + ov_r[y] == ov_r[x] + morph_word(ph, FIB) + ov_l[y]
        pair_ok += 1
    e.check('rote_9pair_conjugacy', pair_ok == 9)

    b5_16 = iter_morph(16, '0', F5)
    pi3_16 = morph_word(b5_16, PI3)
    gfib_16 = morph_word(b5_16, G_FIB)
    grf_16 = morph_word(b5_16, G_RF)
    fib_20 = iter_morph(20, '0', FIB)

    st = 0
    out_t = []
    for ch in fib_20[:4000]:
        out_t.append(('00' if ch == '0' else '0') if st == 0 else ('11' if ch == '0' else '1'))
        st = 1 - st
    r_trans = ''.join(out_t)
    r_bits = ['0']
    for k in range(1, min(len(r_trans), len(fib_20))):
        r_bits.append(str(int(r_bits[-1]) ^ (1 - int(fib_20[k]))))
    r_diff = ''.join(r_bits)
    m_tr = min(len(r_trans), len(r_diff))
    assert r_trans[:m_tr] == r_diff[:m_tr]
    m_pt = min(len(grf_16), len(r_diff) + 1)
    r_compl = ''.join('1' if c == '0' else '0' for c in r_diff[:m_pt - 1])
    assert grf_16[:m_pt] == '0' + r_compl
    e.emit('rote_trans_bits', m_tr, note='Bits verified for T_0(f) = r')
    e.emit('rote_point_bits', m_pt, note='Bits verified for g_rf(b_5) = 0 . compl(r)')

    comp_max_n = 40
    comp_last_n = 0
    for n in range(comp_max_n + 1):
        s_b5 = {b5_16[i:i + n] for i in range(len(b5_16) - n + 1)}
        s_p3 = {pi3_16[i:i + n] for i in range(len(pi3_16) - n + 1)}
        s_gf = {gfib_16[i:i + n] for i in range(len(gfib_16) - n + 1)}
        s_fb = {fib_20[i:i + n] for i in range(len(fib_20) - n + 1)}
        s_gr = {grf_16[i:i + n] for i in range(len(grf_16) - n + 1)}
        s_ro = {r_diff[i:i + n] for i in range(len(r_diff) - n + 1)}
        assert len(s_b5) == 4 * n + 1
        assert len(s_p3) == 2 * n + 1
        assert s_gf == s_fb and len(s_gf) == n + 1
        assert s_gr == s_ro and len(s_gr) == (1 if n == 0 else 2 * n)
        comp_last_n = n
    e.check('four_tier_complexity_n40', True)
    e.emit('comp_check_max_n', comp_last_n, note='Exact factor-complexity replay bound')

    # 4. Cayley-Hamilton M^6, 338 seeds -> 336 summaries, 2,016 branches, Tables 2 & 3
    m_mat = (
        (1, 0, 0, 0, 1),
        (1, 0, 0, 1, 0),
        (0, 1, 0, 1, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
    )
    b_mat = m_mat
    for _ in range(5):
        b_mat = mat_mul(b_mat, m_mat)
    b2 = mat_mul(b_mat, b_mat)
    b3 = mat_mul(b2, b_mat)
    for i in range(5):
        for j in range(5):
            ident = 1 if i == j else 0
            assert b3[i][j] - 19 * b2[i][j] + 19 * b_mat[i][j] - ident == 0
    e.check('cayley_hamilton_m6', True)
    # Compute exact Perron/sharp p_0 >= 41 discriminant terms from 2*phi^3*(2+phi^2) = 10 + 18*phi
    phi2 = (1, 1)
    phi3 = z_mul(phi2, (0, 1))
    two_plus_phi2 = z_add((2, 0), phi2)
    thresh_z = z_mul((2, 0), z_mul(phi3, two_plus_phi2))  # (10, 18)
    rem_z = z_sub((41, 0), thresh_z)  # (31, -18)
    # 10 + 18*phi < 41  <=>  (2*10+18) + 18*sqrt(5) < 82  <=>  9*sqrt(5) < 22
    perron_sqrt_coeff = thresh_z[1] // 2
    perron_int_side = (82 - (2 * thresh_z[0] + thresh_z[1])) // 2
    perron_lhs = perron_sqrt_coeff * perron_sqrt_coeff * 5
    perron_rhs = perron_int_side * perron_int_side
    # 31 - 18*phi > (7 - sqrt(5))/4  <=>  4*(2*31 - 18) - 14 > (4*18 - 2)*sqrt(5)  <=>  81 > 35*sqrt(5)
    sharp_int_side = (4 * (2 * rem_z[0] + rem_z[1]) - 14) // 2
    sharp_sqrt_coeff = (4 * (-rem_z[1]) - 2) // 2
    sharp_lhs = sharp_int_side * sharp_int_side
    sharp_rhs = 5 * sharp_sqrt_coeff * sharp_sqrt_coeff
    e.check('perron_sharp_p41_bounds', perron_lhs < perron_rhs and sharp_lhs > sharp_rhs)
    e.emit('bound_lhs_405', perron_lhs, note='(9*sqrt(5))^2')
    e.emit('bound_rhs_484', perron_rhs, note='22^2')
    e.emit('bound_lhs_6561', sharp_lhs, note='81^2')
    e.emit('bound_rhs_6125', sharp_rhs, note='5 * 35^2')

    g10 = tuple(iter_morph(10, str(a), F5) for a in range(5))
    seed_words = set()
    summaries = {}
    for ab in TWO_FACTORS:
        w = g10[int(ab[0])] + g10[int(ab[1])]
        n = len(w)
        for p in range(1, 41):
            for m in (1, 2):
                for i in range(3, n - p - m - 2):
                    if all(w[i + j] == w[i + j + p] for j in range(m)):
                        if w[i - 1] != w[i + p - 1] and w[i + m] != w[i + p + m]:
                            seed_words.add((p, m, w[i - 3:i + p + m + 3]))
                            s0 = (
                                w[i - 3:i],
                                w[i + p - 3:i + p],
                                w[i + p + m:i + p + m + 3],
                                w[i + m:i + m + 3],
                                parikh5(w[i:i + p]),
                                parikh5(w[i + p:i + p + m]),
                            )
                            summaries[s0] = (p, m)
    growing, bdd_pos, bdd_zero, extremal_sum = 0, 0, 0, 0
    for s0 in sorted(summaries):
        orb = [s0]
        for _ in range(25):
            orb.append(step_summary(orb[-1]))
        assert orb[8][:4] == orb[2][:4]
        es = [(-4 * sum(s[5]) - 4, 2 * sum(s[4]) + 1) for s in orb]
        assert z_is_pos(es[0]) and z_is_pos(es[1])
        has_bdd = False
        for r in range(6):
            e0, e1, e2, e3 = es[2 + r], es[8 + r], es[14 + r], es[20 + r]
            a0 = z_add(z_sub(e2, z_add(e1, e1)), e0)
            a1 = z_add(z_sub(e3, z_add(e2, e2)), e1)
            inc_ok = z_is_pos(e0) and z_is_pos(z_sub(e1, e0)) and z_is_pos(a0) and z_is_pos(z_sub(a1, a0))
            r0 = z_sub(z_mul(LAM_ZPHI, z_sub(e2, e1)), z_sub(e1, e0))
            r1 = z_sub(z_mul(LAM_ZPHI, z_sub(e3, e2)), z_sub(e2, e1))
            k_val = z_sub(z_mul(LAM_ZPHI, e1), e0)
            b_pos = r0 == (0, 0) and r1 == (0, 0) and z_is_pos(e0) and z_is_pos(k_val)
            b_zero = r0 == (0, 0) and r1 == (0, 0) and z_is_pos(e0) and k_val == (0, 0)
            assert inc_ok or b_pos or b_zero
            if inc_ok:
                growing += 1
            elif b_pos:
                bdd_pos += 1
                has_bdd = True
            else:
                bdd_zero += 1
                has_bdd = True
                assert e0 == (-144, 89) and e1 == (-2584, 1597)
        if has_bdd:
            extremal_sum += 1
    e.check('seeds_sharp_exhaustive', len(seed_words) == 338 and len(summaries) == 336 and growing == 1938 and bdd_pos == 70 and bdd_zero == 8)
    e.emit('seed_count', len(seed_words), note='Exhaustive seed count for p_0 <= 40')
    e.emit('summary_count', len(summaries), note='Distinct seed summaries')
    e.emit('extremal_summary_count', extremal_sum, note='Summaries with bounded/decaying branch')
    e.emit('branch_total', growing + bdd_pos + bdd_zero, note='Total residue branches 336 * 6')
    e.emit('branch_growing', growing, note='Growing sharp branches')
    e.emit('branch_bounded', bdd_pos, note='Bounded K > 0 sharp branches')
    e.emit('branch_extremal', bdd_zero, note='Extremal K = 0 sharp branches')

    # Extremal seed orbit and Fibonacci closed form
    seed = ('123', '301', '421', '104', parikh5('01'), parikh5('0'))
    orb = [seed]
    for _ in range(36):
        orb.append(step_summary(orb[-1]))
    fib_num = [0, 1]
    for _ in range(50):
        fib_num.append(fib_num[-1] + fib_num[-2])

    for k in (0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 18, 21, 24):
        pk = sum(orb[k][4])
        mk = sum(orb[k][5])
        wk = pk + mk
        dk = (-2 * mk, pk)
        e.emit(f'ext_p_{k}', pk, note=f'Extremal period p_{k}')
        e.emit(f'ext_m_{k}', mk, note=f'Extremal overlap m_{k}')
        e.emit(f'ext_w_{k}', wk, note=f'Extremal factor length |w_{k}|')
        e.emit(f'ext_exp_{k}', fmt_ratio_dec(wk, pk, 6), note=f'Exponent |w_{k}|/p_{k}')
        e.emit(f'ext_d_{k}', fmt_zphi_dec(dk, 6), note=f'Deficit D_{k}')

    for j in range(6):
        k = 6 + 6 * j
        pk = sum(orb[k][4])
        mk = sum(orb[k][5])
        ek = (-4 * mk - 4, 2 * pk + 1)
        fa, fb = -fib_num[12 + 6 * j], fib_num[11 + 6 * j]
        assert ek == (fa, fb)
        assert z_mul(ek, (fib_num[10 + 6 * j], fib_num[11 + 6 * j])) == (1, 0)
        e.emit(f'fib_p_{j}', pk, note=f'Branch period p_{{6+6*{j}}}')
        e.emit(f'fib_m_{j}', mk, note=f'Branch overlap m_{{6+6*{j}}}')
        e.emit(f'fib_a_{j}', fa, note=f'-F_{{12+6*{j}}}')
        e.emit(f'fib_b_{j}', fb, note=f'F_{{11+6*{j}}}')
        e.emit(f'fib_dec_{j}', fmt_zphi_dec(ek, 9), note=f'9-dec value of E_{j}')

    # Exact constants
    e.emit('crit_dec6', fmt_qphi_dec((Fraction(1), Fraction(1, 2)), 6), note='(5+sqrt(5))/4 to 6 decimals')
    e.emit('def_inf_dec6', fmt_qphi_dec((Fraction(2), Fraction(-1, 2)), 6), note='(7-sqrt(5))/4 to 6 decimals')

    # Exact algebraic derivation of the six residue-class deficit limits from the orbit:
    # R_0 = R_1 = 0 => K_r = Lambda*E_1 - E_0 is constant, so
    # lim_{j->infty} D_j^{(r)} = (1/2) * (4 - phi + K_r / (Lambda - 1)) in Q(phi).
    lam_minus_1 = (Fraction(LAM_ZPHI[0] - 1), Fraction(LAM_ZPHI[1]))
    inv_lam_m1 = (Fraction(-3, 4), Fraction(1, 2))
    assert q_mul(lam_minus_1, inv_lam_m1) == (Fraction(1), Fraction(0))
    lam_q = (Fraction(LAM_ZPHI[0]), Fraction(LAM_ZPHI[1]))
    lam4 = q_mul(q_mul(lam_q, lam_q), q_mul(lam_q, lam_q))
    derived_ks: list[tuple[int, int]] = []
    derived_lims: list[tuple[Fraction, Fraction]] = []
    for r in range(6):
        e_vals = [
            (
                -4 * sum(orb[2 + r + 6 * j][5]) - 4,
                2 * sum(orb[2 + r + 6 * j][4]) + 1,
            )
            for j in range(4)
        ]
        e0, e1, e2, e3 = e_vals
        r0 = z_sub(z_mul(LAM_ZPHI, z_sub(e2, e1)), z_sub(e1, e0))
        r1 = z_sub(z_mul(LAM_ZPHI, z_sub(e3, e2)), z_sub(e2, e1))
        assert r0 == (0, 0) and r1 == (0, 0)
        k_r = z_sub(z_mul(LAM_ZPHI, e1), e0)
        k_over = q_mul((Fraction(k_r[0]), Fraction(k_r[1])), inv_lam_m1)
        lim_r = q_mul(
            (Fraction(1, 2), Fraction(0)),
            q_add((Fraction(4), Fraction(-1)), k_over),
        )
        p_late = sum(orb[2 + r + 24][4])
        m_late = sum(orb[2 + r + 24][5])
        d_late = (Fraction(-2 * m_late), Fraction(p_late))
        e0_q = (Fraction(e0[0]), Fraction(e0[1]))
        lhs_4 = q_mul((Fraction(2), Fraction(0)), q_sub(d_late, lim_r))
        assert q_mul(lam4, lhs_4) == q_sub(e0_q, k_over)
        derived_ks.append(k_r)
        derived_lims.append(lim_r)
        e.emit(f'res_k_a_{r}', k_r[0], note=f'Constant term of K_{r} = Lambda*E_1 - E_0')
        e.emit(f'res_k_b_{r}', k_r[1], note=f'Phi coefficient of K_{r} = Lambda*E_1 - E_0')
        e.emit(f'res_lim_{r}', fmt_qphi_dec(lim_r, 4), note=f'Derived residue limit c_{r}')
    e.check(
        'extremal_six_residue_limits_derived',
        derived_ks == [(20, 32), (8, 8), (4, 4), (4, 8), (0, 0), (12, 20)]
        and derived_lims == [
            (Fraction(5, 2), Fraction(1, 2)),
            (Fraction(1), Fraction(1, 2)),
            (Fraction(3, 2), Fraction(0)),
            (Fraction(5, 2), Fraction(-1, 2)),
            (Fraction(2), Fraction(-1, 2)),
            (Fraction(5, 2), Fraction(0)),
        ],
    )

    # 5. Structural checks: S involution, imbalance w_0..w_5, F_5 avoidance, A005252
    c_inv = (Fraction(0), Fraction(1, 2))
    for a in range(5):
        lo, hi = intervals[a]
        t_lo = q_add(lo, shifts[a])
        t_hi = q_add(hi, shifts[a])
        sa = int(SWAP34[a])
        assert (q_sub(c_inv, t_hi), q_sub(c_inv, t_lo)) == intervals[sa] and shifts[sa] == shifts[a]
    e.check('involution_s_exact', True)

    u_word = ''
    for k in range(6):
        assert sum(PSI_WEIGHT[int(c)] for c in u_word) == k
        e.emit(f'unbal_len_{k}', len(u_word), note=f'Length of balance witness w_{k}')
        u_word = '423' + iter_morph(4, u_word, F5)

    for pat in F5_FORBIDDEN:
        rev_pat = ''.join(SWAP34[int(c)] for c in reversed(pat))
        assert rev_pat in F5_FORBIDDEN
        for ab in TWO_FACTORS:
            assert pat not in (g10[int(ab[0])] + g10[int(ab[1])])
    e.check('f5_avoidance_16', len(F5_FORBIDDEN) == 16)

    v = (1, 0, 0, 0, 0)
    lens = []
    for _ in range(26):
        lens.append(sum(v))
        v = step_m(v)
    for k in range(21):
        assert lens[k + 5] + lens[k + 2] == lens[k + 4] + lens[k + 3] + lens[k + 1] + lens[k]
    e.check('a005252_rec_21', True)

    # 6. Eight non-tautological negative mutations
    mut_caught = 0
    if not check_eigenvector(('01', '23', '4', '20', '0')):
        mut_caught += 1
    w_mut2 = iter_morph(10, '0', ('01', '23', '4', '12', '0'))
    if len({w_mut2[i:i + 2] for i in range(len(w_mut2) - 1)}) != 9:
        mut_caught += 1
    # M3: shift c_0 = -1/2 by +1/10 breaks inclusion for a=2 -> 4
    c0_bad = (Fraction(-2, 5), Fraction(0))
    img_hi_bad = q_mul(neg_inv_phi, c0_bad)
    if q_lt(img_hi_bad, intervals[4][0]):
        mut_caught += 1
    # M4: perturb g_fib(2) -> 0 breaks L_3
    gf_bad = morph_word(b5_16[:500], ('01', '0', '0', '0', '0'))
    if {gf_bad[i:i + 3] for i in range(len(gf_bad) - 2)} != {fib_20[i:i + 3] for i in range(500)}:
        mut_caught += 1
    # M5: margin bracket 1.190 vs 1.191 on extremal D_6..D_36
    fail_1190 = sum(1 for j in range(6) if not q_lt((Fraction(1190, 1000), Fraction(0)), (Fraction(-2 * sum(orb[6 + 6 * j][5])), Fraction(sum(orb[6 + 6 * j][4])))))
    fail_1191 = sum(1 for j in range(6) if not q_lt((Fraction(1191, 1000), Fraction(0)), (Fraction(-2 * sum(orb[6 + 6 * j][5])), Fraction(sum(orb[6 + 6 * j][4])))))
    if fail_1190 == 0 and fail_1191 > 0:
        mut_caught += 1
    # M6: corrupt B_{0,0} by +1 breaks Cayley-Hamilton
    b_bad = tuple(tuple(b_mat[i][j] + (1 if i == 0 and j == 0 else 0) for j in range(5)) for i in range(5))
    b_bad2 = mat_mul(b_bad, b_bad)
    b_bad3 = mat_mul(b_bad2, b_bad)
    if any(b_bad3[i][j] - 19 * b_bad2[i][j] + 19 * b_bad[i][j] - (1 if i == j else 0) != 0 for i in range(5) for j in range(5)):
        mut_caught += 1
    # M7: swap g_rf(3) <-> g_rf(4) breaks pointwise identity
    grf_bad = morph_word(b5_16[:200], ('01', '10', '', '00', '11'))
    if grf_bad[:20] != grf_16[:20]:
        mut_caught += 1
    # M8: tighten sharp constant by +1 gives E_0 = (-145, 89) < 0
    if not z_is_pos((-145, 89)):
        mut_caught += 1
    e.check('negative_mutations_8', mut_caught == 8)
    e.emit('neg_mutations_caught', mut_caught, note='Non-tautological negative mutations caught')

    e.save()


if __name__ == '__main__':
    main()
