# Badkobeh and Ochem's Word `b5`: Lean 4 + Mathlib Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490746.svg)](https://doi.org/10.5281/zenodo.24490746)

Companion paper, verification archive, and prior-work search logs:
<https://mathdiscoveries.org/results/badkobeh-ochem-word-b5>

Main results: 4 of 4 headline questions and observations (Q1, Q2, O1, O2) and 10 of 10 theorem parts in pure-kernel Lean 4 (100%, all compared in Palomar; 0 certificate-only, 0 written-only).

Unconditional Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization (523 audited declarations in `BadkobehOchemB5`, 23 compared theorems in `Challenge.lean` / `Solution.lean`, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only) resolving all four questions and observations (Q1, Q2, O1, O2) from Badkobeh and Ochem (*Theoret. Comput. Sci.* 588, 2015) and all ten theorem parts (Theorems 1–5) of the companion paper for the 5-letter fixed point `b5 = f5^ω(0)` (`0 ↦ 01, 1 ↦ 23, 2 ↦ 4, 3 ↦ 21, 4 ↦ 0`).

## Compared Theorems (`Challenge.lean` / `Solution.lean`)

1. `b5_codes_interval_translation` — **Theorem 1(A)**: 5-interval coding of `b5` via the golden-ratio 3-interval exchange on `(-φ²/2, φ³/2)`.
2. `b5_factor_complexity` — **Theorem 2(A), (Q1)**: exact factor complexity `4n + 1` for all `n ≥ 0`.
3. `b5_sturmian_projection` — **Theorem 2(B), (O1)**: exact factor-set equality `L_n(g_fib(b5)) = L_n(f)` with complexity `n + 1`.
4. `b5_rote_fibonacci_projection` — **Theorem 3(B), (O2)**: exact factor-set equality `L_n(g_rf(b5)) = L_n(r)` with complexity `2n` (`n ≥ 1`).
5. `b5_critical_exponent` — **Theorem 4(A)–(B), (Q2)**: exact unattained critical exponent `E(b5) = (5 + √5) / 4`.
6. `b5_sharp_second_order_and_deficit` — **Theorem 4(A)–(B)**: sharp second-order bound `|w|/p < (5 + √5)/4 - (7 - √5)/(8p)` and exact unattained deficit infimum `(7 - √5)/4`.
7. `b5_asymp_critExp_and_irrational` — **Theorem 4(B)**: asymptotic critical exponent `E*(b5) = (5 + √5)/4` (period threshold) and irrationality of `E(b5)`.
8. `b5_language_rev_swap34_invariant` — **Theorem 5(A)**: invariance of the factor language under reversal composed with `3 ↔ 4`.
9. `pi3B5_factor_complexity` — **Theorem 2(B)**: ternary 3-IET collapse `π₃(b5)` complexity `2n + 1`.
10. `b5_not_C_balanced` — **Theorem 5(B)**: unbounded balance defect (`b5` is not `C`-balanced for any `C`).
11. `fB5_iter_length_rec` — **Theorem 5(A)**: exact 5th-order length recurrence for the iterate lengths of every starting word.
12. `b5_orbit_iet_eq` — **Theorem 1(A)**: 3-IET self-map `T : J \ {-1/2, (φ - 1)/2} → J` and exact orbit equation `x_{p+1} = T(x_p)`.
13. `b5_uvu_opposite_signs_and_bipartite` — **Theorem 1(B)**: opposite-sign and contraction law for `uvu` factors and proper 2-coloring of `Rel(b5)` by `1_{λ' > 0}`.
14. `b5_avoids_odd_cycle_xyx` — **Theorem 1(B)**: avoidance of the XYX-formula of every loopless digraph with an odd cycle.
15. `b5_avoids_C3_TT_Kn` — **Theorem 1(B)**: avoidance of `C₃`, every transitive tournament `TT_n` (`n ≥ 3`), and every complete loopless digraph `K_n` (`n ≥ 3`).
16. `b5_gFib_factorization_and_fib_complexity` — **Theorem 2(B)**: `g_fib = σ₀₁ ∘ π₃` on finite words and on `b5`, and `p_f(n) = n + 1`.
17. `b5_rote_fibonacci_pointwise_and_transducer` — **Theorem 3(A)**: 2-state transducer equivalence `T₀(f) = r`, pointwise identity `g_rf(b5)[0] = 0` and `g_rf(b5)[k + 1] = ¬r[k]`, and complemented first differences equal to `f`.
18. `b5_rote_fibonacci_compl_invariant_and_complexity` — **Theorem 3(B)**: bitwise-complement invariance of `g_rf(b5)` and `r`, `p_r(n) = 2n` (`n ≥ 1`), and `p_{g_rf(b5)}(0) = 1`.
19. `b5_sharp_deficit_gt_and_squarefree` — **Theorem 4(A)**: strict deficit lower bound `φp - 2(|w| - p) > (7 - √5)/4 = 2 - φ/2` and unconditional square-freeness.
20. `b5_extremal_fib_closed_form_and_optimal` — **Theorem 4(B)**: exact Fibonacci closed form `E_j = -F_{12+6j} + F_{11+6j} φ = φ^{-(11+6j)} > 0` realized by periodic factors of `b5`, optimality for arbitrarily large periods `P₀`, length-threshold `E*(b5) = (5 + √5)/4`, and `(5 + √5)/4 = 1 + φ/2`.
21. `b5_invS_symmetry` — **Theorem 5(A)**: geometric involution `S(x) = φ/2 - x` satisfying `S(T(P_a)) = P_{swap34(a)}` and `T(S(T(x))) = S(x)`.
22. `b5_avoids_F5_and_invariant` — **Theorem 5(A)**: `revSwap34`-invariance of Badkobeh–Ochem's 16-element set `F₅` and avoidance of every factor in `F₅`.
23. `fB5_iter_zero_length_eq_a005252` — **Theorem 5(A)**: exact 4th-order `A005252` recurrence and single-seed identity `|f5^k([0])| = A005252(k + 3)` for every `k ≥ 0`.

## Verification

```sh
lake build BadkobehOchemB5 BadkobehOchemB5.Verify Challenge Solution
lake env lean BadkobehOchemB5/Verify.lean
```

## Disclosure & License

Generated and checked by AI research agents built and directed by **Tyler B. Hughes**. No human mathematician has yet refereed the proof. Licensed under Apache-2.0.
