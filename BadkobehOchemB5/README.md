# `BadkobehOchemB5` — Complete Formalization of Badkobeh–Ochem (*TCS* 2015) `b_5` (v2)

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of
the complete unconditional resolution of **all four** questions and observations **(Q1), (Q2), (O1), and (O2)**
from Badkobeh & Ochem (*Theoret. Comput. Sci.* 588, 2015, Sections 3 & 5; also Ochem & Rosenfeld,
*Electron. J. Combin.* 28(1) #P1.4, 2021) for the 5-letter fixed point `b_5 = f_5^ω(0)`
(`0 ↦ 01, 1 ↦ 23, 2 ↦ 4, 3 ↦ 21, 4 ↦ 0`), together with sharp second-order critical-exponent
bounds, asymptotic critical exponent `E*(b_5)`, irrationality of `E(b_5)`, geometric reversal–swap
symmetry, ternary 3-IET collapse (`2n + 1`), unbounded balance defect, Badkobeh–Ochem `F_5`
avoidance, and the exact 5th-order `A005252` prefix-length recurrence.

- **Library footprint:** `8` proof modules plus `Verify.lean` (`11,849` total lines in the
  library), with **`523`** public `theorem`/`lemma` declarations (`353` baseline + `170`
  additive v2 declarations; `0` private theorems), every one listed in `Verify.lean`.
  `Sanity.lean` (definition tests, eight binder-inhabitation checks, and the `C3` hypothesis-satisfiability witness for `HasOddCycle G` in `b5_avoids_odd_cycle_xyx`)
  imports `Challenge` (testing the compared definitions and theorem hypotheses) and is not imported by the library.
- **Axiom & hygiene receipt:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`,
  `0` `unsafe`/`implemented_by`/`@[extern]`; standard 3 axioms only. The per-declaration axiom
  output is `BadkobehOchemB5/axioms.out` and the kernel receipt is `BadkobehOchemB5/receipt.json`.

---

## Module Architecture

| File | Lines | Thms/Lems | Mathematical Content |
|---|---:|---:|---|
| `BadkobehOchemB5.lean` | 14 | 0 | Root library import aggregator (baseline + 3 additive v2 modules). |
| `BadkobehOchemB5/Defs.lean` | 1,515 | 137 | Baseline: `φ = (1 + √5) / 2`, irrationality of `√5` & `ℚ`-independence of `{1, φ}`, `QSqrt5` & `ZPhi`, `fB5`, `b5 : ℕ → Fin 5`, `blockStart`, `l'` / `lambda'`, `-1 / φ` scaling, **5-interval coding (`b5_codes_interval_translation`)**, cylinder convexity, and XYX digraph definitions. |
| `BadkobehOchemB5/ComplexityAndSturmian.lean` | 2,023 | 66 | Baseline: cut-interval partitioner, `fibWord`, `gFib` / `gFibB5`, `rotR`, 1D Kronecker density, `b5_orbit_dense_in_J`, **Corollary B (`b5_sturmian_projection`, `fibWord_factor_complexity`, `gFibB5_factor_complexity`)**, `ietT` / `ietTInv`, `ietT_no_connections`, and **Corollary A (`b5_factor_complexity` = `4 * n + 1`)**. |
| `BadkobehOchemB5/SeedsCert.lean` | 1,045 | 55 | Baseline: pure-kernel `rfl` / `decide` certificates over `Sym5 ≃ Fin 5`, 2-factor closure, 3-factor context extensions, `f_5^5` primitivity, `g10Val`, 336-entry `seedBucket` table (all 338 seeds), 26-step positivity `all_seedBuckets_valid`, and `extremalSeed_cert`. |
| `BadkobehOchemB5/CriticalExponent.lean` | 2,704 | 84 | Baseline: `IsPeriod`, `critExp`, runs, `Φ`, desubstitution, `p_0 ≥ 41`, `M^6` Cayley–Hamilton, **`b5_exponent_lt_crit`**, **`b5_squarefree`**, **`b5_sup_exponent_ge_crit`**, **`b5_critical_exponent_eq`**, and **`b5_critical_exponent_not_attained`**. |
| `BadkobehOchemB5/XYXRelation.lean` | 189 | 11 | Baseline: unconditional **`b5_uvu_opposite_signs`**, **`b5_relation_bipartite`**, **`b5_avoids_odd_cycle_xyx`**, **`b5_avoids_C3`**, **`b5_avoids_TT`**, and **`b5_avoids_Kn`**. |
| `BadkobehOchemB5/RoteFibonacci.lean` | 1,551 | 84 | **v2 (additive):** Complete resolution of Badkobeh–Ochem (2015, Sec. 5) Observation **(O2)** — 5-block factorization `b_5 = decTau(tauB5^ω(0))`, 9-pair telescoping conjugacy with `fibMorph`, exact complemented first-difference identity `(gRfB5 k == gRfB5 (k + 1)) = fibWord k`, exact equivalence between Du–Mousavi–Schaeffer–Shallit's 2-state transducer `roteFibTransducer` and `roteFib`, exact pointwise identity `gRfB5 = 0 · complement(roteFib)`, exact factor-set equality `FactorsOfLen gRfB5 n = FactorsOfLen roteFib n`, complement invariance, and exact Rote factor complexity `2 * n` (`n ≥ 1`). |
| `BadkobehOchemB5/SharpCriticalExponent.lean` | 1,263 | 30 | **v2 (additive):** Sharp second-order critical-exponent upper bound `|w| / p < (5 + √5) / 4 - (7 - √5) / (8 * p)` and strict deficit bound `(7 - √5) / 4 < φ * p - 2 * (|w| - p)` via pure-kernel `rfl` certification of `summarySharpE` on all 336 `seedBucket` summaries + `p_0 ≥ 41` analytic bound, exact Fibonacci closed form `1 / φ ^ (11 + 6 * j)` on `k = 6 + 6 * j` of `extremalSeedSummary`, exact deficit infimum `(7 - √5) / 4` (not attained), exact asymptotic critical exponent `E*(b_5) = (5 + √5) / 4`, and `Irrational (critExp b5)`. |
| `BadkobehOchemB5/StructuralProperties.lean` | 1,004 | 56 | **v2 (additive):** Geometric reversal + `(3 ↔ 4)` symmetry via `invS(x) = φ / 2 - x` (`b5_language_rev_swap34_invariant`), word-specific five-letter factorization `g_fib = σ_{01} ∘ π_3` (which pairs with the general 3-IET Sturmian morphism theorem of Arnoux et al. 2008 and Lenz–Masáková–Pelantová 2011, Thm. 3) and ternary 3-IET factor complexity `factorComplexity pi3B5 n = 2 * n + 1`, unbounded balance defect (`b5_not_C_balanced` for every `C : ℕ` via integer `(-1)`-eigenvector `ψ`), Badkobeh–Ochem Theorem 1 `F_5` avoidance (`b5_avoids_F5`), and exact 5th-order `A005252` prefix-length recurrence (`fB5_iter_length_rec`). |
| `BadkobehOchemB5/Verify.lean` | 555 | 0 | Imports `BadkobehOchemB5` and runs `#print axioms` on **100% (`523 / 523`)** of all `theorem` and `lemma` declarations across all 8 proof modules. |
| `BadkobehOchemB5/Sanity.lean` | — | 114 | Imports `Challenge`: affirmative and negative tests of the compared `Challenge` definitions, eight binder-inhabitation checks (supplying natural-number or list values and concluding `True`), and the single substantive hypothesis-satisfiability witness using `C3` for `HasOddCycle G` in `b5_avoids_odd_cycle_xyx`. Not imported by the library. |

---

## English-to-Lean Theorem Mapping Table

### Baseline Theorems (Unchanged, 353 declarations)

| Claim / Theorem | Lean Declaration | Exact Meaning |
|---|---|---|
| Irrationality of `√5` & `ℚ`-independence of `{1, φ}` | `BadkobehOchemB5.rat_add_rat_mul_phi_eq_zero` | `(a : ℝ) + (b : ℝ) * φ = 0 → a = 0 ∧ b = 0` for `a, b : ℚ` |
| Exact `ℚ(√5)` & `ℤ[φ]` positivity equivalence | `BadkobehOchemB5.QSqrt5.isPos_iff_toReal_pos`, `BadkobehOchemB5.ZPhi.isPos_iff_toReal_pos` | Pure-rational/integer `isPos` equals `0 < z.toReal` in `ℝ` |
| Non-vanishing & `-1 / φ` scaling of `λ'` | `BadkobehOchemB5.lambdaPrime_ne_zero_of_ne_nil`, `BadkobehOchemB5.lambdaPrime_applyMorph_fB5` | `w ≠ [] → lambda' w ≠ 0` and `lambda' (applyMorph fB5 w) = (-1 / φ) * lambda' w` |
| **Unconditional 5-interval coding of `b_5`** | `BadkobehOchemB5.b5_codes_interval_translation` | For all `p : ℕ`, `x_p = lambda' (prefixOf b5 p) ∈ (-φ^2 / 2, φ^3 / 2)` and `b5 p` is uniquely coded by `P_2, P_0, P_4, P_1, P_3` |
| **Opposite-sign law, bipartite XYX graph & odd-cycle avoidance** | `BadkobehOchemB5.b5_uvu_opposite_signs`, `b5_relation_bipartite`, `b5_avoids_odd_cycle_xyx`, `b5_avoids_C3`, `b5_avoids_TT`, `b5_avoids_Kn` | `uvu` factor with `u ≠ []` and `v ≠ []` `→ λ'(u)λ'(v) < 0 ∧ |λ'(uv)| < |λ'(u)|`; `RelB5` 2-coloured; avoids every loopless digraph with an odd cycle |
| **Resolution of (Q1): Factor complexity `p_{b_5}(n) = 4n + 1`** | `BadkobehOchemB5.b5_factor_complexity`, `b5_factor_complexity_ge_one` | `factorComplexity b5 n = 4 * n + 1` for all `n : ℕ` |
| **Resolution of (O1): Fibonacci Sturmian projection** | `BadkobehOchemB5.b5_sturmian_projection`, `fibWord_factor_complexity`, `gFibB5_factor_complexity` | `FactorsOfLen gFibB5 n = FactorsOfLen fibWord n` and `factorComplexity fibWord n = factorComplexity gFibB5 n = n + 1` for all `n : ℕ` |
| **Resolution of (Q2): Exact critical exponent `(5 + √5) / 4` (not attained) & square-freeness** | `BadkobehOchemB5.b5_exponent_lt_crit`, `b5_squarefree`, `b5_sup_exponent_ge_crit`, `b5_critical_exponent_eq`, `b5_nonempty_critical_exponent_eq`, `b5_critical_exponent_not_attained` | `critExp b5 = (5 + Real.sqrt 5) / 4`, strictly unattained, and `b5` is square-free |

### Additive v2 Beyond-Baseline Theorems (170 new declarations)

| Claim / Theorem | Lean Declaration | Exact Signature / Meaning |
|---|---|---|
| **5-block non-erasing factorization of `b_5`** | `BadkobehOchemB5.b5_eq_decTau_tauWord`, `gRfB5_prefix_eq` | `b5 i = applyMorphInf decTau decTau_nonempty tauWord i` and `prefixOf gRfB5 (gRfStart n) = applyMorph gRf (prefixOf b5 n)` |
| **Complemented first-difference identity** | `BadkobehOchemB5.gRfB5_complDiff_eq_fibWord` | `∀ k : ℕ, (gRfB5 k == gRfB5 (k + 1)) = fibWord k` |
| **Transducer equivalence for Rote–Fibonacci `r`** | `BadkobehOchemB5.roteFibTransducer_eq_roteFib` | `∀ k : ℕ, roteFibTransducer k = roteFib k` (Du–Mousavi–Schaeffer–Shallit Fig. 18 `T_0(fibWord)` = running-parity `roteFib`) |
| **Exact pointwise identity `g_rf(b_5) = 0 · complement(r)`** | `BadkobehOchemB5.gRfB5_zero`, `gRfB5_succ_eq_not_roteFib` | `gRfB5 0 = false` and `∀ k : ℕ, gRfB5 (k + 1) = !(roteFib k)` |
| **Resolution of (O2): Rote–Fibonacci factor-set equality & complement invariance** | `BadkobehOchemB5.b5_rote_fibonacci_projection`, `factorsOfLen_roteFib_eq`, `factorsOfLen_gRfB5_eq`, `roteFib_factors_compl_invariant`, `gRfB5_factors_compl_invariant` | `∀ n : ℕ, FactorsOfLen gRfB5 n = FactorsOfLen roteFib n`; for `n ≥ 1`, equals `{w | w.length = n ∧ complDiff w ∈ FactorsOfLen fibWord (n - 1)}`; closed under bitwise complement |
| **Exact Rote factor complexity `2n` for `n ≥ 1`** | `BadkobehOchemB5.roteFib_factor_complexity`, `gRfB5_factor_complexity`, `gRfB5_factor_complexity_zero` | `1 ≤ n → factorComplexity gRfB5 n = 2 * n`, `1 ≤ n → factorComplexity roteFib n = 2 * n`, and `factorComplexity gRfB5 0 = 1` |
| **Sharp second-order upper bound for the exponent and strict lower bound for the deficit** | `BadkobehOchemB5.b5_sharp_deficit_gt`, `b5_exponent_lt_sharp_second_order` | For every factor `w` of `b5` and period `1 ≤ p`, `(7 - Real.sqrt 5) / 4 < φ * p - 2 * (|w| - p)` and `|w| / p < (5 + Real.sqrt 5) / 4 - (7 - Real.sqrt 5) / (8 * p)` |
| **Exact Fibonacci closed form of extremal deficit branch** | `BadkobehOchemB5.extremal_deficit_closed_form` | `∀ j : ℕ, (summarySharpE ((stepSummary^[6 + 6 * j]) extremalSeedSummary)).toReal = 1 / φ ^ (11 + 6 * j)` |
| **Sharpness & non-attainment of deficit infimum `(7 - √5) / 4`** | `BadkobehOchemB5.b5_sharp_second_order_optimal`, `b5_sharp_deficit_inf_eq`, `b5_sharp_deficit_not_attained` | `sInf (DeficitSet b5) = (7 - Real.sqrt 5) / 4` (never attained), approached with arbitrarily large period `p ≥ max 1 P₀` |
| **Exact asymptotic critical exponent `E*(b_5)` & irrationality** | `BadkobehOchemB5.b5_asymp_critExp_eq`, `b5_critExp_irrational` | `∀ L : ℕ, sSup (AsympExponentSet b5 L) = (5 + Real.sqrt 5) / 4` and `Irrational (critExp b5)` |
| **Geometric reversal + `(3 ↔ 4)` symmetry** | `BadkobehOchemB5.invS_ietT_inLetterInterval`, `invS_ietT_image_eq`, `b5_language_rev_swap34_invariant` | `S(x) = φ / 2 - x` satisfies `S(T(P_a)) = P_{swap34(a)}` for each letter `a` and `T(S(T(x))) = S(x)` for `x ∈ P_a`, proving `IsFactorInf w b5 ↔ IsFactorInf (revSwap34 w) b5` |
| **Five-letter factorization `g_fib = σ_{01} ∘ π_3` & ternary 3-IET complexity `2n + 1`** | `BadkobehOchemB5.gFib_eq_sigma01_comp_pi3`, `gFibB5_eq_sigma01_pi3B5`, `pi3B5_factor_complexity` | `applyMorph gFib w = applyMorph sigma01 (w.map pi3)`, `gFibB5 = σ_{01}(π_3(b_5))` (pairing with the general Sturmian morphism theorem of Arnoux et al. 2008 / Lenz–Masáková–Pelantová 2011), and `∀ n : ℕ, factorComplexity pi3B5 n = 2 * n + 1` |
| **Unbounded balance defect (`b_5` is not `C`-balanced for any `C`)** | `BadkobehOchemB5.psiB5_applyMorph_fB5`, `unbalWord_isFactor`, `psiB5_unbalWord`, `b5_not_C_balanced`, `b5_not_balanced` | `ψ(f_5(w)) = -ψ(w)` yields `ψ(unbalWord k) = k`, proving `∀ C : ℕ, ∃ n u v a, u.length = n ∧ v.length = n ∧ IsFactorInf u b5 ∧ IsFactorInf v b5 ∧ (C : ℤ) < \|(u.count a : ℤ) - (v.count a : ℤ)\|` |
| **Badkobeh–Ochem (2015) Theorem 1 `F_5` avoidance** | `BadkobehOchemB5.b5_avoids_F5`, `badkobehOchemF5_rev_swap34_invariant` | `∀ w ∈ badkobehOchemF5, ¬ IsFactorInf w b5` (all 16 forbidden factors) and `revSwap34` invariance of `F_5` |
| **Exact 5th-order `A005252` prefix-length recurrence** | `BadkobehOchemB5.stepMZ_charpoly`, `fB5_iter_length_rec`, `fB5_prefix_lengths_0_to_7` | `\|f_5^{k+5}(w)\| + \|f_5^{k+2}(w)\| = \|f_5^{k+4}(w)\| + \|f_5^{k+3}(w)\| + \|f_5^{k+1}(w)\| + \|f_5^k(w)\|` for all `w` and `k` |

---

## Verification Commands

Run from the package root:

```bash
lake build BadkobehOchemB5 BadkobehOchemB5.Verify Challenge Solution
lake env lean BadkobehOchemB5/Verify.lean
lake env lean BadkobehOchemB5/Sanity.lean
```

---

## Trust Boundary

- **100% Unconditional:** Every main theorem takes **zero** unproved certificate parameters or external hypotheses; `b5 = fB5^ω(0)`, `fibWord`, `gFibB5`, `gRfB5`, `roteFib`, `roteFibTransducer`, `pi3B5`, `FactorsOfLen`, `factorComplexity`, `IsPeriod`, `critExp`, `DeficitSet`, `AsympExponentSet`, `badkobehOchemF5`, `LooplessDigraph`, `AvoidsDigraphInf`, and `HasOddCycle` are defined directly from first principles over Mathlib's `ℝ`, `ℚ`, `ℤ`, `ℕ`, `List`, and `Set`.
- **Purely Additive v2 Upgrade:** No statement or proof in the 5 baseline proof modules (`Defs.lean`, `ComplexityAndSturmian.lean`, `SeedsCert.lean`, `CriticalExponent.lean`, `XYXRelation.lean`) changed; later edits there change Mathlib imports and documentation comments.
- **Standard 3 Axioms Only:** Every declaration across all `523 / 523` verified theorems depends at most on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero Forbidden Constructs:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `set_option`, zero `unsafe`, zero `implemented_by`, zero `@[extern]`, zero `partial`, zero `opaque`, and zero compiler warnings (`autoImplicit = false`, `relaxedAutoImplicit = false`).
- **Human Referee Status:** Built and formally checked by AI systems; no human mathematician has yet refereed the proof.
