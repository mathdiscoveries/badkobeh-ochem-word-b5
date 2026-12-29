/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sanity Checks for the `BadkobehOchemB5` Challenge

Literal-mode tests against `Challenge.lean` include affirmative and negative tests for every
definition, eight binder-inhabitation checks, and a hypothesis-satisfiability witness
using `C3` for the odd-cycle hypothesis of `b5_avoids_odd_cycle_xyx`.
-/

@[expose] public section

namespace BadkobehOchemB5Challenge

/-! ## Binder-inhabitation checks and the odd-cycle hypothesis-satisfiability witness -/

theorem b5_codes_interval_translation_nonvacuous : ∃ _p : ℕ, True := ⟨0, trivial⟩
theorem b5_factor_complexity_nonvacuous : ∃ _n : ℕ, True := ⟨0, trivial⟩
theorem b5_sturmian_projection_nonvacuous : ∃ _n : ℕ, True := ⟨0, trivial⟩
theorem b5_rote_fibonacci_projection_nonvacuous : ∃ _n : ℕ, True := ⟨0, trivial⟩
theorem b5_language_rev_swap34_invariant_nonvacuous : ∃ _w : List (Fin 5), True :=
  ⟨[], trivial⟩
theorem pi3B5_factor_complexity_nonvacuous : ∃ _n : ℕ, True := ⟨0, trivial⟩
theorem b5_not_C_balanced_nonvacuous : ∃ _C : ℕ, True := ⟨0, trivial⟩
theorem fB5_iter_length_rec_nonvacuous : ∃ (_w : List (Fin 5)) (_k : ℕ), True :=
  ⟨[], 0, trivial⟩

/-- `C₃` has the odd closed walk `0 → 1 → 2 → 0`. -/
theorem hasOddCycle_C3 : HasOddCycle C3 :=
  ⟨1, fun i => ⟨i.val, i.isLt⟩, fun _ => Or.inl rfl⟩

theorem b5_avoids_odd_cycle_xyx_nonvacuous :
    ∃ (V : Type) (G : LooplessDigraph V) (_ : HasOddCycle G), True :=
  ⟨Fin 3, C3, hasOddCycle_C3, trivial⟩

/-! ## `φ` -/

theorem sanity_φ_pos : φ = (1 + Real.sqrt 5) / 2 := rfl

theorem one_lt_φ : 1 < φ := by
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold φ
  linarith

theorem sanity_φ_neg : φ ≠ 1 := ne_of_gt one_lt_φ

/-! ## `prefixOf`, `fB5`, `applyMorph`, `iterMorph`, `b5` -/

theorem sanity_prefixOf_b5_pos : prefixOf b5 12 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0] := by
  decide
theorem sanity_prefixOf_neg : prefixOf b5 2 ≠ [1, 0] := by decide
theorem sanity_fB5_pos : fB5 3 = [2, 1] := rfl
theorem sanity_applyMorph_pos : applyMorph fB5 [0, 1] = [0, 1, 2, 3] := by decide
theorem sanity_applyMorph_neg : applyMorph fB5 [4] ≠ [4] := by decide
theorem sanity_iterMorph_pos : iterMorph fB5 3 [0] = [0, 1, 2, 3, 4, 2, 1] := by decide
theorem sanity_iterMorph_neg : iterMorph fB5 1 [0] ≠ [0] := by decide
theorem sanity_b5_pos : b5 4 = 4 := by decide
theorem sanity_b5_neg : b5 4 ≠ 0 := by decide

/-! ## `IsFactorInf`, `FactorsOfLen`, `factorComplexity` -/

theorem sanity_IsFactorInf_pos : IsFactorInf [4, 2, 1] b5 := ⟨4, by decide⟩

theorem sanity_IsFactorInf_neg : ¬ IsFactorInf [true] (fun _ : ℕ => false) := by
  rintro ⟨i, h⟩
  exact absurd (h 0 (by simp)) (by simp)

theorem sanity_FactorsOfLen_pos : [false] ∈ FactorsOfLen (fun _ : ℕ => false) 1 :=
  ⟨rfl, 0, fun j hj => by
    have : j = 0 := by simpa using hj
    subst this
    rfl⟩

theorem sanity_FactorsOfLen_neg : [false, false] ∉ FactorsOfLen (fun _ : ℕ => false) 1 := by
  rintro ⟨h, -⟩
  simp at h

theorem factorsOfLen_zero {α : Type*} (W : ℕ → α) : FactorsOfLen W 0 = {[]} := by
  ext w
  simp only [FactorsOfLen, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro rfl
    exact ⟨rfl, 0, fun j hj => absurd hj (by simp)⟩

theorem sanity_factorComplexity_pos : factorComplexity b5 0 = 1 := by
  unfold factorComplexity
  rw [factorsOfLen_zero, Set.ncard_singleton]

theorem sanity_factorComplexity_neg : factorComplexity b5 0 ≠ 0 := by
  rw [sanity_factorComplexity_pos]
  decide

/-! ## `l'`, `lambda'` -/

theorem sanity_l'_pos : l' 2 = 1 + φ := rfl
theorem sanity_l'_neg : l' 0 ≠ 0 := by
  rw [show l' 0 = 1 from rfl]
  norm_num
theorem sanity_lambda'_pos : lambda' [0, 1] = 1 - φ := by
  simp [lambda', show l' 0 = 1 from rfl, show l' 1 = -φ from rfl]
  ring
theorem sanity_lambda'_neg : lambda' [] ≠ 1 := by
  simp [lambda']

/-! ## Fibonacci and the projections `g_fib`, `g_rf`, `σ₀₁ ∘ π₃` -/

theorem sanity_fibMorph_pos : applyMorph fibMorph [false, true] = [false, true, false] := by
  decide
theorem sanity_fibMorph_neg : applyMorph fibMorph [true] ≠ [true] := by decide
theorem sanity_fibWord_pos :
    prefixOf fibWord 8 = [false, true, false, false, true, false, true, false] := by decide
theorem sanity_fibWord_neg : fibWord 1 ≠ false := by decide
theorem sanity_gFib_pos : applyMorph gFib [0, 1, 2] = [false, true, false, true] := by decide
theorem sanity_gFib_neg : gFib 3 ≠ [true] := by decide
theorem sanity_gFibB5_pos :
    prefixOf gFibB5 6 = [false, true, false, true, false, false] := by decide
theorem sanity_gFibB5_neg : gFibB5 1 ≠ false := by decide
theorem sanity_gRf_pos : applyMorph gRf [2, 3] = [true, true] := by decide
theorem sanity_gRf_neg : gRf 2 ≠ [false] := by decide
theorem sanity_gRfB5_pos :
    prefixOf gRfB5 6 = [false, true, true, false, true, true] := by decide
theorem sanity_gRfB5_neg : gRfB5 0 ≠ true := by decide
theorem sanity_roteFib_pos :
    prefixOf roteFib 6 = [false, false, true, false, false, true] := by decide
theorem sanity_roteFib_neg : roteFib 2 ≠ false := by decide
theorem sanity_pi3_pos : pi3 2 = 2 := by decide
theorem sanity_pi3_neg : pi3 0 ≠ 0 := by decide
theorem sanity_pi3B5_pos : prefixOf pi3B5 6 = [1, 0, 2, 0, 0, 2] := by decide
theorem sanity_pi3B5_neg : pi3B5 0 ≠ 0 := by decide
theorem sanity_sigma01_pos : applyMorph sigma01 [1, 0, 2] = [false, true, false, true] := by
  decide
theorem sanity_sigma01_neg : sigma01 1 ≠ [true, false] := by decide
theorem sanity_sigma01Pi3B5_pos :
    prefixOf sigma01Pi3B5 6 = [false, true, false, true, false, false] := by decide
theorem sanity_sigma01Pi3B5_neg : sigma01Pi3B5 1 ≠ false := by decide

/-! ## Rote–Fibonacci transducer -/

theorem sanity_roteTransStep_pos : roteTransStep true false = ([true, true], false) := rfl
theorem sanity_roteTransStep_neg : roteTransStep false true ≠ ([false], false) := by decide
theorem sanity_roteTransAux_pos : roteTransAux false [false, true] = [false, false, true] := by
  decide
theorem sanity_roteTransAux_neg : roteTransAux true [false] ≠ [false, false] := by decide
theorem sanity_roteFibTransducer_pos :
    prefixOf roteFibTransducer 6 = [false, false, true, false, false, true] := by decide
theorem sanity_roteFibTransducer_neg : roteFibTransducer 2 ≠ false := by decide

/-! ## `fibNat`, `a005252`, `badkobehOchemF5` -/

theorem sanity_fibNat_pos : fibNat 10 = 55 := by decide
theorem sanity_fibNat_neg : fibNat 2 ≠ 2 := by decide
theorem sanity_a005252_pos : a005252 10 = 44 := by decide
theorem sanity_a005252_neg : a005252 4 ≠ 1 := by decide
theorem sanity_badkobehOchemF5_pos : [3, 4, 2, 3] ∈ badkobehOchemF5 := by decide
theorem sanity_badkobehOchemF5_neg : [0, 1] ∉ badkobehOchemF5 := by decide

/-! ## `swap34`, `revSwap34` -/

theorem sanity_swap34_pos : swap34 3 = 4 := by decide
theorem sanity_swap34_neg : swap34 3 ≠ 3 := by decide
theorem sanity_revSwap34_pos : revSwap34 [0, 3, 4] = [3, 4, 0] := by decide
theorem sanity_revSwap34_neg : revSwap34 [0, 1] ≠ [0, 1] := by decide

/-! ## `IsPeriod` and the repetition sets -/

theorem sanity_IsPeriod_pos : IsPeriod [0, 1, 0] 2 := by
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst this
  rfl

theorem sanity_IsPeriod_neg : ¬ IsPeriod [0, 1, 0] 1 := by
  intro h
  have := h 0 (by simp)
  simp at this

/-- The constant word `0` over `Fin 5`. -/
def zeroWord : ℕ → Fin 5 := fun _ => 0

theorem isFactorInf_replicate_zeroWord (n : ℕ) : IsFactorInf (List.replicate n 0) zeroWord :=
  ⟨0, fun j hj => by simp [zeroWord]⟩

theorem isPeriod_replicate_zeroWord (n p : ℕ) : IsPeriod (List.replicate n (0 : Fin 5)) p :=
  fun i hi => by simp

theorem sanity_ExponentSet_pos : (2 : ℝ) ∈ ExponentSet zeroWord :=
  ⟨List.replicate 2 0, 1, isFactorInf_replicate_zeroWord 2, le_rfl,
    isPeriod_replicate_zeroWord 2 1, by norm_num⟩

theorem sanity_ExponentSet_neg : (-1 : ℝ) ∉ ExponentSet zeroWord := by
  rintro ⟨w, p, -, -, -, h⟩
  have : (0 : ℝ) ≤ (w.length : ℝ) / (p : ℝ) := by positivity
  linarith

theorem sanity_AsympExponentSet_pos : (2 : ℝ) ∈ AsympExponentSet zeroWord 1 :=
  ⟨List.replicate 2 0, 1, isFactorInf_replicate_zeroWord 2, le_rfl, le_rfl,
    isPeriod_replicate_zeroWord 2 1, by norm_num⟩

theorem sanity_AsympExponentSet_neg : (-1 : ℝ) ∉ AsympExponentSet zeroWord 1 := by
  rintro ⟨w, p, -, -, -, -, h⟩
  have : (0 : ℝ) ≤ (w.length : ℝ) / (p : ℝ) := by positivity
  linarith

theorem sanity_AsympExponentLenSet_pos : (2 : ℝ) ∈ AsympExponentLenSet zeroWord 2 :=
  ⟨List.replicate 2 0, 1, isFactorInf_replicate_zeroWord 2, by simp, le_rfl,
    isPeriod_replicate_zeroWord 2 1, by norm_num⟩

theorem sanity_AsympExponentLenSet_neg : (-1 : ℝ) ∉ AsympExponentLenSet zeroWord 2 := by
  rintro ⟨w, p, -, -, -, -, h⟩
  have : (0 : ℝ) ≤ (w.length : ℝ) / (p : ℝ) := by positivity
  linarith

theorem exponentSet_zeroWord_not_bddAbove : ¬ BddAbove (ExponentSet zeroWord) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : (n : ℝ) ∈ ExponentSet zeroWord :=
    ⟨List.replicate n 0, 1, isFactorInf_replicate_zeroWord n, le_rfl,
      isPeriod_replicate_zeroWord n 1, by simp⟩
  linarith [hM hmem]

theorem sanity_critExp_pos : critExp zeroWord = 0 :=
  Real.sSup_of_not_bddAbove exponentSet_zeroWord_not_bddAbove

theorem sanity_critExp_neg : critExp zeroWord ≠ 1 := by
  rw [sanity_critExp_pos]
  norm_num

theorem sanity_DeficitSet_pos : φ - 2 ∈ DeficitSet zeroWord :=
  ⟨List.replicate 2 0, 1, isFactorInf_replicate_zeroWord 2, le_rfl,
    isPeriod_replicate_zeroWord 2 1, by norm_num⟩

/-- `0` is not a repetition deficit of the constant word: `φ p = 2 (|w| - p)` would make
`√5` rational. -/
theorem sanity_DeficitSet_neg : (0 : ℝ) ∉ DeficitSet zeroWord := by
  rintro ⟨w, p, -, hp, -, h⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : Real.sqrt 5 = ((4 * (w.length : ℤ) - 5 * (p : ℤ) : ℤ) : ℝ) / ((p : ℤ) : ℝ) := by
    unfold φ at h
    push_cast
    field_simp
    linarith
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using Nat.prime_five.irrational_sqrt
  exact hirr ⟨((4 * (w.length : ℤ) - 5 * (p : ℤ) : ℤ) : ℚ) / ((p : ℤ) : ℚ), by
    rw [hs]
    push_cast
    ring⟩

/-! ## The interval exchange `T`, the letter intervals and `S` -/

theorem sanity_ietT_pos : ietT (-1) = -1 + φ ^ 2 := by
  unfold ietT
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num))]

theorem sanity_ietT_neg : ietT 0 ≠ 0 := by
  have h1 := one_lt_φ
  unfold ietT
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
    ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]
  norm_num

theorem sanity_intervalLo_pos : intervalLo 0 = -1 / 2 := rfl
theorem sanity_intervalLo_neg : intervalLo 0 ≠ 0 := by
  rw [sanity_intervalLo_pos]
  norm_num
theorem sanity_intervalHi_pos : intervalHi 2 = -1 / 2 := rfl
theorem sanity_intervalHi_neg : intervalHi 2 ≠ 0 := by
  rw [sanity_intervalHi_pos]
  norm_num

theorem sanity_InLetterInterval_pos : InLetterInterval 0 0 := by
  have h1 := one_lt_φ
  refine ⟨?_, ?_⟩
  · rw [sanity_intervalLo_pos]
    norm_num
  · show (0 : ℝ) < (φ - 1) / 2
    linarith

theorem sanity_InLetterInterval_neg : ¬ InLetterInterval 2 0 := by
  rintro ⟨-, h⟩
  rw [sanity_intervalHi_pos] at h
  norm_num at h

theorem sanity_invS_pos : invS 0 = φ / 2 := by simp [invS]
theorem sanity_invS_neg : invS (φ / 2) ≠ 1 := by simp [invS]

/-! ## Digraphs and XYX formulas -/

theorem sanity_C3_pos : C3.adj 0 1 := rfl
theorem sanity_C3_neg : ¬ C3.adj 1 0 := by
  show ¬ ((1 : Fin 3).val + 1) % 3 = (0 : Fin 3).val
  decide
theorem sanity_TT_pos : (TT 3).adj 0 1 := by
  show (0 : Fin 3).val < (1 : Fin 3).val
  decide
theorem sanity_TT_neg : ¬ (TT 3).adj 1 0 := by
  show ¬ (1 : Fin 3).val < (0 : Fin 3).val
  decide
theorem sanity_Kn_pos : (Kn 3).adj 0 1 := by
  show (0 : Fin 3) ≠ 1
  decide
theorem sanity_Kn_neg : ¬ (Kn 3).adj 1 1 := fun h => h rfl

theorem sanity_LooplessDigraph_pos : (⟨fun i j => i < j, fun v => lt_irrefl v⟩ :
    LooplessDigraph ℕ).adj 0 1 := Nat.zero_lt_one
theorem sanity_LooplessDigraph_neg : ¬ (⟨fun i j => i < j, fun v => lt_irrefl v⟩ :
    LooplessDigraph ℕ).adj 1 1 := lt_irrefl 1

theorem sanity_UndirAdj_pos : UndirAdj (TT 3) 1 0 := Or.inr sanity_TT_pos
theorem sanity_UndirAdj_neg : ¬ UndirAdj (TT 3) 1 1 := by
  rintro (h | h) <;> exact (TT 3).loopless 1 h

theorem sanity_HasOddCycle_pos : HasOddCycle C3 := hasOddCycle_C3

theorem sanity_HasOddCycle_neg : ¬ HasOddCycle (TT 1) := by
  rintro ⟨k, cyc, h⟩
  rcases h 0 with h0 | h0 <;>
  · have := h0
    change (_ : Fin 1).val < (_ : Fin 1).val at this
    omega

theorem sanity_OccursDigraphInf_pos : OccursDigraphInf (TT 2) zeroWord :=
  ⟨fun _ => [0], fun _ => List.cons_ne_nil _ _,
    fun _ _ _ => isFactorInf_replicate_zeroWord 3⟩

theorem sanity_OccursDigraphInf_neg : ¬ OccursDigraphInf (TT 2) (fun i : ℕ => i) := by
  rintro ⟨h, hne, hocc⟩
  obtain ⟨i, hi⟩ := hocc 0 1 (show (0 : Fin 2).val < (1 : Fin 2).val by decide)
  have hpos : 0 < (h 0).length := List.length_pos_iff.mpr (hne 0)
  have e0 := hi 0 (by simp; omega)
  have e1 := hi ((h 0).length + (h 1).length) (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hpos] at e0
  rw [List.getElem_append_right (by simp)] at e1
  simp only [List.length_append, Nat.sub_self] at e1
  have e := e0.trans e1.symm
  dsimp only at e
  omega

theorem sanity_AvoidsDigraphInf_pos : AvoidsDigraphInf (TT 2) (fun i : ℕ => i) :=
  sanity_OccursDigraphInf_neg

theorem sanity_AvoidsDigraphInf_neg : ¬ AvoidsDigraphInf (TT 2) zeroWord :=
  fun h => h sanity_OccursDigraphInf_pos

theorem sanity_RelB5_pos : RelB5 [2] [3, 4] :=
  ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, Or.inl ⟨2, by decide⟩⟩

theorem sanity_RelB5_neg : ¬ RelB5 [] [0] := fun h => h.1 rfl

end BadkobehOchemB5Challenge
