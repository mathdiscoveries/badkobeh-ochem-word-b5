/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import BadkobehOchemB5

/-!
# Palomar Solution: Badkobeh–Ochem's 5-Letter Word `b₅`

Discharges every theorem in `Challenge.lean` (`BadkobehOchemB5Challenge`)
unconditionally from `BadkobehOchemB5`, with zero `sorry`, zero `native_decide`,
and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace BadkobehOchemB5Challenge

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

def prefixOf {α : Type*} (W : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => W i.val

def IsFactorInf {α : Type*} (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

def fB5 : Fin 5 → List (Fin 5)
  | 0 => [0, 1]
  | 1 => [2, 3]
  | 2 => [4]
  | 3 => [2, 1]
  | 4 => [0]

def b5 (i : ℕ) : Fin 5 :=
  (iterMorph fB5 i [0]).getD i 0

noncomputable def l' : Fin 5 → ℝ
  | 0 => 1
  | 1 => -φ
  | 2 => 1 + φ
  | 3 => -φ
  | 4 => -φ

noncomputable def lambda' (w : List (Fin 5)) : ℝ :=
  (w.map l').sum

def FactorsOfLen {α : Type*} (W : ℕ → α) (n : ℕ) : Set (List α) :=
  { w : List α | w.length = n ∧ IsFactorInf w W }

noncomputable def factorComplexity {α : Type*} (W : ℕ → α) (n : ℕ) : ℕ :=
  (FactorsOfLen W n).ncard

def fibMorph : Bool → List Bool
  | false => [false, true]
  | true => [false]

def fibWord (i : ℕ) : Bool :=
  (iterMorph fibMorph i [false]).getD i false

def gFib : Fin 5 → List Bool
  | 0 => [false, true]
  | 1 => [false]
  | 2 => [true]
  | 3 => [false]
  | 4 => [false]

def gFibB5 (i : ℕ) : Bool :=
  (applyMorph gFib (prefixOf b5 (i + 1))).getD i false

def gRf : Fin 5 → List Bool
  | ⟨0, _⟩ => [false, true]
  | ⟨1, _⟩ => [true, false]
  | ⟨2, _⟩ => []
  | ⟨3, _⟩ => [true, true]
  | ⟨4, _⟩ => [false, false]

def gRfB5 (k : ℕ) : Bool :=
  (applyMorph gRf (prefixOf b5 (2 * (k + 1)))).getD k false

def roteFib : ℕ → Bool
  | 0 => false
  | k + 1 => xor (roteFib k) (!(fibWord (k + 1)))

def IsPeriod {α : Type*} (w : List α) (p : ℕ) : Prop :=
  ∀ i : ℕ, ∀ hi : i + p < w.length, w[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi) = w[i + p]'hi

def ExponentSet {α : Type*} (W : ℕ → α) : Set ℝ :=
  { e : ℝ | ∃ w p, IsFactorInf w W ∧ 1 ≤ p ∧ IsPeriod w p ∧ e = (w.length : ℝ) / (p : ℝ) }

noncomputable def critExp {α : Type*} (W : ℕ → α) : ℝ :=
  sSup (ExponentSet W)

def DeficitSet (W : ℕ → Fin 5) : Set ℝ :=
  { d : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ 1 ≤ p ∧ IsPeriod w p ∧
      d = φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) }

def AsympExponentSet (W : ℕ → Fin 5) (L : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ L ≤ p ∧ 1 ≤ p ∧ IsPeriod w p ∧ r = (w.length : ℝ) / (p : ℝ) }

def swap34 : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3

def revSwap34 (w : List (Fin 5)) : List (Fin 5) :=
  w.reverse.map swap34

def pi3 : Fin 5 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

def pi3B5 (p : ℕ) : Fin 3 :=
  pi3 (b5 p)

noncomputable def ietT (x : ℝ) : ℝ :=
  @ite ℝ (x < -1 / 2) (Classical.propDecidable _) (x + φ ^ 2)
    (@ite ℝ (x < (φ - 1) / 2) (Classical.propDecidable _) (x + 1) (x - φ))

noncomputable def intervalLo : Fin 5 → ℝ
  | 0 => -1 / 2
  | 1 => φ / 2
  | 2 => -φ ^ 2 / 2
  | 3 => φ
  | 4 => (φ - 1) / 2

noncomputable def intervalHi : Fin 5 → ℝ
  | 0 => (φ - 1) / 2
  | 1 => φ
  | 2 => -1 / 2
  | 3 => φ ^ 3 / 2
  | 4 => φ / 2

def InLetterInterval (a : Fin 5) (x : ℝ) : Prop :=
  intervalLo a < x ∧ x < intervalHi a

noncomputable def invS (x : ℝ) : ℝ :=
  φ / 2 - x

structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

def UndirAdj {V : Type*} (G : LooplessDigraph V) (u v : V) : Prop :=
  G.adj u v ∨ G.adj v u

def HasOddCycle {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ k : ℕ, ∃ cyc : Fin (2 * k + 1) → V,
    ∀ i : Fin (2 * k + 1),
      UndirAdj G (cyc i) (cyc ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos (2 * k))⟩)

def RelB5 (u v : List (Fin 5)) : Prop :=
  u ≠ [] ∧ v ≠ [] ∧ (IsFactorInf (u ++ v ++ u) b5 ∨ IsFactorInf (v ++ u ++ v) b5)

def C3 : LooplessDigraph (Fin 3) where
  adj i j := (i.val + 1) % 3 = j.val
  loopless v :=
    match v.val, v.isLt with
    | 0, _ => fun h => Nat.noConfusion h
    | 1, _ => fun h => Nat.noConfusion (Nat.succ.inj h)
    | 2, _ => fun h => Nat.noConfusion h
    | _ + 3, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))

def TT (k : ℕ) : LooplessDigraph (Fin k) where
  adj i j := i.val < j.val
  loopless v := Nat.lt_irrefl v.val

def Kn (n : ℕ) : LooplessDigraph (Fin n) where
  adj i j := i ≠ j
  loopless _ h := h rfl

def sigma01 : Fin 3 → List Bool
  | ⟨0, _⟩ => [false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true]

def sigma01Pi3B5 (k : ℕ) : Bool :=
  (applyMorph sigma01 (prefixOf pi3B5 (k + 1))).getD k false

def roteTransStep (st : Bool) (c : Bool) : List Bool × Bool :=
  match st, c with
  | false, false => ([false, false], true)
  | false, true  => ([false], true)
  | true,  false => ([true, true], false)
  | true,  true  => ([true], false)

def roteTransAux : Bool → List Bool → List Bool
  | _, [] => []
  | st, c :: rest =>
    let p := roteTransStep st c
    p.1 ++ roteTransAux p.2 rest

def roteFibTransducer (k : ℕ) : Bool :=
  (roteTransAux false (prefixOf fibWord (k + 1))).getD k false

def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

def AsympExponentLenSet (W : ℕ → Fin 5) (L : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ L ≤ w.length ∧ 1 ≤ p ∧ IsPeriod w p ∧ r = (w.length : ℝ) / (p : ℝ) }

def badkobehOchemF5 : List (List (Fin 5)) :=
  [[0, 2], [0, 3], [1, 3], [1, 4], [2, 0], [2, 4], [3, 1], [3, 2],
   [4, 0], [4, 1], [4, 3], [1, 2, 1], [2, 1, 2], [3, 0, 4],
   [3, 4, 2, 3], [4, 2, 3, 4]]

def a005252 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 => 2 * a005252 (n + 3) + a005252 n - a005252 (n + 2)

/-! ### Definitional bridges to `BadkobehOchemB5` -/

private lemma iterMorph_eq {α : Type*} (f : α → List α) (n : ℕ) (w : List α) :
    iterMorph f n w = BadkobehOchemB5.iterMorph f n w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterMorph, BadkobehOchemB5.iterMorph, applyMorph, BadkobehOchemB5.applyMorph, ih]

private lemma fB5_eq : fB5 = BadkobehOchemB5.fB5 := by
  funext a; fin_cases a <;> rfl

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma b5_eq : b5 = BadkobehOchemB5.b5 := by
  funext i
  unfold b5 BadkobehOchemB5.b5 BadkobehOchemB5.fixedPoint
  rw [fB5_eq, iterMorph_eq]
  exact getD_eq_getElem_of_lt _ _ _
    (BadkobehOchemB5.lt_iterMorph_length _ _ BadkobehOchemB5.fB5_nonempty BadkobehOchemB5.fB5_prolongable i)

private lemma fibMorph_eq : fibMorph = BadkobehOchemB5.fibMorph := by
  funext b; cases b <;> rfl

private lemma fibWord_eq : fibWord = BadkobehOchemB5.fibWord := by
  funext i
  unfold fibWord BadkobehOchemB5.fibWord BadkobehOchemB5.fixedPoint
  rw [fibMorph_eq, iterMorph_eq]
  exact getD_eq_getElem_of_lt _ _ _
    (BadkobehOchemB5.lt_iterMorph_length _ _ BadkobehOchemB5.fibMorph_nonempty BadkobehOchemB5.fibMorph_prolongable i)

private lemma gFib_eq : gFib = BadkobehOchemB5.gFib := by
  funext a; fin_cases a <;> rfl

private lemma gFibB5_eq : gFibB5 = BadkobehOchemB5.gFibB5 := by
  funext i
  unfold gFibB5 BadkobehOchemB5.gFibB5 BadkobehOchemB5.applyMorphInf
  change (BadkobehOchemB5.applyMorph gFib (BadkobehOchemB5.prefixOf b5 (i + 1))).getD i false = _
  rw [gFib_eq, b5_eq]
  exact getD_eq_getElem_of_lt _ _ _
    (BadkobehOchemB5.lt_applyMorph_prefix_length _ BadkobehOchemB5.gFib_nonempty _ i)

private lemma gRf_eq : gRf = BadkobehOchemB5.gRf := by
  funext a; fin_cases a <;> rfl

private lemma gRfB5_eq : gRfB5 = BadkobehOchemB5.gRfB5 := by
  funext k
  unfold gRfB5 BadkobehOchemB5.gRfB5
  change (BadkobehOchemB5.applyMorph gRf (BadkobehOchemB5.prefixOf b5 (2 * (k + 1)))).getD k false = _
  rw [gRf_eq, b5_eq]
  have h := BadkobehOchemB5.gRfStart_two_mul_ge (k + 1)
  unfold BadkobehOchemB5.gRfStart at h
  exact getD_eq_getElem_of_lt _ _ _ (by omega)

private lemma roteFib_eq : roteFib = BadkobehOchemB5.roteFib := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [roteFib, BadkobehOchemB5.roteFib, ih, fibWord_eq]

private lemma l'_eq : l' = BadkobehOchemB5.l' := by
  funext a; fin_cases a <;> rfl

private lemma lambda'_eq (w : List (Fin 5)) : lambda' w = BadkobehOchemB5.lambda' w := by
  simp only [lambda', BadkobehOchemB5.lambda', l'_eq]

private lemma swap34_eq : swap34 = BadkobehOchemB5.swap34 := by
  funext a; fin_cases a <;> rfl

private lemma revSwap34_eq (w : List (Fin 5)) : revSwap34 w = BadkobehOchemB5.revSwap34 w := by
  simp only [revSwap34, BadkobehOchemB5.revSwap34, swap34_eq]

private lemma pi3_eq : pi3 = BadkobehOchemB5.pi3 := by
  funext a; fin_cases a <;> rfl

private lemma pi3B5_eq : pi3B5 = BadkobehOchemB5.pi3B5 := by
  funext p
  simp only [pi3B5, BadkobehOchemB5.pi3B5, pi3_eq, b5_eq]

private lemma phi_eq : φ = BadkobehOchemB5.φ := rfl

private lemma ietT_eq (x : ℝ) : ietT x = BadkobehOchemB5.ietT x := by
  unfold ietT BadkobehOchemB5.ietT
  rw [phi_eq]
  have hsq : BadkobehOchemB5.φ ^ 2 = 1 + BadkobehOchemB5.φ := by
    linarith [BadkobehOchemB5.phi_sq]
  split_ifs <;> linarith

private lemma intervalLo_eq : intervalLo = BadkobehOchemB5.intervalLo := by
  funext a; fin_cases a <;> rfl

private lemma intervalHi_eq : intervalHi = BadkobehOchemB5.intervalHi := by
  funext a; fin_cases a <;> rfl

private lemma inLetterInterval_iff (a : Fin 5) (x : ℝ) :
    InLetterInterval a x ↔ BadkobehOchemB5.InLetterInterval a x := by
  simp only [InLetterInterval, BadkobehOchemB5.InLetterInterval, intervalLo_eq, intervalHi_eq]

private lemma invS_eq (x : ℝ) : invS x = BadkobehOchemB5.invS x := rfl

private lemma relB5_iff (u v : List (Fin 5)) : RelB5 u v ↔ BadkobehOchemB5.RelB5 u v := by
  simp only [RelB5, BadkobehOchemB5.RelB5, b5_eq]; rfl

private def toLibDigraph {V : Type*} (G : LooplessDigraph V) : BadkobehOchemB5.LooplessDigraph V where
  adj := G.adj
  loopless := G.loopless

private lemma hasOddCycle_toLib {V : Type*} (G : LooplessDigraph V) (h : HasOddCycle G) :
    BadkobehOchemB5.HasOddCycle (toLibDigraph G) := by
  rcases h with ⟨k, cyc, hcyc⟩
  exact ⟨k, cyc, fun i => hcyc i⟩

private lemma avoidsDigraphInf_of_lib {V : Type*} (G : LooplessDigraph V)
    (h : BadkobehOchemB5.AvoidsDigraphInf (toLibDigraph G) BadkobehOchemB5.b5) :
    AvoidsDigraphInf G b5 := by
  rintro ⟨f, hne, hocc⟩
  apply h
  refine ⟨f, hne, fun u v huv => ?_⟩
  have := hocc u v huv
  rwa [b5_eq] at this

private lemma sigma01_eq : sigma01 = BadkobehOchemB5.sigma01 := by
  funext a; fin_cases a <;> rfl

private lemma sigma01Pi3B5_eq (k : ℕ) :
    sigma01Pi3B5 k = BadkobehOchemB5.applyMorphInf BadkobehOchemB5.sigma01 BadkobehOchemB5.sigma01_nonempty BadkobehOchemB5.pi3B5 k := by
  unfold sigma01Pi3B5 BadkobehOchemB5.applyMorphInf
  change (BadkobehOchemB5.applyMorph sigma01 (BadkobehOchemB5.prefixOf pi3B5 (k + 1))).getD k false = _
  rw [sigma01_eq, pi3B5_eq]
  exact getD_eq_getElem_of_lt _ _ _
    (BadkobehOchemB5.lt_applyMorph_prefix_length _ BadkobehOchemB5.sigma01_nonempty _ k)

private lemma roteTransStep_eq (st c : Bool) :
    roteTransStep st c = BadkobehOchemB5.roteTransStep st c := by
  cases st <;> cases c <;> rfl

private lemma roteTransAux_eq (st : Bool) (w : List Bool) :
    roteTransAux st w = BadkobehOchemB5.roteTransAux st w := by
  induction w generalizing st with
  | nil => rfl
  | cons c rest ih =>
    simp only [roteTransAux, BadkobehOchemB5.roteTransAux, roteTransStep_eq, ih]

private lemma roteFibTransducer_eq (k : ℕ) :
    roteFibTransducer k = BadkobehOchemB5.roteFibTransducer k := by
  unfold roteFibTransducer BadkobehOchemB5.roteFibTransducer
  rw [roteTransAux_eq]
  change (BadkobehOchemB5.roteTransAux false (BadkobehOchemB5.prefixOf fibWord (k + 1))).getD k false = _
  rw [fibWord_eq]
  have h := BadkobehOchemB5.roteTransAux_length_ge false (BadkobehOchemB5.prefixOf BadkobehOchemB5.fibWord (k + 1))
  rw [BadkobehOchemB5.prefixOf_length] at h
  exact getD_eq_getElem_of_lt _ _ _ (by omega)

private lemma fibNat_eq (n : ℕ) : fibNat n = BadkobehOchemB5.fibNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [fibNat, BadkobehOchemB5.fibNat, ih (m + 1) (by omega), ih m (by omega)]

private lemma badkobehOchemF5_eq : badkobehOchemF5 = BadkobehOchemB5.badkobehOchemF5 := rfl

private lemma a005252_eq (n : ℕ) : a005252 n = BadkobehOchemB5.a005252 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | m + 4 =>
      simp only [a005252, BadkobehOchemB5.a005252,
        ih (m + 3) (by omega), ih (m + 2) (by omega), ih m (by omega)]

/-! ### Principal theorems matching `Challenge.lean` -/

theorem b5_codes_interval_translation (p : ℕ) :
    let x_p := lambda' (prefixOf b5 p)
    (-φ ^ 2 / 2 < x_p ∧ x_p < φ ^ 3 / 2) ∧
    (b5 p = 2 ↔ -φ ^ 2 / 2 < x_p ∧ x_p < -1 / 2) ∧
    (b5 p = 0 ↔ -1 / 2 < x_p ∧ x_p < (φ - 1) / 2) ∧
    (b5 p = 4 ↔ (φ - 1) / 2 < x_p ∧ x_p < φ / 2) ∧
    (b5 p = 1 ↔ φ / 2 < x_p ∧ x_p < φ) ∧
    (b5 p = 3 ↔ φ < x_p ∧ x_p < φ ^ 3 / 2) := by
  dsimp only
  rw [lambda'_eq, b5_eq]
  exact BadkobehOchemB5.b5_codes_interval_translation p

theorem b5_factor_complexity (n : ℕ) :
    factorComplexity b5 n = 4 * n + 1 := by
  rw [b5_eq]
  exact BadkobehOchemB5.b5_factor_complexity n

theorem b5_sturmian_projection (n : ℕ) :
    FactorsOfLen gFibB5 n = FactorsOfLen fibWord n ∧
    factorComplexity gFibB5 n = n + 1 := by
  rw [gFibB5_eq, fibWord_eq]
  have h := BadkobehOchemB5.b5_sturmian_projection n
  exact ⟨h.1, h.2.2⟩

theorem b5_rote_fibonacci_projection (n : ℕ) :
    FactorsOfLen gRfB5 n = FactorsOfLen roteFib n ∧
    (1 ≤ n → factorComplexity gRfB5 n = 2 * n) := by
  rw [gRfB5_eq, roteFib_eq]
  exact ⟨BadkobehOchemB5.b5_rote_fibonacci_projection n,
         fun hn => BadkobehOchemB5.gRfB5_factor_complexity n hn⟩

theorem b5_critical_exponent :
    critExp b5 = (5 + Real.sqrt 5) / 4 ∧
    ¬ ∃ w p, IsFactorInf w b5 ∧ 1 ≤ p ∧ IsPeriod w p ∧
      (w.length : ℝ) / (p : ℝ) = (5 + Real.sqrt 5) / 4 := by
  rw [b5_eq]
  exact ⟨BadkobehOchemB5.b5_critical_exponent_eq,
         BadkobehOchemB5.b5_critical_exponent_not_attained⟩

theorem b5_sharp_second_order_and_deficit :
    sInf (DeficitSet b5) = (7 - Real.sqrt 5) / 4 ∧
    (∀ w p, IsFactorInf w b5 → 1 ≤ p → IsPeriod w p →
      (w.length : ℝ) / (p : ℝ) < (5 + Real.sqrt 5) / 4 - (7 - Real.sqrt 5) / (8 * (p : ℝ))) ∧
    ¬ ∃ w p, IsFactorInf w b5 ∧ 1 ≤ p ∧ IsPeriod w p ∧
      φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) = (7 - Real.sqrt 5) / 4 := by
  rw [b5_eq]
  exact ⟨BadkobehOchemB5.b5_sharp_deficit_inf_eq,
         BadkobehOchemB5.b5_exponent_lt_sharp_second_order,
         BadkobehOchemB5.b5_sharp_deficit_not_attained⟩

theorem b5_asymp_critExp_and_irrational :
    (∀ L : ℕ, sSup (AsympExponentSet b5 L) = (5 + Real.sqrt 5) / 4) ∧
    Irrational (critExp b5) := by
  rw [b5_eq]
  exact ⟨BadkobehOchemB5.b5_asymp_critExp_eq,
         BadkobehOchemB5.b5_critExp_irrational⟩

theorem b5_language_rev_swap34_invariant (w : List (Fin 5)) :
    IsFactorInf w b5 ↔ IsFactorInf (revSwap34 w) b5 := by
  rw [b5_eq, revSwap34_eq]
  exact BadkobehOchemB5.b5_language_rev_swap34_invariant w

theorem pi3B5_factor_complexity (n : ℕ) :
    factorComplexity pi3B5 n = 2 * n + 1 := by
  rw [pi3B5_eq]
  exact BadkobehOchemB5.pi3B5_factor_complexity n

theorem b5_not_C_balanced (C : ℕ) :
    ∃ n : ℕ, ∃ u v : List (Fin 5), ∃ a : Fin 5,
      u.length = n ∧ v.length = n ∧ IsFactorInf u b5 ∧ IsFactorInf v b5 ∧
      (C : ℤ) < |(u.count a : ℤ) - (v.count a : ℤ)| := by
  rw [b5_eq]
  exact BadkobehOchemB5.b5_not_C_balanced C

theorem fB5_iter_length_rec (w : List (Fin 5)) (k : ℕ) :
    (iterMorph fB5 (k + 5) w).length + (iterMorph fB5 (k + 2) w).length =
    (iterMorph fB5 (k + 4) w).length + (iterMorph fB5 (k + 3) w).length +
    (iterMorph fB5 (k + 1) w).length + (iterMorph fB5 k w).length := by
  simp only [fB5_eq, iterMorph_eq]
  exact BadkobehOchemB5.fB5_iter_length_rec w k

theorem b5_orbit_iet_eq :
    (∀ x : ℝ, -φ ^ 2 / 2 < x → x < φ ^ 3 / 2 → x ≠ -1 / 2 → x ≠ (φ - 1) / 2 →
      -φ ^ 2 / 2 < ietT x ∧ ietT x < φ ^ 3 / 2) ∧
    (∀ p : ℕ,
      let x_p := lambda' (prefixOf b5 p)
      x_p ≠ -1 / 2 ∧ x_p ≠ (φ - 1) / 2 ∧
      lambda' (prefixOf b5 (p + 1)) = ietT x_p) := by
  refine ⟨fun x hx1 hx2 hne1 hne2 => ?_, fun p => ?_⟩
  · rw [ietT_eq]
    have h := BadkobehOchemB5.ietTInv_ietT hx1 hx2 hne1 hne2
    exact ⟨h.1, h.2.1⟩
  · dsimp only
    rw [ietT_eq, lambda'_eq, lambda'_eq, b5_eq]
    have h := BadkobehOchemB5.b5_orbit_iet_props p
    refine ⟨?_, ?_, h.2.2.1.symm⟩
    · intro heq
      exact h.2.1 ((BadkobehOchemB5.mem_b5BaseCuts_iff _).mpr ⟨0, heq.symm⟩)
    · intro heq
      exact h.2.1 ((BadkobehOchemB5.mem_b5BaseCuts_iff _).mpr ⟨1, heq.symm⟩)

theorem b5_uvu_opposite_signs_and_bipartite :
    (∀ u v : List (Fin 5), u ≠ [] → v ≠ [] → IsFactorInf (u ++ v ++ u) b5 →
      lambda' u ≠ 0 ∧ lambda' v ≠ 0 ∧
      lambda' u * lambda' v < 0 ∧
      |lambda' (u ++ v)| < |lambda' u|) ∧
    (∃ col : List (Fin 5) → Bool,
      (∀ u : List (Fin 5), col u = true ↔ 0 < lambda' u) ∧
      (∀ u v : List (Fin 5), RelB5 u v → col u ≠ col v)) := by
  constructor
  · intro u v hu hv hfac
    rw [b5_eq] at hfac
    simp only [lambda'_eq]
    exact BadkobehOchemB5.b5_uvu_opposite_signs hu hv hfac
  · refine ⟨BadkobehOchemB5.b5SignCol, fun u => ?_, fun u v huv => ?_⟩
    · simp only [BadkobehOchemB5.b5SignCol, lambda'_eq, decide_eq_true_eq]
    · exact BadkobehOchemB5.b5SignCol_ne_of_rel ((relB5_iff u v).mp huv)

theorem b5_avoids_odd_cycle_xyx {V : Type*} (G : LooplessDigraph V)
    (hodd : HasOddCycle G) : AvoidsDigraphInf G b5 :=
  avoidsDigraphInf_of_lib G (BadkobehOchemB5.b5_avoids_odd_cycle_xyx (toLibDigraph G) (hasOddCycle_toLib G hodd))

theorem b5_avoids_C3_TT_Kn :
    AvoidsDigraphInf C3 b5 ∧
    (∀ n : ℕ, 3 ≤ n → AvoidsDigraphInf (TT n) b5) ∧
    (∀ n : ℕ, 3 ≤ n → AvoidsDigraphInf (Kn n) b5) := by
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact avoidsDigraphInf_of_lib C3 BadkobehOchemB5.b5_avoids_C3
  · exact avoidsDigraphInf_of_lib (TT n) (BadkobehOchemB5.b5_avoids_TT n hn)
  · exact avoidsDigraphInf_of_lib (Kn n) (BadkobehOchemB5.b5_avoids_Kn n hn)

theorem b5_gFib_factorization_and_fib_complexity :
    (∀ w : List (Fin 5), applyMorph gFib w = applyMorph sigma01 (w.map pi3)) ∧
    (∀ k : ℕ, gFibB5 k = sigma01Pi3B5 k) ∧
    (∀ n : ℕ, factorComplexity fibWord n = n + 1) := by
  refine ⟨fun w => ?_, fun k => ?_, fun n => ?_⟩
  · change BadkobehOchemB5.applyMorph gFib w = BadkobehOchemB5.applyMorph sigma01 (w.map pi3)
    rw [gFib_eq, sigma01_eq, pi3_eq]
    exact BadkobehOchemB5.gFib_eq_sigma01_comp_pi3 w
  · rw [gFibB5_eq, sigma01Pi3B5_eq]
    exact BadkobehOchemB5.gFibB5_eq_sigma01_pi3B5 k
  · rw [fibWord_eq]
    exact BadkobehOchemB5.fibWord_factor_complexity n

theorem b5_rote_fibonacci_pointwise_and_transducer :
    (∀ k : ℕ, roteFibTransducer k = roteFib k) ∧
    gRfB5 0 = false ∧
    (∀ k : ℕ, gRfB5 (k + 1) = !(roteFib k)) ∧
    (∀ k : ℕ, (gRfB5 k == gRfB5 (k + 1)) = fibWord k) ∧
    (∀ k : ℕ, (roteFib k == roteFib (k + 1)) = fibWord (k + 1)) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [roteFibTransducer_eq, roteFib_eq]
    exact BadkobehOchemB5.roteFibTransducer_eq_roteFib k
  · rw [gRfB5_eq]
    exact BadkobehOchemB5.gRfB5_zero
  · rw [gRfB5_eq, roteFib_eq]
    exact BadkobehOchemB5.gRfB5_succ_eq_not_roteFib k
  · rw [gRfB5_eq, fibWord_eq]
    exact BadkobehOchemB5.gRfB5_complDiff_eq_fibWord k
  · rw [roteFib_eq, fibWord_eq]
    exact BadkobehOchemB5.roteFib_complDiff k

theorem b5_rote_fibonacci_compl_invariant_and_complexity :
    (∀ w : List Bool, IsFactorInf w gRfB5 ↔ IsFactorInf (w.map Bool.not) gRfB5) ∧
    (∀ w : List Bool, IsFactorInf w roteFib ↔ IsFactorInf (w.map Bool.not) roteFib) ∧
    (∀ n : ℕ, 1 ≤ n → factorComplexity roteFib n = 2 * n) ∧
    factorComplexity gRfB5 0 = 1 := by
  refine ⟨fun w => ?_, fun w => ?_, fun n hn => ?_, ?_⟩
  · rw [gRfB5_eq]
    exact BadkobehOchemB5.gRfB5_factors_compl_invariant w
  · rw [roteFib_eq]
    exact BadkobehOchemB5.roteFib_factors_compl_invariant w
  · rw [roteFib_eq]
    exact BadkobehOchemB5.roteFib_factor_complexity n hn
  · rw [gRfB5_eq]
    exact BadkobehOchemB5.gRfB5_factor_complexity_zero

theorem b5_sharp_deficit_gt_and_squarefree :
    (7 - Real.sqrt 5) / 4 = 2 - φ / 2 ∧
    (∀ w : List (Fin 5), ∀ p : ℕ, IsFactorInf w b5 → 1 ≤ p → IsPeriod w p →
      (7 - Real.sqrt 5) / 4 < φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ))) ∧
    (∀ u : List (Fin 5), u ≠ [] → ¬ IsFactorInf (u ++ u) b5) := by
  refine ⟨?_, fun w p hfac hp hper => ?_, fun u hu => ?_⟩
  · unfold φ; ring
  · rw [b5_eq] at hfac
    exact BadkobehOchemB5.b5_sharp_deficit_gt w p hfac hp hper
  · rw [b5_eq]
    exact BadkobehOchemB5.b5_squarefree hu

theorem b5_extremal_fib_closed_form_and_optimal :
    (∀ j : ℕ,
      ∃ w : List (Fin 5), ∃ p : ℕ,
        w ≠ [] ∧ IsFactorInf w b5 ∧ 1 ≤ p ∧ φ ^ (6 + 6 * j) ≤ (p : ℝ) ∧ IsPeriod w p ∧
        2 * (φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ))) - (4 - φ) =
          -(fibNat (12 + 6 * j) : ℝ) + (fibNat (11 + 6 * j) : ℝ) * φ ∧
        -(fibNat (12 + 6 * j) : ℝ) + (fibNat (11 + 6 * j) : ℝ) * φ =
          1 / φ ^ (11 + 6 * j) ∧
        0 < 1 / φ ^ (11 + 6 * j)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ P₀ : ℕ,
      ∃ w : List (Fin 5), ∃ p : ℕ,
        w ≠ [] ∧ IsFactorInf w b5 ∧ 1 ≤ p ∧ P₀ ≤ p ∧ IsPeriod w p ∧
        φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) < (7 - Real.sqrt 5) / 4 + ε ∧
        (5 + Real.sqrt 5) / 4 - (7 - Real.sqrt 5 + ε) / (8 * (p : ℝ)) < (w.length : ℝ) / (p : ℝ)) ∧
    (∀ L : ℕ, sSup (AsympExponentLenSet b5 L) = (5 + Real.sqrt 5) / 4) ∧
    (5 + Real.sqrt 5) / 4 = 1 + φ / 2 := by
  refine ⟨fun j => ?_, fun ε hε P₀ => ?_, fun L => ?_, ?_⟩
  · simp only [b5_eq, fibNat_eq]
    exact BadkobehOchemB5.b5_extremal_fib_family j
  · simp only [b5_eq]
    exact BadkobehOchemB5.b5_sharp_second_order_optimal ε hε P₀
  · rw [b5_eq]
    exact BadkobehOchemB5.b5_asymp_critExp_len_eq L
  · unfold φ; ring

theorem b5_invS_symmetry :
    (∀ a : Fin 5, ∀ x : ℝ, InLetterInterval a x →
      InLetterInterval (swap34 a) (invS (ietT x)) ∧ ietT (invS (ietT x)) = invS x) ∧
    (∀ a : Fin 5, ∀ y : ℝ,
      InLetterInterval (swap34 a) y ↔ ∃ x : ℝ, InLetterInterval a x ∧ invS (ietT x) = y) := by
  refine ⟨fun a x hx => ?_, fun a y => ?_⟩
  · rw [inLetterInterval_iff] at hx
    rw [inLetterInterval_iff, swap34_eq, invS_eq, ietT_eq, ietT_eq, invS_eq]
    exact BadkobehOchemB5.invS_ietT_inLetterInterval hx
  · rw [inLetterInterval_iff, swap34_eq]
    have h := BadkobehOchemB5.invS_ietT_image_eq a y
    rw [h]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (inLetterInterval_iff a x).mpr hx, by rw [invS_eq, ietT_eq]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (inLetterInterval_iff a x).mp hx, by rw [invS_eq, ietT_eq]⟩

theorem b5_avoids_F5_and_invariant :
    (∀ w ∈ badkobehOchemF5, revSwap34 w ∈ badkobehOchemF5) ∧
    (∀ w ∈ badkobehOchemF5, ¬ IsFactorInf w b5) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [revSwap34_eq, badkobehOchemF5_eq]
    exact BadkobehOchemB5.badkobehOchemF5_rev_swap34_invariant w hw
  · rw [b5_eq]
    exact BadkobehOchemB5.b5_avoids_F5 w hw

theorem fB5_iter_zero_length_eq_a005252 :
    (∀ n : ℕ, a005252 (n + 4) + a005252 (n + 2) = 2 * a005252 (n + 3) + a005252 n) ∧
    (∀ k : ℕ, (iterMorph fB5 k [0]).length = a005252 (k + 3)) := by
  refine ⟨fun n => ?_, fun k => ?_⟩
  · simp only [a005252_eq]
    exact BadkobehOchemB5.a005252_rec n
  · simp only [fB5_eq, iterMorph_eq, a005252_eq]
    exact BadkobehOchemB5.fB5_iter_zero_length_eq_a005252 k

end BadkobehOchemB5Challenge
