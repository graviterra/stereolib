import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Binary reports and subset observations

Section 13 uses rational masses on the complete Boolean cube.
Section 14 recovers the block weights from the variance identity (9).
-/

noncomputable section
open Finset
namespace GaussianNoise.Pattern

variable {ι : Type*}

def bit (b : Bool) : ℚ := if b then 1 else -1

def character (C : Finset ι) (x : ι → Bool) := ∏ i ∈ C, bit (x i)

theorem character_abs (C : Finset ι) (x : ι → Bool) : |character C x| = 1 := by
  have h (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]
  simp [character, abs_prod, h]

#print axioms character_abs

variable [DecidableEq ι] [Fintype ι]

theorem orthogonal (C D : Finset ι) :
    ∑ x : ι → Bool, character C x * character D x =
      if C = D then (2 : ℚ) ^ Fintype.card ι else 0 := by
  let f (S : Finset ι) (i : ι) (b : Bool) := if i ∈ S then bit b else 1
  have rep (S : Finset ι) (x : ι → Bool) : character S x = ∏ i, f S i (x i) := by
    simp [f, character]
  simp_rw [rep, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => f C i b * f D i b)]
  by_cases he : C = D
  · rw [if_pos he, he]
    have h (i : ι) : ∑ b, f D i b * f D i b = 2 := by
      by_cases hi : i ∈ D <;> norm_num [f, hi, bit]
    simp only [h, prod_const, card_univ]
  rw [if_neg he]
  rw [Finset.ext_iff] at he
  push Not at he
  obtain ⟨i, hi⟩ := he
  apply prod_eq_zero (mem_univ i)
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;>
    simp [hc, hd, f, bit] at hi ⊢

#print axioms orthogonal

/-- A rational mass at every binary string. -/
def table (M : Finset (Finset ι)) (ε : ℚ) (x : ι → Bool) : ℚ :=
  (1 + ε * ∑ C ∈ M, character C x) / 2 ^ Fintype.card ι

omit [DecidableEq ι] in
theorem table_positive (M : Finset (Finset ι)) {ε : ℚ} (hε : 0 < ε)
    (hsmall : ε * M.card < 1) (x : ι → Bool) : 0 < table M ε x := by
  have h : |∑ C ∈ M, character C x| ≤ (M.card : ℚ) := by
    simpa [character_abs] using abs_sum_le_sum_abs (fun C => character C x) M
  exact div_pos (by linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hε.le]) (by positivity)

#print axioms table_positive

theorem table_moment (M : Finset (Finset ι)) (ε : ℚ) (D : Finset ι) :
    ∑ x, table M ε x * character D x =
      (if D = ∅ then 1 else 0) + (if D ∈ M then ε else 0) := by
  simp only [table, div_mul_eq_mul_div, ← sum_div, add_mul, mul_assoc, sum_mul,
    sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := univ) (t := M)]
  have h : ∑ x, character D x = if ∅ = D then (2 : ℚ) ^ Fintype.card ι else 0 := by
    simpa [show (character (∅ : Finset ι)) = fun _ => 1 by ext; simp [character]]
      using orthogonal ∅ D
  simp only [h, eq_comm (a := (∅ : Finset ι))]
  simp_rw [orthogonal]
  simp only [sum_ite_eq']
  split_ifs <;> field_simp <;> ring

#print axioms table_moment

omit [Fintype ι] in
/-- Boolean lattice inversion by adjoining a single coordinate. -/
theorem invert (n : Finset ι → ℝ) (C : Finset ι) :
    (∑ A ∈ C.powerset, (-1 : ℝ) ^ (C.card - A.card) * ∑ B ∈ A.powerset, n B) = n C := by
  induction C using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i C hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih (fun B => n (insert i B))]
    refine sum_congr rfl fun A hA => ?_
    have hs := mem_powerset.mp hA
    have ha := notMem_mono hs hi
    have hc := card_le_card hs
    rw [sum_powerset_insert ha, card_insert_of_notMem hi, card_insert_of_notMem ha,
      Nat.add_sub_add_right, show C.card + 1 - A.card = C.card - A.card + 1 by omega,
      pow_succ]
    ring

#print axioms invert

/-- For every binary assignment y, the probability of agreeing on mask A. -/
def marginal (p : (ι → Bool) → ℚ) (A : Finset ι) (y : ι → Bool) : ℚ :=
  ∑ x, if ∀ i ∈ A, x i = y i then p x else 0

theorem marginal_expansion (p : (ι → Bool) → ℚ) (A : Finset ι) (y : ι → Bool) :
    marginal p A y * 2 ^ A.card =
      ∑ D ∈ A.powerset, (∑ x, p x * character D x) * character D y := by
  unfold marginal
  simp_rw [sum_mul]
  rw [sum_comm (s := A.powerset)]
  refine sum_congr rfl fun x _ => ?_
  simp only [character, mul_assoc, ← prod_mul_distrib, ← mul_sum]
  rw [← prod_one_add]
  split_ifs with h
  · have e (i : ι) (hi : i ∈ A) : 1 + bit (x i) * bit (y i) = 2 := by
      rw [h i hi]
      cases y i <;> norm_num [bit]
    rw [prod_congr rfl e, prod_const]
  · push Not at h
    obtain ⟨i, hi, hn⟩ := h
    have e : 1 + bit (x i) * bit (y i) = 0 := by
      cases hx : x i <;> cases hy : y i <;> simp [bit, hx, hy] at hn ⊢
    rw [prod_eq_zero hi e, mul_zero, zero_mul]

#print axioms marginal_expansion

theorem marginal_formula (M : Finset (Finset ι)) (ε : ℚ) (A : Finset ι) (y : ι → Bool) :
    marginal (table M ε) A y * 2 ^ A.card =
      1 + ε * ∑ D ∈ A.powerset with D ∈ M, character D y := by
  rw [marginal_expansion]
  simp_rw [table_moment, add_mul, ite_mul, one_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_eq', sum_filter, mul_sum]
  simp [character, mul_ite]

#print axioms marginal_formula

def UniformOn (p : (ι → Bool) → ℚ) (A : Finset ι) :=
  ∀ y : ι → Bool, marginal p A y = 1 / 2 ^ A.card

/-- One assignment, the all-positive string, witnesses every failure. -/
theorem detects (M : Finset (Finset ι)) {ε : ℚ} (hε : 0 < ε) (A : Finset ι) :
    UniformOn (table M ε) A ↔ ∀ C ∈ M, ¬ C ⊆ A := by
  simp only [UniformOn, eq_div_iff (by positivity : (2 : ℚ) ^ A.card ≠ 0), marginal_formula]
  constructor
  · intro h C hc hs
    have he := h (fun _ => true)
    simp [character, bit] at he
    exact he.elim hε.ne' (fun hh => hh hs hc)
  · intro h y
    have he : A.powerset.filter (· ∈ M) = ∅ := by
      exact filter_eq_empty_iff.mpr fun D hd hm => h D hm (mem_powerset.mp hd)
    rw [he, sum_empty, mul_zero, add_zero]

#print axioms detects

/-- The minimal excluded subsets of a prescribed family. -/
def missing (K : Finset (Finset ι)) : Finset (Finset ι) :=
  univ.filter fun C => C ∉ K ∧ ∀ B ∈ C.powerset, B ≠ C → B ∈ K

theorem missing_criterion (K : Finset (Finset ι))
    (down : ∀ A ∈ K, ∀ B ⊆ A, B ∈ K) (A : Finset ι) :
    (∀ C ∈ missing K, ¬ C ⊆ A) ↔ A ∈ K := by
  constructor
  · intro h
    by_contra hn
    let S := A.powerset.filter (· ∉ K)
    obtain ⟨C, hc, hmin⟩ := exists_min_image S card
      ⟨A, mem_filter.mpr ⟨mem_powerset_self _, hn⟩⟩
    obtain ⟨hs, he⟩ := mem_filter.mp hc
    have hca := mem_powerset.mp hs
    apply h C _ hca
    refine mem_filter.mpr ⟨mem_univ _, he, fun B hb hne => ?_⟩
    by_contra hbk
    have hbc := mem_powerset.mp hb
    exact hne (eq_of_subset_of_card_le hbc (hmin B
      (mem_filter.mpr ⟨mem_powerset.mpr (hbc.trans hca), hbk⟩)))
  · exact fun ha C hc hs => (mem_filter.mp hc).2.1 (down A ha C hs)

#print axioms missing_criterion

/-- Every downward-closed family containing all sets of size at most two
is exactly the uniform-marginal family of a strictly positive rational law. -/
theorem realization (K : Finset (Finset ι))
    (down : ∀ A ∈ K, ∀ B ⊆ A, B ∈ K) (pairs : ∀ A : Finset ι, A.card ≤ 2 → A ∈ K) :
    ∃ p : (ι → Bool) → ℚ, (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧
      (∀ A : Finset ι, A.card ≤ 2 → UniformOn p A) ∧
      (∀ A : Finset ι, UniformOn p A ↔ A ∈ K) := by
  let M := missing K
  let ε : ℚ := 1 / (M.card + 1 : ℚ)
  have hp : 0 < ε := by unfold ε; positivity
  have hs : ε * M.card < 1 := by
    unfold ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have law (A : Finset ι) : UniformOn (table M ε) A ↔ A ∈ K :=
    (detects M hp A).trans (missing_criterion K down A)
  refine ⟨table M ε, table_positive M hp hs, ?_, fun A h => (law A).mpr (pairs A h), law⟩
  simpa [marginal] using (law ∅).mpr (pairs ∅ (by simp)) (fun _ => true)

#print axioms realization

omit [Fintype ι] in
/-- Recover every multiplicity from the variance measurements in (9). -/
theorem recover_weights (n : Finset ι → ℕ) (v : Finset ι → ℝ) {d : ℝ} (hd : 0 < d)
    (measure : ∀ A, v A = (A.card : ℝ) + (2 / d) * ∑ B ∈ A.powerset, (n B : ℝ))
    (C : Finset ι) :
    (n C : ℝ) = ∑ A ∈ C.powerset,
      (-1 : ℝ) ^ (C.card - A.card) * (d * (v A - A.card) / 2) := by
  have h (A : Finset ι) : d * (v A - A.card) / 2 = ∑ B ∈ A.powerset, (n B : ℝ) := by
    rw [measure, add_sub_cancel_left]
    field_simp
  simp_rw [h]
  exact (invert (fun B => (n B : ℝ)) C).symm

#print axioms recover_weights

/-- The one-block parity distribution is supported on even strings
(where false encodes a minus sign). Every proper subreport is uniform. -/
theorem parity_block (C : Finset ι) (hc : C.Nonempty) :
    (∑ x, table {C} 1 x) = 1 ∧
    (∀ x, table {C} 1 x =
      if character C x = 1 then 2 / (2 : ℚ) ^ Fintype.card ι else 0) ∧
    (∀ A, UniformOn (table {C} 1) A ↔ ¬ C ⊆ A) := by
  have law (A : Finset ι) : UniformOn (table {C} 1) A ↔ ¬ C ⊆ A := by
    simpa using detects {C} (by norm_num : (0 : ℚ) < 1) A
  refine ⟨?_, ?_, law⟩
  · simpa [marginal] using (law ∅).mpr (by simp [hc.ne_empty]) (fun _ => true)
  intro x
  have hs := character_abs C x
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hs with h | h <;> norm_num [table, h]

#print axioms parity_block

omit [Fintype ι] in
/-- At the completing fork, both children have the same parity. -/
theorem common_parity {A B : Finset ι} (h : Disjoint A B) {x : ι → Bool}
    (hx : character (A ∪ B) x = 1) : character A x = character B x := by
  have he : character A x * character B x = 1 := by
    simpa [character, prod_union h] using hx
  have hs := character_abs B x
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hs with h | h <;> rw [h] at he ⊢ <;> linarith

#print axioms common_parity

/-- Multiplicity of blocks completed for the first time at a given fork. -/
def newBlocks (n : Finset ι → ℕ) (A B : Finset ι) : ℝ :=
  ∑ C ∈ (A ∪ B).powerset, if ¬ C ⊆ A ∧ ¬ C ⊆ B then (n C : ℝ) else 0

omit [Fintype ι] in
theorem completed_split (n : Finset ι → ℕ) (h0 : n ∅ = 0)
    {A B : Finset ι} (h : Disjoint A B) :
    (∑ C ∈ (A ∪ B).powerset, (n C : ℝ)) =
      (∑ C ∈ A.powerset, (n C : ℝ)) + (∑ C ∈ B.powerset, (n C : ℝ)) + newBlocks n A B := by
  have expand (S : Finset ι) (hs : S ⊆ A ∪ B) :
      (∑ C ∈ S.powerset, (n C : ℝ)) =
        ∑ C ∈ (A ∪ B).powerset, if C ⊆ S then (n C : ℝ) else 0 := by
    rw [← sum_filter]
    congr 1
    ext C
    simp only [mem_filter, mem_powerset]
    exact ⟨fun he => ⟨he.trans hs, he⟩, And.right⟩
  rw [expand A subset_union_left, expand B subset_union_right, newBlocks,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  by_cases ha : C ⊆ A <;> by_cases hb : C ⊆ B
  · have he : C = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hc =>
      disjoint_left.mp h (ha hc) (hb hc)
    simp [he, h0]
  all_goals simp [ha, hb]

#print axioms completed_split

/-- The variance recursion for disjoint binary trees. The fork rule
assumes a covariance of 1/d for each newly completed parity block.
It is the input from the flag construction in Section 14. -/
inductive TreeVariance (n : Finset ι → ℕ) (d : ℝ) : Finset ι → ℝ → Prop where
  | empty : TreeVariance n d ∅ 0
  | leaf (i : ι) : TreeVariance n d {i} 1
  | fork {A B : Finset ι} {u v : ℝ} : Disjoint A B →
      TreeVariance n d A u → TreeVariance n d B v →
      TreeVariance n d (A ∪ B) (u + v + 2 / d * newBlocks n A B)

omit [Fintype ι] in
/-- The local covariance rule yields (9) independently of the tree shape. -/
theorem variance_formula {n : Finset ι → ℕ} {d v : ℝ} {A : Finset ι}
    (small : ∀ C : Finset ι, C.card ≤ 2 → n C = 0) (tree : TreeVariance n d A v) :
    v = (A.card : ℝ) + 2 / d * ∑ C ∈ A.powerset, (n C : ℝ) := by
  have h (S : Finset ι) (hs : S.card ≤ 2) : (∑ C ∈ S.powerset, (n C : ℝ)) = 0 := by
    refine sum_eq_zero fun C hc => ?_
    rw [small C ((card_le_card (mem_powerset.mp hc)).trans hs), Nat.cast_zero]
  induction tree with
  | empty => rw [h ∅ (by simp)]; simp
  | leaf i => rw [h {i} (by simp)]; simp
  | fork hab _ _ hu hv =>
    rw [hu, hv, completed_split n (small ∅ (by simp)) hab, card_union_of_disjoint hab, Nat.cast_add]
    ring

#print axioms variance_formula

/-- Joint entropy of a positive finite law. -/
def entropy {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  -∑ x, p x * Real.log (p x)

/-- The entropy step in Section 13. For a full-support joint report
on N outcomes, the sum of the individual fair-bit entropies is log N.
A pairing at least that large and obeying the squared Cauchy bound
forces the joint report to be uniform. -/
theorem uniform_of_pairing {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) {a b : ℝ}
    (ha : a = Real.log (Fintype.card Ω)) (ha0 : 0 < a)
    (pair : a ≤ b) (cauchy : b ^ 2 ≤ a * entropy p) :
    ∀ x, p x = 1 / Fintype.card Ω := by
  intro x
  have hn : (0 : ℝ) < Fintype.card Ω := by
    letI : Nonempty Ω := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have lower : a ≤ entropy p := by
    apply le_of_mul_le_mul_left _ ha0
    rw [← sq]
    exact (pow_le_pow_left₀ ha0.le pair 2).trans cauchy
  let q : ℝ := 1 / Fintype.card Ω
  have hq : 0 < q := by unfold q; positivity
  have hlog : Real.log q = -a := by simp [q, ha]
  by_contra hx
  have upper : (∑ y, p y * Real.log (q / p y)) < ∑ y, (q - p y) := by
    refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ _, ?_⟩
    · have hh := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hq (hp y))) (hp y).le
      rwa [mul_sub, mul_div_cancel₀ _ (hp y).ne', mul_one] at hh
    · have he : q / p x ≠ 1 := fun h => hx ((div_eq_one_iff_eq (hp x).ne').mp h).symm
      have hh := mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hq (hp x)) he) (hp x)
      rwa [mul_sub, mul_div_cancel₀ _ (hp x).ne', mul_one] at hh
  simp_rw [Real.log_div hq.ne' (hp _).ne', hlog, mul_sub, sum_sub_distrib,
    ← sum_mul, hs, sum_const, card_univ, nsmul_eq_mul] at upper
  rw [show (Fintype.card Ω : ℝ) * q = 1 from mul_div_cancel₀ _ hn.ne'] at upper
  unfold entropy at lower
  linarith

#print axioms uniform_of_pairing

/-- A positive rational law can be sampled by drawing one uniform point
from the disjoint union of finite fibers and retaining its first coordinate. -/
theorem uniform_coordinate {Ω : Type*} [Fintype Ω] {p : Ω → ℚ}
    (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    ∃ w : Ω → ℕ, (∀ x, 0 < w x) ∧
      ∀ f : Ω → ℚ, (∑ t : (Σ x, Fin (w x)), f t.1) /
        (Fintype.card (Σ x, Fin (w x)) : ℚ) = ∑ x, p x * f x := by
  classical
  let d (x : Ω) := (p x).den
  let D := ∏ x, d x
  have hd (x : Ω) : 0 < d x := (p x).den_pos
  have hD : 0 < D := prod_pos (fun x _ => hd x)
  let w (x : Ω) := (p x).num.natAbs * ∏ y ∈ univ.erase x, d y
  have mult (x : Ω) : (w x : ℚ) = D * p x := by
    have hn := (Rat.num_pos.mpr (hp x)).le
    have hd' : (d x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd x).ne'
    have pform : ((p x).num : ℚ) = d x * p x := by
      exact (div_eq_iff hd').mp (Rat.num_div_den _) |>.trans (mul_comm _ _)
    unfold w D
    rw [← mul_prod_erase univ d (mem_univ x), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_natAbs, abs_of_nonneg hn, pform]
    ring
  refine ⟨w, fun x => Nat.cast_pos (α := ℚ) |>.mp ?_, fun f => ?_⟩
  · rw [mult]
    exact mul_pos (by exact_mod_cast hD) (hp x)
  have hc : (Fintype.card (Σ x, Fin (w x)) : ℚ) = D := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, mult, ← mul_sum, hs, mul_one]
  rw [hc, Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mult, mul_assoc, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hD.ne')

#print axioms uniform_coordinate

end GaussianNoise.Pattern
