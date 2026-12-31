import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing two scalar contacts for all exact ensemble queries

X is any set of admissible structures. Each signal is real and is averaged
with freely variable population weights. Exact inference for a specified
binary population differs from preserving every distinction of another
contact. The latter requires an affine relation already on pure states.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingContactAffine
noncomputable section

structure Law (X : Type*) where
  size : Nat
  site : Fin size → X
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

variable {X : Type*}

def Law.mean (μ : Law X) (f : X → ℝ) : ℝ :=
  ∑ i, μ.weight i * f (μ.site i)

def pureLaw (x : X) : Law X where
  size := 1
  site := fun _ => x
  weight := fun _ => 1
  nonneg := fun _ => zero_le_one
  total := by rw [Fin.sum_univ_one]

def pairLaw (x z : X) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Law X where
  size := 2
  site := fun i => if i = 0 then x else z
  weight := fun i => if i = 0 then 1-t else t
  nonneg := by
    intro i
    split
    · exact sub_nonneg.mpr hu
    · exact ht
  total := by simp [Fin.sum_univ_two]

theorem mean_pure (x : X) (f : X → ℝ) : (pureLaw x).mean f = f x := by
  simp [Law.mean, pureLaw]

theorem mean_pair (x z : X) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (f : X → ℝ) :
    (pairLaw x z t ht hu).mean f = (1-t) * f x + t * f z := by
  simp [Law.mean, pairLaw, Fin.sum_univ_two]

/-- All exact distinctions of S survive measurement of L. -/
def Refines (L S : X → ℝ) : Prop :=
  ∀ μ ν : Law X, μ.mean L = ν.mean L → μ.mean S = ν.mean S

def AffineOnStates (L S : X → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x, S x = a * L x + b

def Chords (L S : X → ℝ) : Prop :=
  ∀ x z y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (1-t)*L x + t*L z = L y → (1-t)*S x + t*S z = S y

variable {L S : X → ℝ}

theorem chords_of_refines (h : Refines L S) : Chords L S := by
  intro x z y t ht hu e
  have p := h (pairLaw x z t ht hu) (pureLaw y)
  rw [mean_pair, mean_pure, mean_pair, mean_pure] at p
  exact p e

private theorem ordered (h : Chords L S) {x y z : X}
    (hxz : L x < L z) (hxy : L x ≤ L y) (hyz : L y ≤ L z) :
    (L z - L x) * (S y - S x) = (S z - S x) * (L y - L x) := by
  let t := (L y - L x) / (L z - L x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz.le)
  have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hxz)).mpr (by linarith only [hyz])
  have e : t * (L z - L x) = L y - L x := div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
  have s := h x z y t ht hu (by linarith only [e])
  have f : S y - S x = t * (S z - S x) := by linarith only [s]
  rw [f, ← e]
  ring

/-- No maximum or minimum of the signal is needed. For an exterior y,
use the nearer anchor as the middle point of an ordered triple. -/
theorem affine_of_chords (h : Chords L S) : AffineOnStates L S := by
  by_cases sep : ∃ x z, L x < L z
  · obtain ⟨x,z,hxz⟩ := sep
    let a := (S z - S x) / (L z - L x)
    have slope : a * (L z - L x) = S z - S x :=
      div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
    refine ⟨a, S x - a * L x, ?_⟩
    intro y
    have line : (L z - L x) * (S y - S x) = (S z - S x) * (L y - L x) := by
      by_cases left : L y ≤ L x
      · linarith only [ordered h (left.trans_lt hxz) left hxz.le]
      by_cases right : L z ≤ L y
      · linarith only [ordered h (hxz.trans_le right) hxz.le right]
      exact ordered h hxz (le_of_not_ge left) (le_of_not_ge right)
    apply mul_left_cancel₀ (sub_pos.mpr hxz).ne'
    linarith only [line, congrArg (· * (L y - L x)) slope]
  · by_cases inhabited : Nonempty X
    · obtain ⟨x⟩ := inhabited
      refine ⟨0, S x, ?_⟩
      intro y
      have e : L x = L y := le_antisymm
        (le_of_not_gt fun hy => sep ⟨y,x,hy⟩) (le_of_not_gt fun hy => sep ⟨x,y,hy⟩)
      simpa using (h x x y 0 le_rfl zero_le_one (by simpa using e)).symm
    · exact ⟨0,0,fun x => (inhabited ⟨x⟩).elim⟩

theorem mean_affine {a b : ℝ} (h : ∀ x, S x = a * L x + b) (μ : Law X) :
    μ.mean S = a * μ.mean L + b := by
  unfold Law.mean
  simp only [h, mul_add, show ∀ i, μ.weight i * (a * L (μ.site i)) =
    a * (μ.weight i * L (μ.site i)) from fun i => by ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, μ.total, one_mul]

theorem refines_iff_affine : Refines L S ↔ AffineOnStates L S := by
  refine ⟨fun h => affine_of_chords (chords_of_refines h), ?_⟩
  rintro ⟨a,b,h⟩ μ ν e
  rw [mean_affine h μ, mean_affine h ν, e]

/-- A yes/no proposition on ensembles is still possible after observing
the signal of μ if a single ensemble witnesses both conditions. -/
def Possible (f : X → ℝ) (μ : Law X) (q : Law X → Prop) : Prop :=
  ∃ ν : Law X, ν.mean f = μ.mean f ∧ q ν

theorem all_queries_iff :
    (∀ μ q, Possible L μ q → Possible S μ q) ↔ AffineOnStates L S := by
  rw [← refines_iff_affine]
  constructor
  · intro h μ ν e
    obtain ⟨ξ,hξ,hμ⟩ := h ν (fun ρ => ρ.mean S = μ.mean S) ⟨μ,e,rfl⟩
    exact hμ.symm.trans hξ
  · rintro h μ q ⟨ν,e,a⟩
    exact ⟨ν,h ν μ e,a⟩

/-- Every failure has a witness on at most three pure structures. -/
theorem failure_iff : ¬ Refines L S ↔
    ∃ (x z y : X) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1),
      (pairLaw x z t ht hu).mean L = (pureLaw y).mean L ∧
      (pairLaw x z t ht hu).mean S ≠ (pureLaw y).mean S := by
  classical
  constructor
  · intro bad
    have no : ¬ Chords L S :=
      fun h => bad (refines_iff_affine.mpr (affine_of_chords h))
    unfold Chords at no
    simp only [not_forall] at no
    obtain ⟨x,z,y,t,ht,hu,e,f⟩ := no
    refine ⟨x,z,y,t,ht,hu,?_,?_⟩
    · rw [mean_pair, mean_pure]; exact e
    · rw [mean_pair, mean_pure]; exact f
  · rintro ⟨x,z,y,t,ht,hu,e,f⟩ h
    exact f (h _ _ e)

def Constant (f : X → ℝ) : Prop := ∀ x y, f x = f y

theorem refines_constant (L : X → ℝ) (c : Constant S) : Refines L S := by
  apply refines_iff_affine.mpr
  apply affine_of_chords
  intro x z y t _ _ _
  rw [c x y, c z y]
  ring

/-- Strict, query-independent improvement at zero error is possible only
over a constant channel. A gain for a chosen population can be much larger. -/
theorem strict_iff :
    (Refines L S ∧ ¬ Refines S L) ↔ Constant S ∧ ¬ Constant L := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨a,b,f⟩ := refines_iff_affine.mp h
    refine ⟨?_, fun c => k (refines_constant S c)⟩
    by_cases ha : a = 0
    · intro x y
      simp [f, ha]
    · exfalso
      apply k
      apply refines_iff_affine.mpr
      refine ⟨a⁻¹, -(a⁻¹*b), ?_⟩
      intro x
      rw [f x]
      linarith only [congrArg (· * L x) (inv_mul_cancel₀ ha)]
  · rintro ⟨c,d⟩
    refine ⟨refines_constant L c, fun h => d ?_⟩
    obtain ⟨a,b,f⟩ := refines_iff_affine.mp h
    intro x y
    rw [f x,f y,c x y]

assert_kernel_only mean_pure
assert_kernel_only mean_pair
assert_kernel_only chords_of_refines
assert_kernel_only affine_of_chords
assert_kernel_only mean_affine
assert_kernel_only refines_iff_affine
assert_kernel_only all_queries_iff
assert_kernel_only failure_iff
assert_kernel_only refines_constant
assert_kernel_only strict_iff

end
end TetraStereo.Engine.RingContactAffine
