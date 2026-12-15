import Mathlib.Analysis.Real.Cardinality
import TetraStereo.KernelOnly

/-!
# Forgetting the labels on countably many measurements

A set of measurements may forget the sites and all multiplicities.
If the union sweeps an interval, any classification retaining just
that set still assumes at least continuum many values.
-/
namespace TetraStereo.Combinatorics.Universal.Choice

open Set Cardinal

variable {X A B T : Type} {D : Set X}

/-- A coarser classifier cannot realize more values. -/
theorem image_bound (f : X → A) (g : X → B)
    (preserve : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    #(g '' D) ≤ #(f '' D) := by
  have witness (q : g '' D) : ∃ x ∈ D, g x = q.val := q.property
  choose pick ok eq using witness
  let key (q : g '' D) : f '' D := ⟨_,pick q,ok q,rfl⟩
  apply Cardinal.mk_le_of_injective (f := key)
  intro a b h
  exact Subtype.ext ((eq a).symm.trans
    ((preserve _ (ok a) _ (ok b) (congrArg Subtype.val h)).trans (eq b)))

theorem sweep_lower [Countable T] (value : X → T → ℝ) (f : X → A)
    (retain : ∀ x ∈ D, ∀ y ∈ D, f x = f y → range (value x) = range (value y))
    {a b : ℝ} (ne : a ≠ b)
    (covered : ∀ t ∈ uIcc a b, ∃ x ∈ D, t ∈ range (value x)) :
    𝔠 ≤ #(f '' D) := by
  have card : #(uIcc a b) = 𝔠 := by
    rcases lt_or_gt_of_ne ne with l|l
    · rw [uIcc_of_le l.le,mk_Icc_real l]
    rw [uIcc_of_ge l.le,mk_Icc_real l]
  have witness (q : f '' D) : ∃ x ∈ D, f x = q.val := q.property
  choose pick ok eq using witness
  have assign (t : uIcc a b) : ∃ q : (f '' D) × T, value (pick q.1) q.2 = t.val := by
    obtain ⟨x,hx,hit⟩ := covered t.val t.property
    let l : f '' D := ⟨_,x,hx,rfl⟩
    rw [retain x hx _ (ok l) (eq l).symm] at hit
    obtain ⟨k,hk⟩ := hit
    exact ⟨(l,k),hk⟩
  choose encode read using assign
  have inj : Function.Injective encode := by
    intro t u e
    exact Subtype.ext ((read t).symm.trans (by rw [e,read]))
  have le := Cardinal.mk_le_of_injective inj
  rw [card,mk_prod,lift_id,lift_id] at le
  rw [mul_eq_max' (aleph0_lt_continuum.le.trans le)] at le
  exact (le_max_iff.mp le).resolve_right (not_le_of_gt
    (mk_le_aleph0.trans_lt aleph0_lt_continuum))

theorem coordinate_bound [Countable T] (f : (T → ℝ) → A) (S : Set (T → ℝ)) :
    #(f '' S) ≤ 𝔠 := by
  apply mk_image_le.trans
  apply (mk_set_le S).trans
  rw [mk_arrow,lift_id,lift_id,mk_real]
  exact (power_le_power_left (aleph0_pos.trans aleph0_lt_continuum).ne' mk_le_aleph0).trans continuum_power_aleph0.le

assert_kernel_only image_bound
assert_kernel_only sweep_lower
assert_kernel_only coordinate_bound

end TetraStereo.Combinatorics.Universal.Choice
