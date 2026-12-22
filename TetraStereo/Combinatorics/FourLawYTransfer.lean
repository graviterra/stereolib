import TetraStereo.Combinatorics.FourLawXResults

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] {x y : Word n} {A B S : Finset (ZMod n)} {f q : Scalar n}

theorem join (U V : Finset (ZMod n)) (z : Word n) :
    allUp (U ∪ V) z = allUp U z * allUp V z := by
  have bit (T : Finset (ZMod n)) : allUp T z = if T ⊆ ones z then 1 else 0 := by
    split
    · next h => exact prod_eq_one fun i hi => if_pos (mem_filter.mp (h hi)).2
    · next h =>
        obtain ⟨i,hi,hz⟩ := not_subset.mp h
        exact prod_eq_zero hi (if_neg fun e => hz (mem_filter.mpr ⟨mem_univ _,e⟩))
  simp only [bit,union_subset_iff]
  by_cases h : U ⊆ ones z <;> simp [h]

/-- Cubics whose product with the anchor indicator still has degree at most four.
In particular all quadratic terms and all cubics meeting the anchor pair work. -/
def LocalCubic (A : Finset (ZMod n)) (f : Scalar n) :=
  Order raw 3 f ∧ Order raw 4 (fun z => allUp A z * f z)

theorem square_cost (ha : A.card = 2) (hf : LocalCubic A f) (hq : Order raw 2 q) :
    Order raw 6 (fun z => (allUp A z * q z - f z)^2) := by
  have a : Order raw 2 (allUp A) := (match_order A).raise ha.le
  have e := (((a.mul hq).mul hq).sub ((hf.2.mul hq).add (hf.2.mul hq))).add (hf.1.mul hf.1)
  convert e using 1
  funext z
  have idem : allUp A z = allUp A z * allUp A z := by simpa only [union_idempotent] using join A A z
  linear_combination -(q z)^2 * idem

/-- A whole linear combination of quartics may transfer even when none of
the individual quartics is a cubic on the reference orbit. -/
theorem transport (t : Tie6 x y) (ha : A.card = 2) (hf : LocalCubic A f)
    (hq : Order raw 2 q) (e : ∀ u, allUp A (place x u) * q (place x u) = f (place x u)) :
    ∀ u, allUp A (place y u) * q (place y u) = f (place y u) := by
  have h := (total_eq t (square_cost ha hf hq)).symm
  unfold total at h
  simp only [e,sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at h
  intro u
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h u (mem_univ _)))

assert_kernel_only square_cost
assert_kernel_only transport

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
