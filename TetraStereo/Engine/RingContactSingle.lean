import TetraStereo.Engine.RingContactLaw

/-!
# Ambiguity of individual signals and the cost of a positive tolerance

Weights may vary freely. A third available structure suffices to make each
single reading ambiguous at any sample containing two distinct structures.
With centered error bands, a strictly positive half-width on either signal
precludes exact recovery if both individual signals are ambiguous.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactSingle
open RingContactLaw RingContactAffine
noncomputable section
variable {X : Type*} {F H : X → ℝ} {μ : Law X} {u v : ℝ}

/-- The third structure is merely available. It need not occur in the sample.
If the positive pair has distinct signals, every other scalar reading lies
on its affine line, including those outside the segment. -/
theorem ambiguous {a b c : X} (ha : Positive μ a) (hb : Positive μ b)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) : ¬ Single F μ := by
  classical
  intro h
  by_cases eq : F a = F b
  · have e : (pureLaw a).mean F = (1-1)*F a + 1*F b := by simp [mean_pure,eq]
    have bad := replace_pair h ha hb (pureLaw a) 1 e e (fun x => if x = b then 1 else 0)
    simp [mean_pure,ab] at bad
  · let s := (F c - F a)/(F b - F a)
    have line : s*(F b - F a) = F c - F a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm eq))
    have e : (pureLaw c).mean F = (1-s)*F a + s*F b := by
      rw [mean_pure]
      linarith only [line]
    have bad := replace_pair h ha hb (pureLaw c) s e e (fun x => if x = c then 1 else 0)
    simp [mean_pure,ca.symm,cb.symm] at bad

/-- Competing laws must fit both bands centered at the true means. -/
def Centered (F H : X → ℝ) (μ : Law X) (u v : ℝ) : Prop :=
  ∀ ν : Law X, |ν.mean F - μ.mean F| ≤ u → |ν.mean H - μ.mean H| ≤ v →
    ∀ g : X → ℝ, ν.mean g = μ.mean g

private theorem combine (μ ν : Law X) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ ξ : Law X, ∀ g : X → ℝ, ξ.mean g - μ.mean g = t * (ν.mean g - μ.mean g) := by
  let z : Fin (μ.size + ν.size) → X := Fin.addCases μ.site ν.site
  let w : Fin (μ.size + ν.size) → ℝ :=
    Fin.addCases (fun i => (1-t)*μ.weight i) (fun j => t*ν.weight j)
  have nn (i) : 0 ≤ w i := by
    refine Fin.addCases (motive := fun i => 0 ≤ w i) (fun k => ?_) (fun k => ?_) i
    · simpa [w] using mul_nonneg (sub_nonneg.mpr hi) (μ.nonneg k)
    · simpa [w] using mul_nonneg lo (ν.nonneg k)
  have total : ∑ i, w i = 1 := by
    simp [w,Fin.sum_univ_add,← Finset.mul_sum,μ.total,ν.total]
  refine ⟨⟨_,z,w,nn,total⟩,fun g => ?_⟩
  simp [Law.mean,z,w,Fin.sum_univ_add,mul_assoc,← Finset.mul_sum]
  ring

/-- A centered reading with positive tolerance cannot resolve *exact*
uniqueness left open by the other reading, even if that one is exact. -/
theorem drop_positive (hu : 0 < u) :
    Centered F H μ u v ↔ Centered H H μ v v := by
  refine ⟨?_,fun h ν _ b => h ν b b⟩
  intro h ν b _ g
  let d := |ν.mean F - μ.mean F|
  let t := u / (u+d)
  have hd : 0 ≤ d := abs_nonneg _
  have pos := add_pos_of_pos_of_nonneg hu hd
  have lo : 0 < t := div_pos hu pos
  have hi : t ≤ 1 := (div_le_one pos).mpr (le_add_of_nonneg_right hd)
  obtain ⟨ξ,e⟩ := combine μ ν lo.le hi
  have a : |ξ.mean F - μ.mean F| ≤ u := by
    rw [e,abs_mul,abs_of_pos lo]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu.le) lo.le).trans
      (div_mul_cancel₀ u pos.ne').le
  have b' : |ξ.mean H - μ.mean H| ≤ v := by
    rw [e,abs_mul,abs_of_pos lo]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans b
  have z := e g
  rw [h ξ a b' g,sub_self] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left lo.ne')

theorem centered_iff (hf : ¬ Single F μ) (hh : ¬ Single H μ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Centered F H μ u v ↔ u = 0 ∧ v = 0 ∧ Determines F H μ := by
  constructor
  · intro h
    refine ⟨?_,?_,fun ν a b => h ν (by simpa [a] using hu) (by simpa [b] using hv)⟩
    · apply le_antisymm _ hu
      by_contra! pos
      apply hh
      intro ν a _
      have k : |ν.mean H - μ.mean H| ≤ v := by simpa [a] using hv
      exact (drop_positive pos).mp h ν k k
    · apply le_antisymm _ hv
      by_contra! pos
      apply hf
      intro ν a _
      have k : |ν.mean F - μ.mean F| ≤ u := by simpa [a] using hu
      have swap : Centered H F μ v u := fun ξ x y => h ξ y x
      exact (drop_positive pos).mp swap ν k k
  · rintro ⟨rfl,rfl,h⟩ ν a b
    exact h ν (sub_eq_zero.mp (abs_nonpos_iff.mp a)) (sub_eq_zero.mp (abs_nonpos_iff.mp b))

assert_kernel_only ambiguous
assert_kernel_only drop_positive
assert_kernel_only centered_iff
end
end TetraStereo.Engine.RingContactSingle
