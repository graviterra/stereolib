import TetraStereo.Gaussian.RealDegreeSharp

/-!
# Graviterra — the entire range of a fractional observation

Every intermediate value between the two sharp profiles can be achieved.
The largest possible uncertainty in one cell is a*b/(a+b), attained at
the barycentre of the adjacent masses a and b. This is a statement about
abstract convex profiles with the given integer data.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

variable {p : DegreeLaw} {f g : ℝ → ℝ} {u : ℝ}

theorem Fits.mix (h : Fits p f) (j : Fits p g) (hu : u ∈ Icc (0:ℝ) 1) :
    Fits p (fun x => (1-u)*f x + u*g x) := by
  have pos := sub_nonneg.mpr hu.2
  refine ⟨⟨⟨convex_univ,?_⟩,?_,?_,?_⟩,?_⟩
  · intro x a y b v w hv hw e
    have r := h.profile.convex.2 a b hv hw e
    have s := j.profile.convex.2 a b hv hw e
    simp only [smul_eq_mul] at r s ⊢
    linarith only [mul_le_mul_of_nonneg_left r pos,mul_le_mul_of_nonneg_left s hu.1]
  · intro x y e
    exact add_le_add (mul_le_mul_of_nonneg_left (h.profile.mono e) pos)
      (mul_le_mul_of_nonneg_left (j.profile.mono e) hu.1)
  · intro x y e
    linarith only [mul_le_mul_of_nonneg_left (h.profile.bound x y e) pos,
      mul_le_mul_of_nonneg_left (j.profile.bound x y e) hu.1]
  · intro x e
    rw [h.profile.vanish x e,j.profile.vanish x e,mul_zero,mul_zero,add_zero]
  intro k
  rw [h.sample,j.sample]
  ring

variable (p) (k : ℕ)

theorem observations {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    {y | ∃ f, Fits p f ∧ f (knot k+t) = y} =
      Icc (chord p k t - width p k t) (chord p k t) := by
  obtain ⟨lo,hi,a,b,h⟩ := sharp p k
  obtain ⟨e,d,bounds⟩ := h t ht
  rw [← d,← e]
  let x := knot k+t
  ext y
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact bounds f hf
  rintro ⟨l,r⟩
  by_cases z : lo x = hi x
  · exact ⟨lo,a,le_antisymm l (r.trans_eq z.symm)⟩
  have pos : 0 < hi x - lo x := sub_pos.mpr ((l.trans r).lt_of_ne z)
  let u := (y-lo x) / (hi x-lo x)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr l) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right r _)⟩
  refine ⟨_,a.mix b hu,?_⟩
  have e : u*(hi x-lo x) = y-lo x := div_mul_cancel₀ _ pos.ne'
  change (1-u)*lo x + u*hi x = y
  linarith only [e]

theorem maximum_gap :
    IsGreatest {v | ∃ (f : ℝ → ℝ) (t : ℝ), Fits p f ∧ t ∈ Icc (0:ℝ) 1 ∧
      chord p k t - f (knot k+t) = v}
      (p.mass k * p.mass (k+1) / (p.mass k + p.mass (k+1))) := by
  have e : share p k * p.mass k = (1-share p k)*p.mass (k+1) := by
    linarith only [share_mass p k]
  rw [mul_div_assoc]
  change IsGreatest _ (p.mass k * share p k)
  rw [mul_comm (p.mass k)]
  constructor
  · refine ⟨_,_,merged_fits p k,share_unit p k,?_⟩
    rw [merge_width p k (share_unit p k),width,e,min_self]
  rintro _ ⟨f,t,h,ht,rfl⟩
  apply (h.lower ht).trans
  rcases le_total t (share p k) with le|le
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right le (p.finite_nonneg k))
  exact (min_le_right _ _).trans
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left le 1) (p.finite_nonneg _)).trans_eq e.symm)

#print axioms Fits.mix
#print axioms observations
#print axioms maximum_gap

end Graviterra.RealDegree
end
