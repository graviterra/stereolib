import TetraStereo.Gaussian.RealDegreeInitial

/-!
# Graviterra — every intermediate onset is possible

Start with the profile delaying the first positive value as much as
possible. Take its maximum with a line through the next integer sample
and a chosen earlier zero. The slope is no larger than the following
unit secant, so the line never raises an integer sample.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

variable {p : DegreeLaw} {k : ℕ} {f : ℝ → ℝ}

theorem Profile.nonnegative (h : Profile f) (x : ℝ) : 0 ≤ f x := by
  rcases le_total x 1 with e|e
  · exact (h.vanish _ e).ge
  exact (h.vanish _ le_rfl).symm.trans_le (h.mono e)

theorem Profile.extend (h : Profile f) {a x : ℝ} (le : a+1 ≤ x) :
    (f (a+1)-f a) * (x-a) ≤ f x - f a := by
  have u := h.before (a+1) x le
  rw [add_sub_cancel_right] at u
  linarith only [u]

theorem Profile.raise (h : Profile f) {c z : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hz : 1 ≤ z) :
    Profile (fun x => max (f x) (c*(x-z))) := by
  have lin : ConvexOn ℝ univ (fun x => c*(x-z)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linarith only [congrArg (fun t : ℝ => t * (c*z)) hab]
  refine ⟨h.convex.sup lin,?_,?_,?_⟩
  · intro x y e
    exact max_le_max (h.mono e) (mul_le_mul_of_nonneg_left (sub_le_sub_right e z) hc.1)
  · intro x y e
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith only [h.bound x y e,le_max_left (f x) (c*(x-z))]
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr e) hc.2,le_max_right (f x) (c*(x-z))]
  intro x e
  rw [h.vanish x e,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.1 (sub_nonpos.mpr (e.trans hz)))]

theorem pair_bound (p : DegreeLaw) (k : ℕ) : p.mass k + p.mass (k+1) ≤ 1 := by
  have h := p.total.summable.sum_le_tsum {k,k+1} (fun i _ => p.finite_nonneg i)
  rw [Finset.sum_pair (Nat.lt_succ_self k).ne,p.total.tsum_eq] at h
  exact h.trans (sub_le_self _ p.infinity_nonneg)

variable (w : First p k)
include w

theorem First.through {z : ℝ} (hz : z ∈ Icc (knot k) (knot k + share p k)) :
    ∃ f, Fits p f ∧ IsGreatest {x | f x = 0} z := by
  let g := merged p k
  have h : Fits p g := merged_fits p k
  have pos := add_pos_of_pos_of_nonneg w.positive (p.finite_nonneg (k+1))
  have a : p.mass k ≤ (p.mass k + p.mass (k+1)) * (knot (k+1)-z) := by
    rw [knot_succ]
    linarith only [mul_le_mul_of_nonneg_left hz.2 pos.le,share_mass p k]
  have den : 0 < knot (k+1)-z := by
    by_contra! le
    exact w.positive.not_ge
      (a.trans (mul_nonpos_of_nonneg_of_nonpos pos.le le))
  let c := p.mass k / (knot (k+1)-z)
  have cp : 0 < c := div_pos w.positive den
  have cs : c ≤ p.mass k + p.mass (k+1) := (div_le_iff₀ den).mpr a
  have cross : c*(knot (k+1)-z) = g (knot (k+1)) :=
    (div_mul_cancel₀ _ den.ne').trans (w.at_next h).symm
  have fit (i : ℕ) : c*(knot i-z) ≤ g (knot i) := by
    rcases le_or_gt i k with le|lt
    · exact (mul_nonpos_of_nonneg_of_nonpos cp.le
        (sub_nonpos.mpr ((knot_mono le).trans hz.1))).trans (h.profile.nonnegative _)
    rcases (show k+1 ≤ i from lt).eq_or_lt with e|e
    · rw [← e]
      exact cross.le
    have le : knot (k+1)+1 ≤ knot i := (knot_succ (k+1)).symm.trans_le (knot_mono e)
    have b := h.profile.extend le
    rw [h.following,w.cdf] at b
    linarith only [cross,b,mul_le_mul_of_nonneg_right cs (sub_nonneg.mpr (knot_mono lt))]
  have zg : g z = 0 :=
    le_antisymm ((h.profile.mono hz.2).trans_eq w.latest.1) (h.profile.nonnegative z)
  refine ⟨fun x => max (g x) (c*(x-z)),⟨h.profile.raise
    ⟨cp.le,cs.trans (pair_bound _ _)⟩ ((knot_one _).trans hz.1),?_⟩,?_,?_⟩
  · intro i
    exact (max_eq_left (fit i)).trans (h.sample _)
  · change max (g z) (c*(z-z)) = 0
    rw [zg,sub_self,mul_zero,max_self]
  intro x hx
  have b : c*(x-z) ≤ 0 := (le_max_right (g x) (c*(x-z))).trans_eq hx
  exact le_of_not_gt fun e => b.not_gt (mul_pos cp (sub_pos.mpr e))

theorem First.interval :
    {z | ∃ f, Fits p f ∧ IsGreatest {x | f x = 0} z} =
      Icc (knot k) (knot k + share p k) := by
  ext z
  refine ⟨?_,w.through⟩
  rintro ⟨f,h,m⟩
  exact ⟨m.2 ((h.sample k).trans w.zero),w.limit h m.1⟩

#print axioms Profile.raise
#print axioms First.through
#print axioms First.interval

end Graviterra.RealDegree
end
