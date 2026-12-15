import TetraStereo.Combinatorics.UniversalNoiseInverseFit
import TetraStereo.Combinatorics.UniversalNoiseHexRigid

/-! # Exact fibers of the three-distance inverse problem

A nonconstant positive triple determines scale, common angle and all
fifteen pair distances. A constant triple determines only their level.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open HexagonStrip Set
noncomputable section
variable {a b c s q t u p : ℝ}

variable {v : Reading}

theorem law (h : FitsRing v s q) :
    level (v 0) (v 1) (v 2) = s*(q+1) ∧
      ((∀ i, v i = s*(q+1)) ∨ gram (v 0) (v 1) (v 2) (s*(q-1)) = v 0*v 1*v 2) := by
  obtain ⟨hs,lo,x,hx,m⟩ := h
  rw [← obs_halves] at m
  let w := d (halves x)
  have e : v = fun i => s*w i := funext fun i => (m i).symm
  subst v
  have f := hx.frame
  have sl (i j : Fin 3) (ne : i ≠ j) : 0 ≤ 2*(q+1)-w i-w j := f.slack i j ne
  have nn : 0 ≤ 3*(s*(q+1))-(s*w 0+s*w 1+s*w 2) := by
    linarith only [mul_nonneg hs.le (sl 0 1 (by decide)),mul_nonneg hs.le (sl 1 2 (by decide)),
      mul_nonneg hs.le (sl 2 0 (by decide))]
  rcases f.split lo with same|⟨det,area⟩
  · have cv : ∀ i, w i = q+1 := same
    refine ⟨level_eq nn ?_,.inl (fun i => congrArg (s * ·) (cv i))⟩
    simp [cv]
  have line : (q+1-w 0)*(q+1-w 1)+(q+1-w 1)*(q+1-w 2)+(q+1-w 2)*(q+1-w 0) = 0 := by
    unfold w
    linear_combination area/4
  refine ⟨level_eq nn ?_,.inr ?_⟩
  · linear_combination s^2 * line
  unfold gram w
  linear_combination -s^3 * det

theorem constant_iff (c : ℝ) :
    FitsRing (fun _ => c) s q ↔ 0 < s ∧ 1 < q ∧ q ≤ 3 ∧ c = s*(q+1) := by
  constructor
  · intro h
    have eq := (law h).1
    obtain ⟨hs,lo,x,hx,_⟩ := h
    refine ⟨hs,lo,hx.frame.angle_bound,?_⟩
    simp [level,spread] at eq
    linarith only [eq]
  rintro ⟨hs,lo,hi,rfl⟩
  apply (fits_iff hs lo).mpr
  have e := mul_div_cancel_left₀ (q+1) hs.ne'
  exact ⟨hi,.inl ⟨e,e,e⟩⟩

theorem unique (ne : ¬ ∀ i, v i = v 0) (h : FitsRing v s q) (g : FitsRing v u p) :
    s = u ∧ q = p := by
  have pos := (image_positive v).mp ⟨s,q,h⟩
  have no (x : ℝ) (hc : ∀ i, v i = x) : False := ne fun i => (hc i).trans (hc 0).symm
  obtain ⟨e,ha⟩ := law h
  obtain ⟨f,hb⟩ := law g
  have eq := gram_unique (pos 0) (pos 1) (pos 2)
    (mul_pos h.1 (sub_pos.mpr h.2.1)) (mul_pos g.1 (sub_pos.mpr g.2.1))
    ((ha.resolve_left (no _)).trans (hb.resolve_left (no _)).symm)
  have same : s = u := by linarith only [e,f,eq]
  subst u
  exact ⟨rfl,add_right_cancel (mul_left_cancel₀ h.1.ne' (e.symm.trans f))⟩

theorem singleton (pos : ∀ i, 0 < v i) (ne : ¬ ∀ i, v i = v 0) :
    ∃! z : ℝ × ℝ, FitsRing v z.1 z.2 := by
  obtain ⟨s,q,h⟩ := (image_positive v).mpr pos
  exact ⟨(s,q),h,fun _ g => Prod.ext (unique ne g h).1 (unique ne g h).2⟩

theorem congruent (ne : ¬ ∀ i, v i = v 0) {x y : Fin 6 → V}
    (hs : 0 < s) (hq : 1 < q) (hx : Cycle q x) (mx : ∀ i, s*obs x i = v i)
    (hu : 0 < u) (hp : 1 < p) (hy : Cycle p y) (my : ∀ i, u*obs y i = v i) :
    HexagonCage.Congruent (fun i => Real.sqrt s • x i) (fun i => Real.sqrt u • y i) := by
  obtain ⟨rfl,rfl⟩ := unique ne ⟨hs,hq,x,hx,mx⟩ ⟨hu,hp,y,hy,my⟩
  exact hx.scaled_congruent hy (funext fun i =>
    mul_left_cancel₀ hs.ne' ((mx i).trans (my i).symm)) _

assert_kernel_only law
assert_kernel_only constant_iff
assert_kernel_only unique
assert_kernel_only singleton
assert_kernel_only congruent
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
