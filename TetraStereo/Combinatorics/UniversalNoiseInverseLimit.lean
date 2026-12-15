import TetraStereo.Combinatorics.UniversalNoiseInverseFit
import TetraStereo.Combinatorics.UniversalNoiseHexScale
import TetraStereo.Combinatorics.UniversalNoiseHexClearance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative collapse of the uncalibrated inverse at constant data

Every nonconstant profile forces the fit onto the flexible branch.
Its extremal ratio bounds the angle parameter. The shortest possible
opposite chord and the width of that branch bound the squared bond
length. At a positive constant profile the limits select q = 3 and
s = c/4, regardless of which calibration produced the constant data.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open Filter
open scoped Topology
noncomputable section

def top (v : Reading) := max (v 0) (max (v 1) (v 2))
def bottom (v : Reading) := min (v 0) (min (v 1) (v 2))
def diameter (v : Reading) := top v - bottom v

private theorem bounds (v : Reading) (i : Fin 3) : bottom v ≤ v i ∧ v i ≤ top v := by
  fin_cases i <;> simp [bottom,top]

private theorem dist_bound (v : Reading) (i j : Fin 3) : |v i-v j| ≤ diameter v := by
  unfold diameter
  rw [abs_le]
  constructor <;> linarith only [(bounds v i).1,(bounds v i).2,(bounds v j).1,(bounds v j).2]

variable {s q : ℝ} {v : Reading}

private theorem lower_ratio (lo : 1 < q) (hi : q < 3) : 2 ≤ (q-1)*General.ratio q := by
  have kp := General.k_pos lo hi
  have ku := General.k_lt lo hi
  have first : 2*q*(3-q) ≤ (q+1)*General.k q := by
    linarith only [General.k_sq lo hi,mul_nonneg kp.le (sub_nonneg.mpr ku.le)]
  have next : 2*(q+1)*(3-q) ≤ (q+3)*General.k q := by
    apply le_of_mul_le_mul_left _ (show 0 < q+1 by linarith only [lo])
    linarith only [mul_le_mul_of_nonneg_left first (show 0 ≤ q+3 by linarith only [lo]),
      mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hi.le)]
  rw [General.ratio,← mul_div_assoc,le_div_iff₀ (show 0 < q+1-General.k q by
    linarith only [lo,ku])]
  linarith only [next]

private theorem noncentral {x : Fin 6 → HexagonStrip.V} (f : Cycle q x)
    (m : ∀ i, s * obs x i = v i) (nc : ¬ ∀ i, v i = v 0) :
    obs x ∈ flexible q := by
  refine ⟨?_,x,f,rfl⟩
  intro same
  apply nc
  intro i
  rw [← m i,← m 0,same]
  rfl

theorem FitsRing.angle_spread (fit : FitsRing v s q) (nc : ¬ ∀ i, v i = v 0) (i : Fin 3) :
    (3-q)*v i ≤ 2*diameter v := by
  obtain ⟨hs,lo,x,f,m⟩ := fit
  rcases f.frame.angle_bound.eq_or_lt with e|hi
  · rw [e,sub_self,zero_mul]
    linarith only [dist_bound v i i,abs_nonneg (v i-v i)]
  have flex := noncentral f m nc
  obtain ⟨j,k,g⟩ := ratio_chord lo hi flex
  have gap : 2*v k ≤ (q-1)*v j := by
    rw [← m k,← m j]
    have step := mul_le_mul_of_nonneg_right (lower_ratio lo hi) (flexible_positive lo flex k).le
    have scaled := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr lo.le)
    linarith only [mul_le_mul_of_nonneg_left step hs.le,mul_le_mul_of_nonneg_left scaled hs.le]
  unfold diameter
  linarith only [gap,(bounds v k).1,
    mul_le_mul_of_nonneg_left (bounds v j).2 (sub_nonneg.mpr lo.le),
    mul_le_mul_of_nonneg_left (bounds v i).2 (sub_nonneg.mpr hi.le)]

theorem FitsRing.width_bound (fit : FitsRing v s q) (nc : ¬ ∀ i, v i = v 0) :
    s*q*(3-q) ≤ diameter v := by
  obtain ⟨hs,lo,x,f,m⟩ := fit
  rcases f.frame.angle_bound.eq_or_lt with e|hi
  · rw [e,sub_self,mul_zero]
    exact (abs_nonneg _).trans (dist_bound v 0 0)
  obtain ⟨i,j,g⟩ := range_chord lo hi (noncentral f m nc)
  have step := mul_le_mul_of_nonneg_left g hs.le
  rw [width,← mul_assoc,← abs_of_pos hs,← abs_mul] at step
  rw [abs_of_pos hs,mul_sub s,m i,m j] at step
  exact step.trans (dist_bound v i j)

private theorem chord {x : Fin 6 → HexagonStrip.V} (f : Cycle q x) (i : Fin 3) :
    (q-1)^2 ≤ obs x i := by
  fin_cases i
  · exact f.chord 0
  · exact f.chord 1
  exact f.chord 2

theorem FitsRing.scale_spread_opt (fit : FitsRing v s q) (nc : ¬ ∀ i, v i = v 0) (i : Fin 3) :
    q*|4*s-v i| ≤ (q+1)*diameter v := by
  have width := fit.width_bound nc
  obtain ⟨hs,lo,x,f,m⟩ := fit
  have hi := f.frame.angle_bound
  have ng := sub_nonneg.mpr hi
  have qp := zero_lt_one.trans lo
  rw [← abs_of_pos qp,← abs_mul,abs_of_pos qp,abs_le]
  constructor
  · let j := i+1
    have ne : i ≠ j := by unfold j; fin_cases i <;> decide
    have pair := f.frame.slack i j ne
    rw [obs_halves] at pair
    have bound := mul_le_mul_of_nonneg_left pair hs.le
    have diff := (le_abs_self _).trans (dist_bound v i j)
    rw [← m i,← m j] at diff
    rw [← m i]
    have d0 := (abs_nonneg _).trans (dist_bound v i i)
    have low : -diameter v ≤ 4*s-s*obs x i := by
      linarith only [diff,bound,mul_nonneg hs.le ng,d0]
    linarith only [mul_le_mul_of_nonneg_left low qp.le,d0]
  rw [← m i]
  linarith only [mul_le_mul_of_nonneg_left width (show 0 ≤ q+1 by linarith only [lo]),
    mul_le_mul_of_nonneg_left (chord f i) (mul_nonneg hs.le qp.le)]

theorem FitsRing.scale_spread (fit : FitsRing v s q) (nc : ¬ ∀ i, v i = v 0) (i : Fin 3) :
    |4*s-v i| ≤ 2*diameter v := by
  have lo := fit.2.1
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans lo)
  linarith only [fit.scale_spread_opt nc i,
    mul_nonneg (sub_nonneg.mpr lo.le) ((abs_nonneg _).trans (dist_bound v i i))]

/-- A single boat realizes the optimal scale coefficient for each q
and forces the uniform coefficient 2 in both estimates as q tends to 1. -/
theorem boat_sharp (lo : 1 < q) (hi : q < 3) :
    let v : Reading := ![q+1,q+1,(q-1)^2]
    FitsRing v 1 q ∧ (¬ ∀ i, v i = v 0) ∧ 0 < diameter v ∧
      q*|4*1-v 2| = (q+1)*diameter v ∧ q*(3-q)*v 0 = (q+1)*diameter v := by
  let v : Reading := ![q+1,q+1,(q-1)^2]
  obtain ⟨x,f,m⟩ := of_pattern (boat lo hi)
  have small : (q-1)^2 < q+1 := by
    linarith only [mul_pos (zero_lt_one.trans lo) (sub_pos.mpr hi)]
  have dia : diameter v = q+1-(q-1)^2 := by
    simp [diameter,top,bottom,v,max_eq_left small.le,min_eq_right small.le]
  refine ⟨⟨zero_lt_one,lo,x,f,fun i => by rw [m,one_mul]⟩,
    fun e => small.ne (e 2),by rw [dia]; exact sub_pos.mpr small,?_,?_⟩
  · rw [dia]
    change q*|4*1-(q-1)^2| = _
    rw [abs_of_pos (by linarith only [small,hi])]
    ring
  rw [dia]
  change q*(3-q)*(q+1) = _
  ring

theorem sharp_two {K : ℝ} (small : K < 2) :
    ∃ (v : Reading) (q : ℝ), FitsRing v 1 q ∧ (¬ ∀ i, v i = v 0) ∧
      K*diameter v < |4*1-v 2| ∧ K*diameter v < (3-q)*v 0 := by
  let q := 1 + min 1 ((2-K)/2)
  have lo : 1 < q := lt_add_of_pos_right _ (lt_min zero_lt_one (by linarith only [small]))
  have hi : q < 3 := by unfold q; linarith only [min_le_left (1:ℝ) ((2-K)/2)]
  have gap : K*q < q+1 := by
    have bound : q-1 ≤ (2-K)/2 := by unfold q; linarith only [min_le_right (1:ℝ) ((2-K)/2)]
    linarith only [bound,small,mul_pos (sub_pos.mpr small) (sub_pos.mpr lo)]
  obtain ⟨f,nc,pos,sc,ang⟩ := boat_sharp lo hi
  refine ⟨_,q,f,nc,?_,?_⟩
  all_goals
    apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans lo).le
    linarith only [mul_lt_mul_of_pos_right gap pos,sc,ang]

theorem FitsRing.tendsto_planar {α : Type*} {l : Filter α} {c : ℝ}
    {a : α → Reading} {scale angle : α → ℝ}
    (fit : ∀ n, FitsRing (a n) (scale n) (angle n))
    (nc : ∀ n, ¬ ∀ i, a n i = a n 0) (pos : 0 < c)
    (lim : ∀ i, Tendsto (fun n => a n i) l (𝓝 c)) :
    Tendsto angle l (𝓝 3) ∧ Tendsto scale l (𝓝 (c/4)) := by
  have z : Tendsto (fun n => 2*diameter (a n)) l (𝓝 0) := by
    have up := (lim 0).max ((lim 1).max (lim 2))
    have down := (lim 0).min ((lim 1).min (lim 2))
    simpa only [max_self,min_self,sub_self,mul_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).mul (up.sub down)
  constructor
  · have quotient : Tendsto (fun n => 2*diameter (a n)/a n 0) l (𝓝 0) := by
      simpa only [zero_div] using z.div (lim 0) pos.ne'
    have rem : Tendsto (fun n => 3-angle n) l (𝓝 0) := by
      refine tendsto_const_nhds.squeeze quotient (fun n => ?_) (fun n => ?_)
      · obtain ⟨_,_,x,f,_⟩ := fit n
        exact sub_nonneg.mpr f.frame.angle_bound
      have p := (image_positive (a n)).mp ⟨_,_,fit n⟩ 0
      exact (le_div_iff₀ p).mpr ((fit n).angle_spread (nc n) 0)
    simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := (3:ℝ))).sub rem
  have neg : Tendsto (fun n => -(2*diameter (a n))) l (𝓝 0) := by
    simpa only [neg_zero] using z.neg
  have err : Tendsto (fun n => 4*scale n-a n 0) l (𝓝 0) :=
    neg.squeeze z (fun n => (abs_le.mp ((fit n).scale_spread (nc n) 0)).1)
      (fun n => (abs_le.mp ((fit n).scale_spread (nc n) 0)).2)
  have e : ∀ n, (4*scale n-a n 0+a n 0)/4 = scale n := by intro n; ring
  simpa only [zero_add,e] using (err.add (lim 0)).div_const 4

/-- Even a selector required to fit only positive nonconstant profiles
cannot continuously reproduce a nonplanar calibration at constant data.
Perturbing just the first diagonal already forces both limits. -/
theorem continuous_selection {scale angle : Reading → ℝ} {c : ℝ} (pos : 0 < c)
    (fits : ∀ a : Reading, (∀ i, 0 < a i) → (¬ ∀ i, a i = a 0) →
      FitsRing a (scale a) (angle a)) :
    (ContinuousAt angle (fun _ => c) → angle (fun _ => c) = 3) ∧
    (ContinuousAt scale (fun _ => c) → scale (fun _ => c) = c/4) := by
  let a : ℕ → Reading := fun n => ![c+1/((n:ℝ)+1),c,c]
  have step (n : ℕ) : c < c+1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  have positive (n : ℕ) (i : Fin 3) : 0 < a n i := by
    fin_cases i
    · exact pos.trans (step n)
    · exact pos
    exact pos
  have nc (n : ℕ) : ¬ ∀ i, a n i = a n 0 := fun e => (step n).ne (e 1)
  have lim : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 c) := by
    intro i
    fin_cases i
    · simpa only [add_zero] using (tendsto_const_nhds (x := c)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact tendsto_const_nhds
    exact tendsto_const_nhds
  have seq : Tendsto a atTop (𝓝 (fun _ => c)) := tendsto_pi_nhds.mpr lim
  obtain ⟨qLim,sLim⟩ :=
    FitsRing.tendsto_planar (fun n => fits (a n) (positive n) (nc n)) nc pos lim
  exact ⟨fun h => tendsto_nhds_unique (h.tendsto.comp seq) qLim,
    fun h => tendsto_nhds_unique (h.tendsto.comp seq) sLim⟩

assert_kernel_only continuous_selection
assert_kernel_only FitsRing.angle_spread
assert_kernel_only FitsRing.width_bound
assert_kernel_only FitsRing.scale_spread
assert_kernel_only FitsRing.scale_spread_opt
assert_kernel_only boat_sharp
assert_kernel_only sharp_two
assert_kernel_only FitsRing.tendsto_planar
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
