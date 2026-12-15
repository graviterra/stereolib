import TetraStereo.Combinatorics.UniversalNoiseInverseStable

/-! # Sharp uniform estimation with interval calibration

The scale is a squared length in [l,u]. The channel error is additive
in the same squared-length unit. The loss is absolute error in q.
Even an arbitrary nonlinear estimator cannot improve the worst case.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open HexagonStrip Set
noncomputable section
variable {a b c s q t u p : ℝ}

def risk (l u r : ℝ) := min 1 ((r+2*(u-l))/u)

def estimates (l u r b : ℝ) (f : Reading → ℝ) :=
  ∀ (v w : Reading) (s q : ℝ), s ∈ Icc l u → FitsRing v s q →
    (∀ i, |w i-v i| ≤ r) → |f w-q| ≤ b

def estimate (l u r : ℝ) (w : Reading) :=
  if u ≤ r+2*(u-l) then 2 else (D w+2*(u-l))/u-1

variable {l r : ℝ} (hl : 0 < l) (hu : l ≤ u) (hr : 0 ≤ r)
include hl hu

theorem upper : estimates l u r (risk l u r) (estimate l u r) := by
  intro v w s q hs g err
  have d : D v = s*(q+1) := (law g).1
  obtain ⟨_,lo,x,hx,_⟩ := g
  have hi := hx.frame.angle_bound
  have pos := hl.trans_le hu
  unfold risk estimate
  split
  next h =>
    rw [min_eq_left ((le_div_iff₀ pos).mpr (by linarith only [h])),abs_le]
    constructor <;> linarith only [lo,hi]
  next h =>
    rw [min_eq_right ((div_le_iff₀ pos).mpr (by linarith only [h])),abs_le]
    obtain ⟨m,n⟩ := abs_le.mp (nonexpansive err)
    have a := mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ q+1 by linarith only [lo])
    have b := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hi)
    constructor <;> field_simp <;> linarith only [a,b,hs.1,d,m,n]

include hr

theorem lower {f : Reading → ℝ} (good : estimates l u r b f) : risk l u r ≤ b := by
  have pos := hl.trans_le hu
  by_contra! small
  have base : 0 ≤ b := by
    have h := good _ (fun _ => 4*l) l 3 ⟨le_rfl,hu⟩
      ((constant_iff (4*l)).mpr ⟨hl,by norm_num,le_rfl,by ring⟩) (fun _ => by simpa)
    exact (abs_nonneg _).trans h
  obtain ⟨d,db,big⟩ := exists_between small
  have h := lt_min_iff.mp big
  have cap := (lt_div_iff₀ pos).mp h.2
  let z := max l (u*(1-d/2))
  have dz : z ∈ Icc l u :=
    ⟨le_max_left _ _,max_le hu (mul_le_of_le_one_right pos.le (by linarith))⟩
  let x := u*(4-2*d)
  have bot : x ≤ 4*z := by
    unfold x z
    linarith only [le_max_right l (u*(1-d/2))]
  have top : 4*z ≤ x+2*r := by
    unfold x z
    rcases max_choice l (u*(1-d/2)) with e|e <;> rw [e] <;> linarith only [cap,hr]
  let w : Reading := fun _ => (x+4*z)/2
  have first := good _ w u (3-2*d) ⟨hu,le_rfl⟩
    ((constant_iff x).mpr ⟨pos,by linarith only [h.1],by linarith only [db,base],
      by unfold x; ring⟩) (fun _ => abs_le.mpr ⟨by unfold w; linarith,by unfold w; linarith⟩)
  have second := good _ w z 3 dz
    ((constant_iff (4*z)).mpr ⟨hl.trans_le dz.1,by norm_num,le_rfl,by ring⟩)
    (fun _ => abs_le.mpr ⟨by unfold w; linarith,by unfold w; linarith⟩)
  linarith only [(abs_le.mp first).2,(abs_le.mp second).1,db]

theorem minimax : (∃ f, estimates l u r b f) ↔ risk l u r ≤ b := by
  constructor
  · rintro ⟨f,g⟩
    exact lower hl hu hr g
  exact fun h => ⟨estimate l u r,fun v w s q hs g e => (upper hl hu v w s q hs g e).trans h⟩

assert_kernel_only upper
assert_kernel_only lower
assert_kernel_only minimax
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
