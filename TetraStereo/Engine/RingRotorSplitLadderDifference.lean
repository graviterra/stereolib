import TetraStereo.Engine.RingRotorSplitLadderNested

/-! # The exact variance of each difference of prefix scores -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Inverse (segment window window_regular window_mono segment_record infoAt)
open Launch (stream fresh)
open Filter Topology
variable {x : ℝ} (S : ℕ → Pair)

def bilinear (c d x y : ℝ) := c^2*x + d^2*y + 2*c*d*x

private theorem expand {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (c d a r : ℝ) :
    (c*z a x r y+d*z a x r t)^2+(c*w a x r y+d*w a x r t)^2 +
      bilinear (c*β a x r y) (d*β a x r t) y t =
    bilinear c d (Bridge.step a x r y) (Bridge.step a x r t) := by
  unfold bilinear
  linear_combination c^2 * Launch.energy (a := a) (r := r) hx.le hy +
    d^2 * Launch.energy (a := a) (r := r) hx.le ht +
    (2*c*d) * nested_energy (a := a) (r := r) hx hy ht

theorem raw_step (x : ℝ) (i n : ℕ) (ω : Bath) :
    raw S x i (n+1) ω =
      z (S i).v x (S i).u (window S (i+1) n x) * (ω 0).1 +
      w (S i).v x (S i).u (window S (i+1) n x) * (ω 0).2 +
      β (S i).v x (S i).u (window S (i+1) n x) * raw S x (i+1) n (rest ω) := by
  simp only [raw,Inverse.segment,linear,segment_record]

theorem nested_law (hx : 0 < x) (i n m : ℕ) (hn : n ≤ m) (c d : ℝ) :
    stream.map (fun ω => c*raw S x i n ω + d*raw S x i m ω) =
      gaussianReal 0 (bilinear c d (window S i n x) (window S i m x)).toNNReal := by
  induction n generalizing m i c d with
  | zero =>
    have hz (ω) : raw S x i 0 ω = 0 := rfl
    simp only [hz,window,bilinear,mul_zero,zero_add,add_zero]
    exact nested_zero S hx i m d
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      let a := (S i).v
      let r := (S i).u
      let y := window S (i+1) n x
      let t := window S (i+1) m x
      let b := c * β a x r y
      let f := d * β a x r t
      let u := c*z a x r y+d*z a x r t
      let v := c*w a x r y+d*w a x r t
      have hy : 0 ≤ y := (window_regular S (i+1) n).1 _ hx
      have ht : y ≤ t := window_mono S (i+1) hx (Nat.le_of_succ_le_succ hn)
      have h : 0 ≤ bilinear b f y t := by
        rw [show bilinear b f y t = (b+f)^2*y + f^2*(t-y) by unfold bilinear; ring]
        exact add_nonneg (mul_nonneg (sq_nonneg _) hy)
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht))
      have hg := gaussian_combine (μ := normal.prod normal) (ν := stream)
        (s := fun q => u*q.1+v*q.2)
        (t := fun ω => b*raw S x (i+1) n ω + f*raw S x (i+1) m ω)
        (i := u^2+v^2) (j := bilinear b f y t) (by fun_prop) (by fun_prop)
        (by positivity) h (pair_law u v) (ih (i+1) m (by omega) b f) 1 1
      have he : u^2+v^2 + bilinear b f y t =
          bilinear c d (window S i (n+1) x) (window S i (m+1) x) :=
        expand hx hy (hy.trans ht) c d a r
      simp only [one_pow,one_mul,he] at hg
      rw [← fresh,Measure.map_map (by fun_prop) join_meas,← hg]
      congr 1
      funext ω
      simp only [Function.comp_apply,raw_step,show rest (join ω) = ω.2 from rfl,
        show join ω 0 = ω.1 from rfl]
      dsimp only [u,v,b,f,y,t,r,a]
      ring

assert_kernel_only nested_law
end TetraStereo.Engine.RingSaddle.Vary
