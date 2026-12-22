import TetraStereo.Engine.RingRotorSplitExperiment
import TetraStereo.Engine.RingRotorSplitInverseFinite

/-!
# The normalized Gaussian experiment for a varying clock

For each step the positive scaled coefficients are u and v. The variance x
of the extra displacement is common across steps. At each step use the
information of the remaining list in the Gaussian change of measure.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Vary
open MeasureTheory ProbabilityTheory
open Inverse (Pair record record_regular)
open Launch (Bath Record push push_meas rest rest_meas join join_meas bath normal
  β k z w first second sensitivity energy translate translate_meas pair_shift pair_law
  combine gaussian_combine tilt map_density GaussianExperiment)

def read (x : ℝ) : List Pair → ℝ → Bath → Record
  | [], _, _ => 0
  | p::xs, d, ω =>
    push ((p.u+p.v)*d + (ω 0).1 + Real.sqrt x*(ω 0).2)
      (read x xs (p.v*d+(ω 0).1) (rest ω))

def score (x : ℝ) : List Pair → Record → ℝ
  | [], _ => 0
  | p::xs, y => k p.v x p.u (record xs x) * y 0 +
    β p.v x p.u (record xs x) * score x xs (rest y)

def linear (x : ℝ) : List Pair → Bath → ℝ
  | [], _ => 0
  | p::xs, ω => z p.v x p.u (record xs x)*(ω 0).1 +
    w p.v x p.u (record xs x)*(ω 0).2 + β p.v x p.u (record xs x)*linear x xs (rest ω)

def shift (x : ℝ) : List Pair → ℝ → Bath → Bath
  | [], _, ω => ω
  | p::xs, d, ω =>
    push (z p.v x p.u (record xs x)*d + (ω 0).1, w p.v x p.u (record xs x)*d + (ω 0).2)
      (shift x xs (β p.v x p.u (record xs x)*d) (rest ω))

@[fun_prop] theorem read_joint (x : ℝ) (xs : List Pair) :
    Measurable (fun y : ℝ × Bath => read x xs y.1 y.2) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih =>
    simp only [read]
    exact push_meas (by fun_prop) (ih.comp (f := fun y : ℝ × Bath =>
      (p.v*y.1+(y.2 0).1, rest y.2)) (by fun_prop))

@[fun_prop] theorem read_meas (x : ℝ) (xs : List Pair) (d : ℝ) :
    Measurable (read x xs d) :=
  (read_joint x xs).comp (f := fun ω : Bath => (d,ω)) (by fun_prop)

@[fun_prop] theorem linear_meas (x : ℝ) (xs : List Pair) : Measurable (linear x xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih =>
    change Measurable (fun ω => linear x (p::xs) ω)
    simp only [linear]
    fun_prop

@[fun_prop] theorem score_meas (x : ℝ) (xs : List Pair) : Measurable (score x xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih =>
    change Measurable (fun y => score x (p::xs) y)
    simp only [score]
    fun_prop

@[fun_prop] theorem shift_meas (x : ℝ) (xs : List Pair) (d : ℝ) :
    Measurable (shift x xs d) := by
  induction xs generalizing d with
  | nil => exact measurable_id
  | cons p xs ih =>
    change Measurable (fun ω => shift x (p::xs) d ω)
    simp only [shift]
    exact push_meas (by fun_prop) ((ih _).comp rest_meas)

variable {x : ℝ}

theorem score_read (hx : 0 < x) (xs : List Pair) (d : ℝ) (ω : Bath) :
    score x xs (read x xs d ω) = record xs x * d + linear x xs ω := by
  induction xs generalizing d ω with
  | nil => simp [score,record,linear]
  | cons p xs ih =>
    have hn := (record_regular xs).1 x hx
    have hrest (b : ℝ) (y : Record) : rest (push b y) = y := rfl
    rw [read,score,hrest,ih,linear,record,Inverse.add,← sensitivity hx.le hn,
      ← second hx.le hn,w,push]
    ring

theorem read_shift (hx : 0 < x) (xs : List Pair) (u d : ℝ) (ω : Bath) :
    read x xs (u+d) ω = read x xs u (shift x xs d ω) := by
  induction xs generalizing u d ω with
  | nil => rfl
  | cons p xs ih =>
    have hn := (record_regular xs).1 x hx
    have hrest (b : ℝ × ℝ) (y : Bath) : rest (push b y) = y := rfl
    simp only [shift,read,hrest,push]
    congr 1
    · rw [← first (a := p.v) (r := p.u) hx.le hn]
      ring
    · rw [← ih]
      unfold z
      ring_nf

theorem shift_bath (hx : 0 < x) (xs : List Pair) (d : ℝ) :
    (bath xs.length).map (shift x xs d) = (bath xs.length).withDensity
      (fun ω => tilt d (record xs x) (linear x xs ω)) := by
  induction xs generalizing d with
  | nil =>
    change (bath 0).map id = _
    simp [linear,record,tilt]
  | cons p xs ih =>
    let j := record xs x
    let u := z p.v x p.u j
    let v := w p.v x p.u j
    let b := β p.v x p.u j
    have hp := combine (μ := normal.prod normal) (ν := bath xs.length)
      (s := fun q => u*q.1+v*q.2) (t := linear x xs)
      (u := 1) (v := b) (d := d) (i := u^2+v^2) (j := j)
      (translate_meas u v d) (shift_meas x xs (b*d)) (by fun_prop) (linear_meas x xs)
      (by rw [one_mul]; exact pair_shift ..) (ih _)
    have hj : u^2+v^2 + b^2*j = record (p::xs) x :=
      energy hx.le ((record_regular xs).1 x hx)
    simp only [one_pow,one_mul,hj] at hp
    rw [List.length_cons,bath,Measure.map_map (shift_meas ..) join_meas,
      ← map_density _ join_meas (by fun_prop)]
    have hcomp : shift x (p::xs) d ∘ join =
        join ∘ Prod.map (translate u v d) (shift x xs (b*d)) := rfl
    rw [hcomp,← Measure.map_map join_meas
      ((translate_meas ..).prodMap (shift_meas ..)),hp]
    rfl

theorem linear_law (hx : 0 < x) (xs : List Pair) :
    (bath xs.length).map (linear x xs) = gaussianReal 0 (record xs x).toNNReal := by
  induction xs with
  | nil =>
    rw [List.length_nil,bath,Measure.map_dirac (linear_meas ..)]
    simp [linear,record]
  | cons p xs ih =>
    let j := record xs x
    let u := z p.v x p.u j
    let v := w p.v x p.u j
    let b := β p.v x p.u j
    have hn := (record_regular xs).1 x hx
    have hp := gaussian_combine (μ := normal.prod normal) (ν := bath xs.length)
      (s := fun q => u*q.1+v*q.2) (t := linear x xs)
      (i := u^2+v^2) (j := j) (by fun_prop) (linear_meas x xs)
      (by positivity) hn (pair_law u v) ih 1 b
    have hj : u^2+v^2 + b^2*j = record (p::xs) x := energy hx.le hn
    simp only [one_pow,one_mul,hj] at hp
    rw [List.length_cons,bath,Measure.map_map (linear_meas ..) join_meas]
    exact hp

/-- The information in the varying-clock inverse problem is the variance of
the sufficient Gaussian score and the coefficient in the exact likelihood. -/
theorem experiment (hx : 0 < x) (xs : List Pair) :
    GaussianExperiment (fun d => (bath xs.length).map (read x xs d))
      (score x xs) (record xs x) := by
  refine ⟨(record_regular xs).1 x hx,score_meas ..,?_,?_⟩
  · intro d
    have heq : read x xs d = read x xs 0 ∘ shift x xs d := by
      funext ω
      simpa using read_shift hx xs 0 d ω
    rw [heq,← Measure.map_map (read_meas ..) (shift_meas ..),shift_bath hx,
      ← map_density _ (read_meas ..) (by fun_prop)]
    simp only [score_read hx,mul_zero,zero_add]
  · intro d
    rw [Measure.map_map (score_meas ..) (read_meas ..)]
    have heq : score x xs ∘ read x xs d =
        (fun s => record xs x * d + s) ∘ linear x xs := funext (score_read hx xs d)
    rw [heq,← Measure.map_map (by fun_prop) (linear_meas ..),linear_law hx,
      gaussianReal_map_const_add,zero_add]

assert_kernel_only read_joint
assert_kernel_only read_meas
assert_kernel_only linear_meas
assert_kernel_only score_meas
assert_kernel_only shift_meas
assert_kernel_only score_read
assert_kernel_only read_shift
assert_kernel_only shift_bath
assert_kernel_only linear_law
assert_kernel_only experiment
end TetraStereo.Engine.RingSaddle.Vary
end
