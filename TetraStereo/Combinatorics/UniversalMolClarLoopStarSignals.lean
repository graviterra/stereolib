import TetraStereo.Combinatorics.UniversalMolClarLoopStarBase

/-! # The universal part of the three-matching signal

All moments through weight two are constant for coincident columns.
Through weight three, only the imaginary coordinate can matter. At
arbitrary weight, subtracting two unit-phase readings isolates the
transition between P and Q−R.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {u v : ℂ}

def signal (P Q R : Perm I) (u : ℂ) (w : Quantum.Word (Sites I)) :=
  read (prep P Q R u) (matrix w)

theorem invariant (P Q R : Perm I) (u : ℂ) : Invariant (prep P Q R u) := by
  intro U hu
  have e (p : Perm I) (x : Bits I) :
      ∑ y, Bonds.bond p y * power (Sites I) U y x = Bonds.bond p x :=
    congrFun (rotation p hu) x
  funext x j
  change (∑ y, (normal P Q R * raw P Q R u y) * power (Sites I) U y x) =
    normal P Q R * raw P Q R u x
  simp only [raw,residual,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,e]

theorem normal_real (P Q R : Perm I) : conj (normal P Q R) = normal P Q R := by simp [normal]

omit [DecidableEq I] in
theorem raw_real (P Q R : Perm I) (u : ℂ) (x : Bits I) :
    conj (raw P Q R u x) = raw P Q R (conj u) x := by
  simp only [raw,residual,map_add,map_mul,map_sub,bond_real]

theorem symmetry (P Q R : Perm I) (h : u.im = v.im) :
    symmetricDifference (prep P Q R u) (prep P Q R v) := by
  have e : conj u = conj v + (u-v) := by apply Complex.ext <;> simp [h]
  intro x y
  simp only [prep,gram,scale,vector,Fintype.sum_unique,map_mul,raw_real,e]
  simp only [raw]
  ring

theorem Coincident.two (h : Coincident P Q R) (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (small : Quantum.weight w ≤ 2) :
    signal P Q R u w = signal P Q R v w :=
  even_readings (invariant P Q R _) (invariant P Q R _) (h.same_z hu hv)
    (le_trans small (by decide)) (.inl small)

theorem Coincident.real_three (h : Coincident P Q R)
    (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word (Sites I)} (small : Quantum.weight w ≤ 3) (real : ∀ j, w j ≠ Y) :
    signal P Q R u w = signal P Q R v w :=
  even_readings (invariant P Q R _) (invariant P Q R _) (h.same_z hu hv) small (.inr real)

theorem Coincident.three (h : Coincident P Q R) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (same : u.im = v.im) {w : Quantum.Word (Sites I)} (small : Quantum.weight w ≤ 3) :
    signal P Q R u w = signal P Q R v w :=
  three_readings (invariant P Q R _) (invariant P Q R _) (h.same_z hu hv) (symmetry P Q R same) small

theorem real_conj (P Q R : Perm I) (u : ℂ) {w : Quantum.Word (Sites I)} (real : ∀ j, w j ≠ Y) :
    signal P Q R u w = signal P Q R (conj u) w := by
  have k : occurs Y w = 0 := by simp [occurs,real]
  have h : conj (signal P Q R u w) = signal P Q R u w :=
    Complex.conj_eq_iff_re.mpr (moments (prep P Q R u) w)
  rw [← h,signal,signal,prep,prep,read_scale,read_scale,read_vector,read_vector]
  simp only [form,map_sum,map_mul,Complex.conj_ofReal,raw_real,matrix_conj,k,pow_zero,one_mul]

def cross (P Q R : Perm I) (w : Quantum.Word (Sites I)) :=
  form (Bonds.bond P) (residual Q R) (matrix w)

theorem cross_sub (P Q R : Perm I) (w : Quantum.Word (Sites I)) : cross P Q R w =
    form (Bonds.bond P) (Bonds.bond Q) (matrix w) -
      form (Bonds.bond P) (Bonds.bond R) (matrix w) := by
  simp only [cross,form,residual,mul_sub,sub_mul,sum_sub_distrib]

theorem signal_eq (P Q R : Perm I) (hu : u * conj u = 1) (w : Quantum.Word (Sites I)) :
    signal P Q R u w = (mass P Q R : ℂ)⁻¹ *
      (form (Bonds.bond P) (Bonds.bond P) (matrix w) +
      u * cross P Q R w + conj u * conj (cross P Q R w) +
      form (residual Q R) (residual Q R) (matrix w)) := by
  rw [signal,prep,read_scale,normal_sq,Complex.ofReal_inv,read_vector]
  unfold raw cross
  rw [Circle.superpose,mul_comm (conj u) u,hu,one_mul,
    Circle.form_reverse w (Bonds.bond P) (residual Q R)]

theorem signal_sub (P Q R : Perm I) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (w : Quantum.Word (Sites I)) :
    signal P Q R u w - signal P Q R v w =
      ((u-v) * cross P Q R w + conj ((u-v) * cross P Q R w)) / (mass P Q R : ℂ) := by
  rw [signal_eq P Q R hu,signal_eq P Q R hv,map_mul,map_sub]
  ring

assert_kernel_only Coincident.two
assert_kernel_only Coincident.three
assert_kernel_only real_conj
assert_kernel_only signal_sub
end
end TetraStereo.Clar.Star
