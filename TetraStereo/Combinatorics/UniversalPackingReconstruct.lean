import TetraStereo.Combinatorics.UniversalPackingRepair
import TetraStereo.Combinatorics.UniversalPackingTrial
import TetraStereo.Combinatorics.UniversalPackingTrilateration

/-!
# Rational seeds for regular ordered graphs of squared distances

The corrected positions can be irrational. Regularity is required
at the real solution used to find the seed. A proposed seed must be
checked on its output, since far from a regular solution a step may fail.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

def correct (r : Step I) (p : I → V) : V :=
  match r.pins with
  | .one a u => mono u (p r.site) (p a)
  | .two a b u v => duo u v (p r.site) (p a) (p b)
  | .three a b c u v w => tri u v w (p r.site) (p a) (p b) (p c)

theorem correct_spec : Corrects (correct (I:=I)) := by
  rintro ⟨i,k⟩ p h g
  cases k with
  | one a r =>
    obtain ⟨e,c,b⟩ := mono_spec (x:=p i) (a:=p a) (r:=r) h g
    have t : ContinuousAt (fun q : I → V => (q i,q a)) p := by fun_prop
    exact ⟨e,c.comp (f:=fun q : I → V => (q i,q a)) t,t.eventually b⟩
  | two a b r s =>
    change ‖p i-p a‖^2 = (r:ℝ) ∧ ‖p i-p b‖^2 = (s:ℝ) at h
    obtain ⟨e,c,d⟩ := duo_spec h.1 h.2 g
    have t : ContinuousAt (fun q : I → V => (q i,q a,q b)) p := by fun_prop
    exact ⟨e,c.comp (f:=fun q : I → V => (q i,q a,q b)) t,t.eventually d⟩
  | three a b c r s t =>
    change ‖p i-p a‖^2 = (r:ℝ) ∧ ‖p i-p b‖^2 = (s:ℝ) ∧ ‖p i-p c‖^2 = (t:ℝ) at h
    obtain ⟨e,y,d⟩ := tri_spec h.1 h.2.1 h.2.2 g
    have z : ContinuousAt (fun q : I → V => (q i,q a,q b,q c)) p := by fun_prop
    exact ⟨e,y.comp (f:=fun q : I → V => (q i,q a,q b,q c)) z,z.eventually d⟩

variable [DecidableEq I] (rs : List (Step I))

def reconstruct (q : UniversalStereo.Coord I → ℚ) : I → V :=
  sweep correct rs (UniversalStereo.decode fun i => (q i : ℝ))

theorem reconstruct_dense (ord : Ordered rs) {p : I → V} (sol : Satisfies rs p)
    (reg : Regular rs p) {U : Set (I → V)} (o : IsOpen U) (m : p ∈ U) :
    ∃ z, Satisfies rs (reconstruct rs z) ∧ reconstruct rs z ∈ U :=
  rational_trial correct correct_spec ord sol reg o m

omit [DecidableEq I] in
theorem regular_open : IsOpen {p : I → V | Regular rs p} := by
  have each (r : Step I) : IsOpen {p : I → V | r.pins.Regular p (p r.site)} := by
    rcases r with ⟨i,h⟩
    cases h with
    | one a u => exact isOpen_ne_fun (continuous_apply i) (continuous_apply a)
    | two a b u v => exact isOpen_ne_fun (Tri.cp_continuous
        ((continuous_apply b).sub (continuous_apply a))
        ((continuous_apply i).sub (continuous_apply a))) continuous_const
    | three a b c u v w =>
      have f : Continuous (fun p : I → V => det (p i-p a) (p b-p a) (p c-p a)) := by
        simp_rw [← Hinge.normal_dot]
        have n : Continuous (fun p : I → V => cp (p b-p a) (p c-p a)) :=
          Tri.cp_continuous (by fun_prop) (by fun_prop)
        exact n.inner (by fun_prop)
      exact isOpen_ne_fun f continuous_const
  exact isOpen_iff_mem_nhds.mpr fun p hp => rs.finite_toSet.eventually_all.mpr
    fun r hr => (each r).mem_nhds (hp r hr)

theorem reconstruct_iff (ord : Ordered rs) {U : Set (I → V)} (o : IsOpen U) :
    (∃ p ∈ U, Satisfies rs p ∧ Regular rs p) ↔
    ∃ z, reconstruct rs z ∈ U ∧ Satisfies rs (reconstruct rs z) ∧ Regular rs (reconstruct rs z) := by
  constructor
  · rintro ⟨p,h,f,g⟩
    obtain ⟨z,v,a,b⟩ := reconstruct_dense rs ord f g (o.inter (regular_open rs)) ⟨h,g⟩
    exact ⟨z,a,v,b⟩
  rintro ⟨z,h,f,g⟩
  exact ⟨_,h,f,g⟩

assert_kernel_only correct_spec
assert_kernel_only reconstruct_dense
assert_kernel_only regular_open
assert_kernel_only reconstruct_iff
end
end TetraStereo.Combinatorics.Universal.Packing
