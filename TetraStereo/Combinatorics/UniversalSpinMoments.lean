import TetraStereo.Combinatorics.UniversalSpinAnnihilator
import TetraStereo.Combinatorics.UniversalSpinCriterion
import TetraStereo.Combinatorics.UniversalSpinCycles

/-!
# Recover an energy and its symmetry using only moments

The Hankel system uses untwisted orders 0 through 2d-1. Every admissible
polynomial works, even when the energy is a multiple root. For site
permutation Hamiltonians all input moments have a cycle formula.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Polynomial Module Module.End LinearMap

/-- This condition involves only scalars. At fixed E the residual equations
are homogeneous linear equations for the coefficients of q. -/
def Admits (d : ℕ) (m : ℕ → ℂ) (E : ℂ) (q : ℂ[X]) : Prop :=
  q.natDegree < d ∧ q.eval E ≠ 0 ∧ residual m q 0 ≠ 0 ∧
    ∀ i < d, residual m q (i+1) = E * residual m q i

def moments {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (H : Module.End ℂ V) (n : ℕ) : ℂ := trace ℂ V (H ^ n)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (H : Module.End ℂ V)

theorem residual_eq (h : H.IsSymmetric) (E : ℂ) (q : ℂ[X]) :
    (∀ i < finrank ℂ V, residual (moments H) q (i+1) = E * residual (moments H) q i) ↔
      H * aeval H q = E • aeval H q := by
  constructor
  · intro hh
    have hz : aeval H ((X - C E) * q) = 0 := by
      apply moment_annihilator H h
      intro i hi
      have he := hh i hi
      unfold moments at he
      rw [residual_trace, residual_trace, pow_succ, mul_assoc] at he
      rw [map_mul (aeval (R := ℂ) H), map_sub (aeval (R := ℂ) H), aeval_X, aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul,
        he, sub_self]
    rw [map_mul (aeval (R := ℂ) H), map_sub (aeval (R := ℂ) H), aeval_X, aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, sub_eq_zero] at hz
    exact hz
  · intro eq i _
    unfold moments
    rw [residual_trace, residual_trace, pow_succ, mul_assoc, eq, mul_smul_comm, map_smul, smul_eq_mul]

theorem select_eq (h : H.IsSymmetric) {E : ℂ} {q : ℂ[X]}
    (eq : H * aeval H q = E • aeval H q) :
    aeval H q = q.eval E • projector H E := by
  have enters (x : V) : aeval H q x ∈ eigenspace H E :=
    mem_eigenspace_iff.mpr (LinearMap.congr_fun eq x)
  have cp : Commute (projector H E) (aeval H q) := by
    rw [aeval_eq_sum_range]
    apply Commute.sum_right
    intro i _
    exact ((commutes H E H (Commute.refl H)).pow_right i).smul_right _
  ext x
  change aeval H q x = q.eval E • projector H E x
  calc
    _ = (projector H E * aeval H q) x := (projector_on H E (enters x)).symm
    _ = aeval H q (projector H E x) := by rw [cp.eq, Module.End.mul_apply]
    _ = _ := by
      by_cases hz : projector H E x = 0
      · simp [hz]
      exact aeval_apply_of_hasEigenvector (show H.HasEigenvector E (projector H E x)
        from ⟨projector_into H E h x,hz⟩)

theorem select_trace (h : H.IsSymmetric) {E : ℂ} {q : ℂ[X]}
    (eq : H * aeval H q = E • aeval H q) :
    residual (moments H) q 0 = q.eval E * (finrank ℂ (eigenspace H E) : ℂ) := by
  have hr := reading_restrict H E h 1 (Commute.one_right H)
  have id : (1 : Module.End ℂ V).restrict
      (preserves H E 1 (Commute.one_right H)) = 1 := rfl
  rw [reading_trace, one_mul, id, trace_one] at hr
  unfold moments
  rw [residual_trace, pow_zero, one_mul, select_eq H h eq, map_smul, hr, smul_eq_mul]

theorem admits_iff (h : H.IsSymmetric) (E : ℂ) :
    (∃ q, Admits (finrank ℂ V) (moments H) E q) ↔ H.HasEigenvalue E := by
  constructor
  · rintro ⟨q,_,_,nonzero,test⟩
    rw [select_trace H h ((residual_eq H h E q).mp test)] at nonzero
    intro emp
    change eigenspace H E = ⊥ at emp
    rw [emp] at nonzero
    simp at nonzero
  intro ev
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp ev
  have pos : 0 < finrank ℂ (eigenspace H E) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ev)
  have eq : H * aeval H (strip H E) = E • aeval H (strip H E) := by
    have eqp : H * projector H E = E • projector H E :=
      LinearMap.ext fun v => mem_eigenspace_iff.mp (projector_into H E h v)
    rw [projector, mul_smul_comm, smul_comm E] at eqp
    exact smul_right_injective _ (inv_ne_zero (strip_at H E)) eqp
  refine ⟨strip H E,strip_degree_lt H ⟨hx,nx⟩,strip_at H E,?_,(residual_eq H h E _).mpr eq⟩
  rw [select_trace H h eq]
  exact mul_ne_zero (strip_at H E) (Nat.cast_ne_zero.mpr pos.ne')

def filtered (m : ℕ → ℂ) (E : ℂ) (q : ℂ[X]) : ℂ :=
  (q.eval E)⁻¹ * residual m q 0

theorem filtered_eq (h : H.IsSymmetric) {E : ℂ} {q : ℂ[X]}
    (ha : Admits (finrank ℂ V) (moments H) E q) (T : Module.End ℂ V) :
    filtered (fun i => trace ℂ V (T * H ^ i)) E q = reading H E T := by
  have hq := select_eq H h ((residual_eq H h E q).mp ha.2.2.2)
  have e : residual (fun i => trace ℂ V (T * H ^ i)) q 0 = trace ℂ V (T * aeval H q) := by
    rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
    simp only [residual, zero_add, mul_smul_comm, map_smul, smul_eq_mul]
  rw [filtered, e, hq, mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel_left₀ ha.2.1,
    reading_trace]

def Lowest (d : ℕ) (m : ℕ → ℂ) (E : ℂ) : Prop :=
  E.im = 0 ∧ (∃ q, Admits d m E q) ∧ ∀ r : ℂ, (∃ q, Admits d m r q) → E.re ≤ r.re

theorem lowest_iff (h : H.IsSymmetric) (E : ℂ) :
    Lowest (finrank ℂ V) (moments H) E ↔ Bottom H E := by
  simp only [Lowest, Bottom, admits_iff H h]

assert_kernel_only admits_iff
assert_kernel_only lowest_iff
assert_kernel_only filtered_eq

open Equiv
variable {I D L : Type} [Fintype I] [Fintype D] [Fintype L]
  (B : Basis (I → D) ℂ V) (ρ : Perm I →* Module.End ℂ V)
  (act : ∀ g x, ρ g (B x) = B (x ∘ (g⁻¹ : Perm I)))
  (w : L → ℂ) (p : L → Perm I)
  (sum : H = ∑ j, w j • ρ (p j))

include B ρ act sum in
theorem untwisted :
    (fun n => cycleMoment (Fintype.card D) w p n 1) = moments H := by
  funext n
  rw [← twisted_moment B ρ act w p H sum, map_one, one_mul]
  rfl

include B ρ act sum in
/-- Purely scalar cycle-count criterion for the lowest energy. -/
theorem cycle_bottom_iff (h : H.IsSymmetric) (E : ℂ) :
    Lowest (finrank ℂ V) (fun n => cycleMoment (Fintype.card D) w p n 1) E ↔
      Bottom H E := by
  rw [untwisted H B ρ act w p sum, lowest_iff H h]

include B ρ act sum in
/-- Once the untwisted test has accepted a polynomial, every symmetry
character is obtained with the very same polynomial and a twisted start. -/
theorem cycle_character (h : H.IsSymmetric) {E : ℂ} {q : ℂ[X]}
    (test : Admits (finrank ℂ V) (fun n => cycleMoment (Fintype.card D) w p n 1) E q)
    (g : Perm I) (hg : Commute H (ρ g)) :
    filtered (fun i => cycleMoment (Fintype.card D) w p i g) E q =
      trace ℂ (eigenspace H E) ((ρ g).restrict (preserves H E _ hg)) := by
  rw [untwisted H B ρ act w p sum] at test
  rw [← reading_restrict H E h (ρ g) hg, ← filtered_eq H h test]
  simp only [twisted_moment B ρ act w p H sum]

assert_kernel_only cycle_character
assert_kernel_only cycle_bottom_iff

end TetraStereo.Combinatorics.SpinReturn
