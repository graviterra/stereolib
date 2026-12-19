import TetraStereo.Combinatorics.UniversalSpinPositivePoly
import TetraStereo.Combinatorics.UniversalSpinShift

/-!
# A positive filter certifies the ground energy

Use T = E I - H. A normalized polynomial with nonnegative coefficients
cannot vanish at a positive eigenvalue of T. Conversely, at a true
minimum one factor per strictly higher eigenvector always suffices.
The trace mass test rules out a proposed E strictly below the spectrum.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Polynomial Module Module.End LinearMap

def lift (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

theorem lift_eval (p : ℝ[X]) (x : ℝ) : (lift p).eval (x : ℂ) = Complex.ofReal (p.eval x) :=
  eval_map_apply (f := Complex.ofRealHom) (p := p) x

theorem lift_zero {p : ℝ[X]} (h0 : p.coeff 0 = 1) : (lift p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, lift, coeff_map, h0, map_one]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (T : Module.End ℂ V)

def Selects (p : ℝ[X]) : Prop :=
  p.natDegree < finrank ℂ V ∧ p.coeff 0 = 1 ∧ (∀ j, 0 ≤ p.coeff j) ∧
    Admits (finrank ℂ V) (moments T) 0 (lift p)

theorem top_of_selects (ht : T.IsSymmetric) {p : ℝ[X]} (hp : Selects T p) :
    T.HasEigenvalue 0 ∧ ∀ z : ℂ, T.HasEigenvalue z → z.re ≤ 0 := by
  obtain ⟨_, h0, pos, cert⟩ := hp
  refine ⟨(admits_iff T ht 0).mp ⟨_, cert⟩, ?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := ht.exists_eigenvalues_eq rfl hz
  by_contra! h
  have nz : (lift p).eval (ht.eigenvalues rfl i : ℂ) ≠ 0 := by
    rw [lift_eval]
    exact Complex.ofReal_ne_zero.mpr (positive p h0 pos h).ne'
  have eq := (residual_eq T ht 0 _).mp cert.2.2.2
  have ev := ht.hasEigenvector_eigenvectorBasis rfl i
  have arg := LinearMap.congr_fun eq (ht.eigenvectorBasis rfl i)
  rw [Module.End.mul_apply, aeval_apply_of_hasEigenvector ev, map_smul,
    mem_eigenspace_iff.mp ev.1, zero_smul, zero_apply] at arg
  exact (smul_ne_zero nz (smul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') ev.2)) arg

theorem selects_of_top (ht : T.IsSymmetric) (hz : T.HasEigenvalue 0)
    (hn : ∀ z : ℂ, T.HasEigenvalue z → z.re ≤ 0) : ∃ p, Selects T p := by
  obtain ⟨k,hk⟩ := ht.exists_eigenvalues_eq rfl hz
  obtain ⟨p,deg,h0,pos,roots⟩ := build (ht.eigenvalues rfl)
    (fun i => hn _ (ht.hasEigenvalue_eigenvalues rfl i))
    ⟨k, Complex.ofReal_eq_zero.mp hk⟩
  have eq : T * aeval T (lift p) = (0 : ℂ) • aeval T (lift p) := by
    rw [zero_smul]
    apply (ht.eigenvectorBasis rfl).toBasis.ext
    intro i
    have ev := ht.hasEigenvector_eigenvectorBasis rfl i
    change T (aeval T (lift p) (ht.eigenvectorBasis rfl i)) = 0
    rw [aeval_apply_of_hasEigenvector ev, map_smul, mem_eigenspace_iff.mp ev.1]
    change (lift p).eval (Complex.ofReal (ht.eigenvalues rfl i)) •
      (Complex.ofReal (ht.eigenvalues rfl i) • ht.eigenvectorBasis rfl i) = 0
    rw [lift_eval]
    by_cases h : ht.eigenvalues rfl i = 0
    · rw [h,Complex.ofReal_zero,zero_smul,smul_zero]
    · rw [roots i h,Complex.ofReal_zero,zero_smul]
  refine ⟨p,deg,h0,pos,lt_of_le_of_lt natDegree_map_le deg,
    (lift_zero h0).trans_ne one_ne_zero, ?_, (residual_eq T ht 0 _).mpr eq⟩
  have dim : 0 < finrank ℂ (eigenspace T 0) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hz)
  rw [select_trace T ht eq, lift_zero h0, one_mul]
  exact Nat.cast_ne_zero.mpr dim.ne'

theorem positive_iff (H : Module.End ℂ V) (h : H.IsSymmetric) (E : ℝ) :
    (∃ p, Selects (shift H E) p) ↔ Bottom H (E : ℂ) := by
  rw [shift_iff]
  exact ⟨fun ⟨_,hp⟩ => top_of_selects _ (shift_symm H E h) hp,
    fun ⟨hz,hn⟩ => selects_of_top _ (shift_symm H E h) hz hn⟩

assert_kernel_only top_of_selects
assert_kernel_only selects_of_top
assert_kernel_only positive_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
