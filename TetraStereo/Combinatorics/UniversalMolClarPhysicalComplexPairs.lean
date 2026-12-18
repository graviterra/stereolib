import TetraStereo.Combinatorics.UniversalMolClarPhysicalRealPairs

/-! # Sharp conditional optimum for arbitrary complex pair measurements

At a fixed spectator result z the phase is chosen to align the
remaining 01,10 matrix element with the real axis. This exhibits
an optimum separately for each binary comparison. The choice
need not be universal across competing pairs of states.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

def align (d : ℂ) := if d = 0 then 1 else conj d / (‖d‖ : ℂ)

theorem align_unit (d : ℂ) : conj (align d) * align d = 1 := by
  by_cases k : d = 0
  · simp [align,k]
  have p : (‖d‖ : ℂ) ≠ 0 := by simp [k]
  rw [align,if_neg k,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal,div_mul_div_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,div_self (mul_ne_zero p p)]

theorem aligned (d : ℂ) : d * align d = ‖d‖ := by
  by_cases k : d = 0
  · simp [k]
  have p : (‖d‖ : ℂ) ≠ 0 := by simp [k]
  rw [align,if_neg k,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ p]

variable {I : Type*} [DecidableEq I] [Fintype I] {i j : Sites I}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}
  {T : Type*} [Fintype T] {M : Labels i j → T → PairOp}

def tuned (A : Ens (Bits I) r) (B : Ens (Bits I) s)
    (i j : Sites I) (z : Labels i j) :=
  equator (align (shift A B i j z.val))

omit [Fintype I] in
theorem tuned_valid (A : Ens (Bits I) r) (B : Ens (Bits I) s)
    (i j : Sites I) (z : Labels i j) :
    POVM (tuned A B i j z) := equator_povm (align_unit _)

theorem optimum (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) :
    total A B (tuned A B i j) = ∑ z : Labels i j, ‖shift A B i j z.val‖ := by
  rw [total_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [tuned,equator_distance h z.val a b e (align_unit _),aligned,
    Complex.conj_ofReal,←two_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_norm]
  ring

theorem best (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (k : ∀ z, POVM (M z)) :
    total A B M ≤ total A B (tuned A B i j) := by
  rw [optimum h a b e,total_eq]
  exact sum_le_sum fun z _ => distance_le h z.val a b e (k z)

theorem ordinary_eq (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) :
    variation A B (xmask i j) = ∑ z : Labels i j, |(shift A B i j z.val).re| := by
  rw [←direct_total h,total_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [direct,direct_distance h z.val a b e,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs]
  ring

assert_kernel_only tuned_valid
assert_kernel_only optimum
assert_kernel_only best
assert_kernel_only ordinary_eq
end
end TetraStereo.Clar.Physical.Probe
