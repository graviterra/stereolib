import TetraStereo.Combinatorics.UniversalMolClarPhysicalSlice
import TetraStereo.Combinatorics.UniversalMolClarSpectralFactor

/-! # Joint POVMs on the pair

An arbitrary finite POVM has total absolute off-diagonal entry
at most one. Thus no joint measurement, even one tailored to
the spectator result, can exceed the magnitude of the surviving
two-word coherence difference in total variation. Under real
effects only its real part contributes.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Inertia
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section

variable {T : Type*} [Fintype T] {M : T → PairOp}

def POVM (M : T → PairOp) :=
  (∀ t, (Matrix.of (M t)).PosSemidef) ∧ ∑ t, M t = eye

def RealEffects (M : T → PairOp) := ∀ t p q, conj (M t p q) = M t p q

theorem POVM.flip (k : POVM M) (t : T) (p q : Two) : conj (M t p q) = M t q p :=
  congrArg (fun A : Matrix Two Two ℂ => A q p) (k.1 t).isHermitian

theorem entry_bound (N : PairOp) (h : (Matrix.of N).PosSemidef) (p q : Two) :
    ‖N p q‖ ≤ ((N p p).re + (N q q).re) / 2 := by
  obtain ⟨A,k⟩ := Spectral.positive_factor h
  have e (x y : Two) : N x y = gram A y x :=
    congrArg (fun W : Matrix Two Two ℂ => W x y) k
  simp only [e,gram,Complex.re_sum,←sum_add_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun t _ => ?_
  rw [norm_mul,RCLike.norm_conj,←Complex.normSq_eq_conj_mul_self,
    ←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖A q t‖ - ‖A p t‖)]

theorem POVM.entries (k : POVM M) (p q : Two) : ∑ t, ‖M t p q‖ ≤ 1 := by
  refine (sum_le_sum (s := univ) (fun t _ => entry_bound (M t) (k.1 t) p q)).trans ?_
  have d (x : Two) : ∑ t, M t x x = 1 := by
    simpa only [sum_apply,eye,if_true] using congrFun (congrFun k.2 x) x
  rw [←sum_div,sum_add_distrib,←Complex.re_sum,←Complex.re_sum,d,d]
  norm_num

variable {I : Type*} [DecidableEq I] [Fintype I] {i j : Sites I}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def distance (A : Ens (Bits I) r) (B : Ens (Bits I) s)
    (i j : Sites I) (z : Bits I) (M : T → PairOp) :=
  (∑ t, ‖contrast A B (slice i j z (M t))‖) / 2

theorem distance_le (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (k : POVM M) :
    distance A B i j z M ≤ ‖shift A B i j z‖ := by
  rw [distance,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ t, (‖shift A B i j z‖ * 2) * ‖M t (false,true) (true,false)‖ := by
      refine sum_le_sum fun t _ => ?_
      rw [read_pair h z a b e,←k.flip t (false,true)]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_of_le_one_right (by positivity) (k.entries _ _)

theorem real_distance_le (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (k : POVM M) (f : RealEffects M) :
    distance A B i j z M ≤ ‖shift A B i j z + conj (shift A B i j z)‖ / 2 := by
  simp only [distance,read_pair h z a b e,
    show ∀ t, M t (true,false) (false,true) = M t (false,true) (true,false)
      from fun t => (k.flip t _ _).symm.trans (f t _ _),←add_mul,norm_mul,←mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (k.entries _ _))
    (by norm_num)

assert_kernel_only entry_bound
assert_kernel_only POVM.entries
assert_kernel_only distance_le
assert_kernel_only real_distance_le
end
end TetraStereo.Clar.Physical.Probe
