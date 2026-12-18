import TetraStereo.Combinatorics.UniversalMolClarSpectralRange

/-! # Partial traces of standard density matrices

The omitted row and column indices coincide, while their common
value is summed over. The two supplied addresses are read only
on the retained sites. Both ring spins and fixed singlet spins
are counted.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J D U : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [DecidableEq U] {i j k : ℕ}

def marginal (M : PhysicalOp J D) (S : Mask J Ring.Site) (T : Mask D Bool) : PhysicalOp J D :=
  Matrix.of fun x y => ∑ a, ∑ b,
    if agreesOff S x.1 y.1 a.1 b.1 ∧ agreesOff T x.2 y.2 a.2 b.2 then M a b else 0

def SameMarginals (t : ℕ) (M N : PhysicalOp J D) :=
  ∀ S T, size S + size T ≤ t → marginal M S T = marginal N S T

omit [Fintype J] [DecidableEq J] in
theorem off_swap (S : Mask J U) (x y a b : Blocks J U) :
    agreesOff S x y a b ↔ agreesOff S y x b a := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  by_cases h : v ∈ S j <;> simp only [h,if_false,if_true,and_comm,eq_comm]

theorem marginal_density (A : Ens (Lab J D) i) (S : Mask J Ring.Site) (T : Mask D Bool)
    (x y : Lab J D) : marginal (density A) S T x y = reduced A S T y x := by
  rw [marginal,Matrix.of_apply,reduced,Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [density_apply,off_swap S,off_swap T]

theorem marginals_iff (t : ℕ) (A : Ens (Lab J D) i) (B : Ens (Lab J D) j) :
    SameMarginals t (density A) (density B) ↔ Marginals t A B := by
  constructor
  · intro h S T l
    funext x y
    rw [← marginal_density,← marginal_density,h S T l]
  intro h S T l
  ext x y
  rw [marginal_density,marginal_density,h S T l]

theorem physical_iff {P : PhysicalOp (Fin k) D → Prop} {Q : ∀ {i}, Ens (Lab (Fin k) D) i → Prop}
    (t : ℕ) (e : ∀ {i} (A : Ens (Lab (Fin k) D) i), P (density A) ↔ Q A) :
    Determines P (SameMarginals t) ↔ Quantum.Determines D k t Q :=
  determines_iff e (marginals_iff t)

theorem no_leakage {M N : PhysicalOp (Fin k) D} (m : M.PosSemidef) (n : N.PosSemidef)
    (s : Supported M) (e : SameMarginals 2 M N) : Supported N := by
  obtain ⟨A,a⟩ := positive_factor m
  obtain ⟨B,b⟩ := positive_factor n
  rw [a,supported_iff] at s
  rw [a,b,marginals_iff,partial_trace] at e
  obtain ⟨j,X,x⟩ := s
  have g : Physical 2 (prepare D X) B := by
    intro w u l
    rw [read,← x]
    exact e w u l
  obtain ⟨Y,y⟩ := full_capture le_rfl g
  rw [b,supported_iff]
  exact ⟨_,Y,by rw [y]⟩

assert_kernel_only marginal_density
assert_kernel_only marginals_iff
assert_kernel_only physical_iff
assert_kernel_only no_leakage
end
end TetraStereo.Clar.Quantum.Spectral
