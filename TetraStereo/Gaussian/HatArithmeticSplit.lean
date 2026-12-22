import TetraStereo.Gaussian.HatArithmeticFrame
import TetraStereo.Gaussian.HatArithmeticUnary
import TetraStereo.Gaussian.HatArithmeticSpherical

/-!
# Graviterra — cyclic coordinates over the arithmetic center

For each vector take the intersection of the kernels of all central
scalars that kill it. This arithmetic label is the image of a single
scalar. Self-injectivity supplies a dual functional with that scalar
as value. A full-support vector admits value one.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

def cyclic (x : Space S) : Set (Space S) :=
  {y | ∀ a : Center S, a.val x = 0 → a.val y = 0}

include d hn

theorem cyclic_single (x : Space S) : Hat.Single (cyclic x) := by
  let K := {a : Center S // a.val x = 0}
  choose P hP using fun a : K => (scalar_data d hn a.val).2.1
  obtain ⟨L,hL,_⟩ := un_all P
  refine ⟨L,?_⟩
  rw [hL]
  ext y
  exact ⟨fun hy a ha => (hP ⟨a,ha⟩).subset (hy _),
    fun hy a => (hP a).symm.subset (hy a.val a.property)⟩

theorem cyclic_image (x : Space S) : ∃ a : Center S, cyclic x = range a.val := by
  apply (unary d hn (cyclic_single d hn x)).2.mp
  letI := action S
  intro T y hy a ha
  exact kernel_invariant a T y (hy a ha)

theorem scalar_tests : Tests (Center S) (Center S) :=
  (valuation d hn).scalar_tests (detect d hn) (full_interval d hn) (Sequences.balls d hn)

theorem split_vector (x : Space S) :
    letI := action S
    ∃ (a : Center S) (u : Space S) (l : Space S →ₗ[Center S] Center S),
      x = a • u ∧ l x = a := by
  letI := action S
  obtain ⟨a,ha⟩ := cyclic_image d hn x
  obtain ⟨u,hu⟩ := ha.subset (show x ∈ cyclic x from fun _ h => h)
  have he (c : Center S) (hc : c • x = 0) : c*a = 0 := by
    apply center_ext S
    intro y
    have hy : a.val y ∈ cyclic x := ha.symm.subset ⟨y,rfl⟩
    exact hy c hc
  obtain ⟨l,hl⟩ := (scalar_tests d hn).dual x a he
  exact ⟨a,u,l,hu.symm,hl⟩

def splitting :
    letI := action S
    Split (Center S) (Space S) := by
  letI := action S
  exact ⟨(valuation d hn).v,detect d hn,split_vector d hn⟩

theorem free_vector :
    letI := action S
    ∃ (u : Space S) (l : Space S →ₗ[Center S] Center S), l u = 1 := by
  letI := action S
  obtain ⟨x,_,hx⟩ := generated (⊤ : Label S Unit)
  refine ⟨x (),(scalar_tests d hn).dual (x ()) 1 ?_⟩
  intro a ha
  obtain ⟨P,hP⟩ := (scalar_data d hn a).2.1
  have h : x () ∈ un P := hP.symm.subset ha
  have he : x ∈ hat P := by
    have ht : (fun _ : Unit => x ()) = x := by funext i; cases i; rfl
    exact ht ▸ (show (fun _ : Unit => x ()) ∈ hat P from h)
  have ht := hx P he
  rw [hat_top] at ht
  rw [mul_one]
  apply center_ext S
  intro y
  exact hP.subset (show y ∈ un P from ht (mem_univ _))

#print axioms cyclic_single
#print axioms cyclic_image
#print axioms split_vector
#print axioms splitting
#print axioms free_vector

end Graviterra.Hat.Arithmetic.Vectors
