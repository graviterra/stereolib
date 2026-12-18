import TetraStereo.Combinatorics.UniversalMolClarMirrorDistinct

/-! # No two local projective settings identify every target against unrestricted states -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
open Product
variable {I : Type*}
abbrev Setting (I : Type*) := Bits I → Row (Sites I)

def axes (W : Setting I) (i : Sites I) : Obs Bool :=
  fun x s => W (fun _ => s) i x

theorem local_axes {W : Setting I} (h : Basis W) (i : Sites I) : Unitary (axes W i) := by
  apply reverse
  funext s t
  simp only [compose,lift,star,axes,h.2,eye]
  split <;> simp_all

variable [Fintype I] {W T : Setting I} {r s : ℕ}
def analyse (W : Setting I) := tens (axes W)
def Agrees (W : Setting I) (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ z, Quantum.read A (effect (W z)) = Quantum.read B (effect (W z))

theorem amplitude (h : Basis W) (f : Bits I → ℂ) (z : Bits I) :
    lift (analyse W) f z = dot (W z) f := by
  unfold analyse lift dot
  apply sum_congr rfl
  intro x _
  rw [mul_comm]
  exact congrArg (· * f x) (prod_congr rfl (fun i _ => congrFun (h.1 z i).symm _))

theorem same_probabilities (h : Basis W) {f g : Bits I → ℂ}
    (m : Same (lift (analyse W) f) (lift (analyse W) g)) :
    Agrees W (vector f) (vector g) := by
  intro z
  rw [read_vector,read_vector,form_effect,form_effect,←amplitude h,←amplitude h]
  exact m _

theorem two (h : Basis W) (q : Basis T) (f g : Bits I → ℂ)
    (ng : g ≠ 0) (ne : ∀ t : ℂ, f + t • g ≠ 0) :
    ∃ x y, energy (vector x) = 1 ∧ energy (vector y) = 1 ∧
      gram (vector x) ≠ gram (vector y) ∧ form y x eye = 0 ∧
      Agrees W (vector x) (vector y) ∧ Agrees T (vector x) (vector y) ∧
      ∃ a b : ℂ, x = a • f + b • g := by
  obtain ⟨k,e⟩ := common (local_axes h) (local_axes q)
  obtain ⟨x,y,⟨p,r,d,o,w,t⟩,l⟩ := pair (tensor _ (local_axes h)) e ng ne
  exact ⟨x,y,p,r,d,o,same_probabilities h w,same_probabilities q t,l⟩

assert_kernel_only local_axes
assert_kernel_only same_probabilities
assert_kernel_only two
end
end TetraStereo.Clar.Mirror
