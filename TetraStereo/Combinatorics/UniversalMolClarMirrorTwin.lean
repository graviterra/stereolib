import TetraStereo.Combinatorics.UniversalMolClarMirrorPhases

/-! # A pure competitor with identical distributions in two product bases -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H : Type*} {k : H → ℂ} {D U V : Obs H}

def reflect (k f : H → ℂ) (x : H) := k x * conj (f x)
def Same (f g : H → ℂ) := ∀ x, conj (f x) * f x = conj (g x) * g x

theorem Compatible.same (h : Compatible D k) (f : H → ℂ) : Same f (reflect k f) := by
  intro x
  simp only [reflect,map_mul,starRingEnd_self_apply]
  rw [mul_mul_mul_comm,h.unit,one_mul,mul_comm]

variable [Fintype H]

theorem Compatible.then_same (h : Compatible D k) (f : H → ℂ) :
    Same (lift D f) (lift D (reflect k f)) := by
  intro x
  simp only [lift,reflect,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination -(f j * conj (f i)) * h.exchange j i x

def twin (U : Obs H) (k f : H → ℂ) := lift (adj U) (reflect k (lift U f))

theorem Unitary.first (h : Unitary U) (k f : H → ℂ) :
    lift U (twin U k f) = reflect k (lift U f) := by rw [twin,lift_twice,h.rev,lift_eye]

theorem Compatible.tables (h : Compatible (compose (adj U) V) k) (u : Unitary U)
    (f : H → ℂ) : Same (lift U f) (lift U (twin U k f)) ∧
      Same (lift V f) (lift V (twin U k f)) := by
  rw [u.first]
  refine ⟨h.same _,?_⟩
  have q := h.then_same (lift U f)
  rwa [←lift_twice,←lift_twice,u.restore] at q

theorem Unitary.total (h : Unitary U) (f : H → ℂ) :
    read (vector f) eye = ∑ x, conj (lift U f x) * lift U f x := by
  have e := compress U (vector f) eye
  have r : encode U (vector f) = vector (lift U f) := rfl
  rw [r,read_vector,form_eye,h.orthogonal.2,Quantum.read,pair_scaled,one_mul] at e
  exact e.symm

theorem Same.mass {f g : H → ℂ} (u : Unitary U) (e : Same (lift U f) (lift U g)) :
    read (vector f) eye = read (vector g) eye := by
  rw [u.total,u.total]
  exact sum_congr rfl fun x _ => e x

assert_kernel_only Compatible.then_same
assert_kernel_only Compatible.tables
assert_kernel_only Same.mass
end
end TetraStereo.Clar.Mirror
