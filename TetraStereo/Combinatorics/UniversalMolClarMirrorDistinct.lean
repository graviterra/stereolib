import TetraStereo.Combinatorics.UniversalMolClarMirrorIsotropic

/-! # Orthogonal normalized output witnesses -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H : Type*} [Fintype H] {f g : H → ℂ} {k : H → ℂ} {U V : Obs H}

theorem different (nf : f ≠ 0) (orth : form g f eye = 0) :
    gram (vector f) ≠ gram (vector g) := by
  intro eq
  obtain ⟨i,ne⟩ := Function.ne_iff.mp nf
  change f i ≠ 0 at ne
  have h : form f f eye * f i = form g f eye * g i := by
    rw [form_eye,form_eye,sum_mul,sum_mul]
    apply sum_congr rfl
    intro j _
    have e := congrFun (congrFun eq j) i
    simp [gram,vector] at e
    linear_combination f j * e
  rw [orth,zero_mul,←read_vector,read_energy] at h
  have n := energy_zero (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ne))
  have e := congrFun (congrFun n i) i
  simp [gram,vector,ne] at e

theorem scale_same (a : ℂ) (h : Same (lift U f) (lift U g)) :
    Same (lift U (a • f)) (lift U (a • g)) := by
  intro x
  have l (t : H → ℂ) : lift U (a • t) x = a * lift U t x := by simp [lift,mul_sum,mul_assoc]
  rw [l,l,map_mul,map_mul,mul_mul_mul_comm,h,mul_mul_mul_comm]

def Ambiguous (U V : Obs H) (x y : H → ℂ) :=
  energy (vector x) = 1 ∧ energy (vector y) = 1 ∧ gram (vector x) ≠ gram (vector y) ∧
  form y x eye = 0 ∧ Same (lift U x) (lift U y) ∧ Same (lift V x) (lift V y)

theorem normalize (u : Unitary U) (nf : f ≠ 0) (orth : form g f eye = 0)
    (e : Same (lift U f) (lift U g)) (l : Same (lift V f) (lift V g)) :
    ∃ a : ℂ, Ambiguous U V (a • f) (a • g) := by
  obtain ⟨a,_,ef,eg,d⟩ := normalize_two _ _ (e.mass u) (different nf orth)
  rw [read_energy] at ef eg
  refine ⟨a,Complex.ofReal_injective (ef.trans Complex.ofReal_one.symm),
    Complex.ofReal_injective (eg.trans Complex.ofReal_one.symm),d,?_,scale_same a e,scale_same a l⟩
  rw [form_eye] at orth ⊢
  rw [←mul_zero (conj a * a),←orth,mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_mul_mul_comm]

theorem pair (u : Unitary U) (m : Compatible (compose (adj U) V) k)
    (ng : g ≠ 0) (ne : ∀ t : ℂ, f + t • g ≠ 0) :
    ∃ x y, Ambiguous U V x y ∧ ∃ a b : ℂ, x = a • f + b • g := by
  rcases line u k f g with e|⟨t,e⟩
  · obtain ⟨p,q⟩ := m.tables u g
    obtain ⟨a,r⟩ := normalize u ng e p q
    exact ⟨_,_,r,0,a,by simp⟩
  obtain ⟨p,q⟩ := m.tables u (f + t • g)
  obtain ⟨a,r⟩ := normalize u (ne t) e p q
  exact ⟨_,_,r,a,a*t,by rw [smul_add,mul_smul]⟩

assert_kernel_only different
assert_kernel_only normalize
assert_kernel_only pair
end
end TetraStereo.Clar.Mirror
