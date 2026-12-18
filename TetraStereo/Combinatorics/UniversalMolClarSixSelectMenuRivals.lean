import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuBra

/-! # Two groups of fixed tests and a common orthogonal obstruction
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H S T : Type*} [Fintype H]

structure Rivals (f g : H → ℂ) : Prop where
  conjugate : ∀ s, conj (f s) = g s
  left : energy (vector f) = 1
  right : energy (vector g) = 1
  orthogonal : form f g eye = 0
  different : gram (vector f) ≠ gram (vector g)

theorem Rivals.corner {f g : H → ℂ} (r : Rivals f g) : SameZ (vector f) (vector g) :=
  fun _ => by simp only [gram,vector,Fintype.sum_unique,←r.conjugate,starRingEnd_self_apply,mul_comm]

theorem Rivals.sym {f g : H → ℂ} (r : Rivals f g) (M : Obs H)
    (u : ∀ s t, M s t = M t s) :
    Quantum.read (vector f) M = Quantum.read (vector g) M := by
  have e (s t) : gram (vector f) s t = gram (vector g) t s := by
    simp only [gram,vector,Fintype.sum_unique,←r.conjugate,starRingEnd_self_apply,mul_comm]
  unfold Quantum.read Quantum.pair
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [e,u s t]

theorem Rivals.products {I : Type*} [Fintype I] [DecidableEq I] {f g : Bits I → ℂ}
    (r : Rivals f g) : Six.Products (vector f) (vector g) := by
  intro M h
  apply r.sym
  intro s t
  apply prod_congr rfl
  intro i _
  have u := h i
  unfold Quantum.Sym at u
  cases s i <;> cases t i <;> simp [u]

variable [Fintype J] [Fintype S] [Fintype T]

theorem obstruction {V : RVec J →ₗ[ℝ] RVec H} (i : Function.Injective V)
    (A : S → H → ℂ) (L : T → Reading H) (a : Fintype.card S * 2 < Fintype.card J)
    (b : Fintype.card T + 1 < Fintype.card J) :
    ∃ x y : RVec J,
      Rivals (wave (V x) (V y)) (wave (V x) (-(V y))) ∧
      (∀ j, score (A j) (wave (V x) (V y)) = score (A j) (wave (V x) (-(V y)))) ∧
      (∀ j, L j (gram (vector (wave (V x) (V y)))) =
        L j (gram (vector (wave (V x) (-(V y)))))) := by
  obtain ⟨x,q,p⟩ := null i (fun j : S × Bool => component (A j.1) j.2) (by simpa using a)
  let query : Option T → RVec H →ₗ[ℝ] ℝ :=
    fun j => j.elim (against (V x)) (fun t => (L t).comp (skew (V x)))
  obtain ⟨y,d,e⟩ := null i query (by simpa using b)
  obtain ⟨u,v,w⟩ := orthogonal q d (e none)
  refine ⟨x,y,⟨conj_wave _ _,u,v,w,distinct u w⟩,fun j => invisible (fun k => p (j,k)),?_⟩
  intro j
  apply sub_eq_zero.mp
  rw [←map_sub,skew_gram]
  exact e (some j)

assert_kernel_only Rivals.products
assert_kernel_only obstruction
end
end TetraStereo.Clar.Six.Menu
