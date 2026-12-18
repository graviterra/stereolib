import TetraStereo.Combinatorics.UniversalMolClarSixPureBlocks

/-! # The Z fiber, column by column

Throughout the exceptional plane the Z table fixes exactly the
two sums of squared coefficient moduli. This is a statement
against arbitrary total-singlet competition.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Quantum Inertia Matching Support
open scoped Classical ComplexConjugate
noncomputable section

variable {r : ℕ} {x y : ℂ} {A : Ens State r}

def Layers (x y : ℂ) (A : Ens State r) :=
  ∃ u v, A = layer u v ∧ mass u = Complex.normSq x ∧ mass v = Complex.normSq y

theorem real_fiber (a : conj x = x) (b : conj y = y)
    (h : TotalSinglet A) (z : SameZ (vector (state x y)) A) : Layers x y A := by
  obtain ⟨k,t⟩ := (state_drawn x y).confine Patch50.chart h z
  have s : Consistent (coordinate x y) k := of_z (a := coordinate x y) t (state_real a b) z
  have id (i : Fin r) : k i = coordinate (k i P) (k i Q) :=
    s.layers (by rw [left,right]) i
  refine ⟨fun i => k i P,fun i => k i Q,?_,?_,?_⟩
  · funext u i
    have e := t i
    rw [id] at e
    exact congrFun e.symm u
  · have m := s.toBalanced.mass P
    simp only [square_norm,left,←Complex.ofReal_sum,Complex.ofReal_inj] at m
    exact m
  have m := s.toBalanced.mass Q
  simp only [square_norm,right,←Complex.ofReal_sum,Complex.ofReal_inj] at m
  exact m

theorem abs_mass (x : ℂ) : Complex.normSq (‖x‖ : ℂ) = Complex.normSq x := by
  rw [Complex.normSq_ofReal,←pow_two,Complex.normSq_eq_norm_sq]

theorem fiber : TotalSinglet A ∧ SameZ (vector (state x y)) A ↔ Layers x y A := by
  constructor
  · rintro ⟨h,z⟩
    have e : SameZ (vector (state (‖x‖ : ℂ) (‖y‖ : ℂ))) A := by
      intro s
      rw [←z,state_gram,state_gram,abs_mass,abs_mass]
      exact block_z _ _ _ _ _
    have l := real_fiber (by simp) (by simp) h e
    simpa only [Layers,abs_mass] using l
  rintro ⟨u,v,rfl,c,d⟩
  exact ⟨(layer_drawn u v).singlet,same_layer c d⟩

theorem pure_fiber {g : State → ℂ} :
    TotalSinglet (vector g) ∧ SameZ (vector (state x y)) (vector g) ↔
    ∃ u v, g = state u v ∧ Complex.normSq u = Complex.normSq x ∧
      Complex.normSq v = Complex.normSq y := by
  rw [fiber]
  constructor
  · rintro ⟨u,v,e,c,d⟩
    simp only [mass,Fintype.sum_unique] at c d
    exact ⟨u 0,v 0,funext fun t => congrFun (congrFun e t) 0,c,d⟩
  rintro ⟨u,v,rfl,c,d⟩
  refine ⟨fun _ => u,fun _ => v,rfl,?_,?_⟩ <;> simp [mass,c,d]

assert_kernel_only fiber
assert_kernel_only pure_fiber
end
end TetraStereo.Clar.Patch50.Rigidity
