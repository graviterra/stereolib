import TetraStereo.Combinatorics.UniversalMolClarSixPureBoundary

/-! # Classification of real pure failures of the complete Z table

The exceptional plane is punctured along both axes. Whenever
a competing mixed singlet exists, there is already another
pure matching ray with the same diagonal.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Six.Pure Quantum Inertia Matching Support
open scoped Classical ComplexConjugate
noncomputable section

def Ambiguous (f : State → ℂ) :=
  ∃ (r : ℕ) (A : Ens State r), TotalSinglet A ∧ SameZ (vector f) A ∧ gram (vector f) ≠ gram A

def Exceptional (f : State → ℂ) :=
  ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ f = state x y

variable {f : State → ℂ}

theorem real_constraint (u : RealVec f) (t : Drawn G.edge (vector f)) (n : Ambiguous f) :
    ∃ x y, conj x = x ∧ conj y = y ∧ x ≠ 0 ∧ y ≠ 0 ∧ f = state x y := by
  obtain ⟨r,A,h,z,g⟩ := n
  obtain ⟨b,k⟩ := t.confine Patch50.chart h z
  obtain ⟨a,rfl⟩ := drawn_vector.mp t
  have e := of_z (b := b) k u z
  have w : gap a b P R ≠ 0 := fun d => g (e.exact k d)
  have l := e.active w
  exact ⟨a P,a Q,e.real P,e.real Q,l.1,l.2,congrArg synthesize (e.plane w)⟩

theorem pure_alternative (h : Exceptional f) :
    ∃ g : State → ℂ, Drawn G.edge (vector g) ∧ SameZ (vector f) (vector g) ∧
      energy (vector f) = energy (vector g) ∧ gram (vector f) ≠ gram (vector g) := by
  obtain ⟨x,y,a,b,rfl⟩ := h
  have e := antipodes a b
  exact ⟨_,state_drawn x (-y),e.1,same_energy e.1,e.2⟩

theorem real_alternative (u : RealVec f) (t : Drawn G.edge (vector f)) (n : Ambiguous f) :
    ∃ g : State → ℂ, RealVec g ∧ Drawn G.edge (vector g) ∧ SameZ (vector f) (vector g) ∧
      energy (vector f) = energy (vector g) ∧ gram (vector f) ≠ gram (vector g) := by
  obtain ⟨x,y,a,b,p,q,rfl⟩ := real_constraint u t n
  have e := antipodes p q
  exact ⟨_,state_real a (by rw [map_neg,b]),state_drawn x (-y),e.1,same_energy e.1,e.2⟩

theorem criterion (u : RealRay f) (t : Drawn G.edge (vector f)) :
    Ambiguous f ↔ Exceptional f := by
  constructor
  · intro h
    obtain ⟨c,n,v⟩ := u
    have m : c ≠ 0 := fun z => by rw [z,map_zero] at n; exact zero_ne_one n
    have d : Drawn G.edge (vector (c • f)) := by
      rw [drawn_iff,inSpan_vector] at t ⊢
      exact Submodule.smul_mem _ _ t
    have w : Ambiguous (c • f) := by
      obtain ⟨r,A,s,e,g⟩ := h
      exact ⟨r,A,s,fun x => by rw [phase_gram f n,e],by rw [phase_gram f n];exact g⟩
    obtain ⟨x,y,_,_,a,b,e⟩ := real_constraint v d w
    refine ⟨x / c,y / c,div_ne_zero a m,div_ne_zero b m,?_⟩
    funext s
    have k : c * f s = state x y s := congrFun e s
    apply mul_left_cancel₀ m
    rw [k,state_apply,state_apply,mul_add,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ m,
      mul_div_cancel₀ _ m]
  intro h
  obtain ⟨g,d,z,_,n⟩ := pure_alternative h
  exact ⟨1,vector g,d.singlet,z,n⟩

assert_kernel_only criterion
assert_kernel_only real_alternative
end
end TetraStereo.Clar.Patch50.Rigidity
