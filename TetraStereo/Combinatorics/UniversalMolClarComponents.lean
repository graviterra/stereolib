import TetraStereo.Combinatorics.UniversalMolClarCuts

/-! # Components of the active union and physical tensor cuts -/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial Relation
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {f : Poly (Sites I)}
  {U : Finset (Sites I)} {z : Bits I}

def ProductAcross (U : Finset (Sites I)) (f : Poly (Sites I)) :=
  ∃ p q : Bits I → ℂ, ∀ z w, eval (pt (mix U z w)) f = p z * q w

theorem mix_ups (U : Finset (Sites I)) (z w : Bits I) :
    ups univ (mix U z w) = ups U z + ups Uᶜ w := by
  unfold ups
  rw [← sum_add_sum_compl U]
  congr 1
  · exact sum_congr rfl fun s h => by cases s <;> simp [up,mix,h]
  · exact sum_congr rfl fun s h => by
      have n := mem_compl.mp h
      cases s <;> simp [up,mix,n]

theorem ProductAcross.closed (c : Chart E) (a : Expansion E f)
    (p : ProductAcross U f) : ∀ P ∈ a.s, internal P U := by
  apply (a.constant_iff c _).mp
  have g := (a.constant_iff c univ).mpr (fun P _ i => by simp)
  obtain ⟨x,y,r⟩ := p
  have refl (z : Bits I) : mix U z z = z := by funext;simp [mix]
  intro z w hz hw
  have e (z) : eval (pt z) f = x z * y z := by simpa only [refl] using r z z
  rw [e] at hz hw
  have h : eval (pt (mix U z w)) f ≠ 0 := by
    rw [r];exact mul_ne_zero (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hw)
  have hw' : eval (pt (mix U w w)) f ≠ 0 := by rwa [r]
  have same := g _ _ h hw'
  rw [mix_ups,mix_ups] at same
  exact Nat.add_right_cancel same

namespace Expansion
def edge (a : Expansion E f) (x y : Sites I) :=
  ∃ P ∈ a.s, ∃ i, x = .inr i ∧ y = .inl (P i)

def component (a : Expansion E f) (x : Sites I) :=
  univ.filter fun y => EqvGen a.edge x y

theorem in_component (a : Expansion E f) (x : Sites I) : x ∈ a.component x :=
  mem_filter.mpr ⟨mem_univ _,.refl _⟩

theorem component_closed (a : Expansion E f) (x : Sites I) :
    ∀ P ∈ a.s, internal P (a.component x) := by
  intro P hp i
  have e : EqvGen a.edge (.inr i) (.inl (P i)) := .rel _ _ ⟨P,hp,i,rfl,rfl⟩
  simp only [component,mem_filter,mem_univ,true_and]
  exact ⟨fun h => .trans _ _ _ h (.symm _ _ e),fun h => .trans _ _ _ h e⟩

theorem component_sub (a : Expansion E f) {x : Sites I}
    (closed : ∀ P ∈ a.s, internal P U) (mem : x ∈ U) : a.component x ⊆ U := by
  intro y hy
  have e := (mem_filter.mp hy).2
  have p : x ∈ U ↔ y ∈ U := by
    clear hy mem
    induction e with
    | rel x y g =>
      obtain ⟨P,hp,i,rfl,rfl⟩ := g
      exact (closed P hp i).symm
    | refl => exact Iff.rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  exact p.mp mem

theorem detected (c : Chart E) (a : Expansion E f) (x : Sites I) :
    U = a.component x ↔ x ∈ U ∧ ConstantCount U f ∧
      ∀ V, x ∈ V → ConstantCount V f → U ⊆ V := by
  simp only [a.constant_iff c]
  constructor
  · rintro rfl
    exact ⟨a.in_component _,a.component_closed _,fun _ hx h => a.component_sub h hx⟩
  rintro ⟨mem,h,k⟩
  exact Subset.antisymm (k _ (a.in_component x) (a.component_closed x)) (a.component_sub h mem)
end Expansion

assert_kernel_only ProductAcross.closed
assert_kernel_only Expansion.detected
end
end TetraStereo.Clar
