import TetraStereo.Combinatorics.UniversalMolClarCouplings

/-! # Recovering individual inner products from doubled drawings

It is enough to know that every other decomposition of a doubled
drawing uses a vanishing amplitude.
-/
namespace TetraStereo.Clar.Matching
open Finset Columns
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}

theorem duo_cancel (e : duo P Q = duo P S) : Q = S := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have h : s(P.val i,Q.val i) = s(P.val i,S.val i) :=
    congrFun (congrArg Subtype.val e) i
  rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,k⟩
  · exact h
  exact k.trans h

def dot (x y : ℂ) := x * conj y + y * conj x

def Options (P Q : Drawing E) (L : List (Drawing E)) :=
  ∀ x y, duo x y = duo P Q → x ∈ L

variable [Fintype I] {a : Coeff E}

theorem pinned (ne : P ≠ Q) (h : ∀ x y, duo x y = duo P Q →
    x = P ∨ x = Q ∨ a x = 0 ∨ a y = 0) :
    coupling a (duo P Q) = dot (a P) (a Q) := by
  let t := ({(P,Q),(Q,P)} : Finset (Drawing E × Drawing E))
  unfold coupling
  rw [←sum_subset (subset_univ t)]
  · simp [t,ne,duo_comm Q P,dot]
  rintro ⟨x,y⟩ _ out
  dsimp only
  split
  next e =>
    rcases h x y e with rfl|rfl|k|k
    · have v := duo_cancel e
      simp [t,v] at out
    · rw [duo_comm P x] at e
      have v := duo_cancel e
      simp [t,v] at out
    · simp [k]
    · simp [k]
  rfl

theorem Options.single (h : Options P Q [P,Q]) (ne : P ≠ Q) (a : Coeff E) :
    coupling a (duo P Q) = dot (a P) (a Q) := by
  apply pinned ne
  intro x y e
  have z := h x y e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  exact z.imp_right Or.inl

theorem Options.vanish (h : Options P Q [P,Q,R,S]) (ne : P ≠ Q)
    (eq : duo P Q = duo R S) (z : a R = 0) :
    coupling a (duo P Q) = dot (a P) (a Q) := by
  apply pinned ne
  intro x y e
  have k := h x y e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl z))
  · rw [eq,duo_comm R] at e
    exact .inr (.inr (.inr ((congrArg a (duo_cancel e)).trans z)))

assert_kernel_only Options.single
assert_kernel_only Options.vanish
end
end TetraStereo.Clar.Matching
