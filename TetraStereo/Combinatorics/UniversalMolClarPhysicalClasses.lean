import TetraStereo.Combinatorics.UniversalMolClarPhysicalIsolate

/-! # A pair of spectator sites separates distinct projected supports

Two sites are in the same class if every common mask is constant
on them. Any assignment on the spectators constant within each
class extends to a common mask. This avoids a choice of paths,
representatives or cyclic orderings of the transition loops.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}
  {i j a b c : Sites I} {x y : Bits I}

def joined (P Q : Drawing E) (a b : Sites I) :=
  ∀ d, flat P Q d → d a = d b

theorem joined.refl (P Q : Drawing E) (a : Sites I) : joined P Q a a := fun _ _ => rfl

theorem joined.symm (p : joined P Q a b) : joined P Q b a := fun d t => (p d t).symm

theorem joined.trans (p : joined P Q a b) (q : joined P Q b c) : joined P Q a c :=
  fun d t => (p d t).trans (q d t)

theorem joined.flat (p : ∀ a b, joined P Q a b → x a = x b) : flat P Q x :=
  ⟨fun k => p _ _ (fun _ t => t.1 k),fun k => p _ _ (fun _ t => t.2 k)⟩

def outside (i j k : Sites I) := k ≠ i ∧ k ≠ j

def extend (P Q : Drawing E) (i j : Sites I) (d : Bits I) : Bits I :=
  fun k => decide (∃ a, outside i j a ∧ joined P Q k a ∧ d a = true)

theorem extension (P Q : Drawing E) (i j : Sites I) (d : Bits I) :
    flat P Q (extend P Q i j d) := by
  apply joined.flat
  intro a b h
  simp only [extend,decide_eq_decide]
  constructor
  · rintro ⟨c,u,p,t⟩
    exact ⟨c,u,h.symm.trans p,t⟩
  · rintro ⟨c,u,p,t⟩
    exact ⟨c,u,h.trans p,t⟩

theorem extend_at {d : Bits I}
    (e : ∀ a b, outside i j a → outside i j b → joined P Q a b → d a = d b)
    (p : outside i j a) : extend P Q i j d a = d a := by
  rw [extend]
  cases k : d a
  · apply decide_eq_false
    rintro ⟨b,q,t,u⟩
    exact Bool.false_ne_true (k.symm.trans ((e _ _ p q t).trans u))
  apply decide_eq_true
  exact ⟨a,p,joined.refl _ _ _,k⟩

variable [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem collision.join (f : collision P Q R S) (h : joined P Q a b) : joined R S a b :=
  fun d t => h d ((f.flat_eq d).mpr t)

theorem collision.witness (f : collision P Q R S) (h : i ≠ j)
    (u : Isolated P Q R S i j x) (v : Twist R S i j y) :
    ∃ a b, outside i j a ∧ outside i j b ∧ a ≠ b ∧ joined P Q a b ∧
      moves x y a ≠ moves x y b := by
  by_contra! k
  have p : ∀ a b, outside i j a → outside i j b → joined P Q a b → moves x y a = moves x y b := by
    intro a b l r t
    by_cases z : a = b
    · rw [z]
    exact k a b l r z t
  let d := extend P Q i j (moves x y)
  have t : Twist R S i j (moves y d) := by
    rw [v.moves_iff,moves_cancel,←f.flat_eq]
    exact extension ..
  have g : fixed i j x (moves y d) := by
    intro a b c
    have z : d a = moves x y a := extend_at p ⟨b,c⟩
    change (y a ^^ d a) = x a
    rw [z,moves]
    cases x a <;> cases y a <;> rfl
  rcases u.1.identify t h g with m|m
  · exact u.2.1 (m.symm ▸ t)
  exact u.2.2 (m.symm ▸ t)

assert_kernel_only extension
assert_kernel_only extend_at
assert_kernel_only collision.witness
end
end TetraStereo.Clar.Physical
