import TetraStereo.Combinatorics.UniversalMolClarPhysicalSheets

/-! # Twist equations in stored bits

The single-drawing constraints are homogeneous. Joining two
solutions by exclusive-or cancels a common endpoint. Accordingly
both loop connectivity and simultaneous solvability define
equivalence relations on the physical sites.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {E : I → I → Prop} {P Q R S : Drawing E}
  {i j k : Sites I} {x y : Bits I}

def Solves (P Q : Drawing E) (i j : Sites I) (x : Bits I) :=
  fits P.val x ∧ fits Q.val (moves x (tip i j))

theorem tip_comm (i j : Sites I) : tip i j = tip j i := by
  funext k
  rw [tip,tip,Bool.xor_comm]

theorem tip_zero (i : Sites I) : tip i i = fun _ => false := by
  funext k
  simp [tip]

theorem Solves.zero (P Q : Drawing E) (i : Sites I) : Solves P Q i i (fun _ => false) := by
  rw [Solves,tip_zero]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem Solves.comm (p : Solves P Q i j x) : Solves P Q j i x := by
  rw [Solves,tip_comm]
  exact p

theorem Solves.reverse (p : Solves P Q i j x) :
    Solves Q P i j (moves x (tip i j)) := by
  refine ⟨p.2,?_⟩
  rw [show moves (moves x (tip i j)) (tip i j) = x by funext k;simp [moves]]
  exact p.1

theorem Solves.combine (p : Solves P Q i j x) (q : Solves P Q j k y) :
    Solves P Q i k (moves x y) := by
  refine ⟨fits_moves p.1 q.1,?_⟩
  have e : moves (moves x y) (tip i k) = moves (moves x (tip i j)) (moves y (tip j k)) := by
    funext a
    have t : ∀ u v a b c : Bool, ((u ^^ v) ^^ (a ^^ c)) = ((u ^^ (a ^^ b)) ^^ (v ^^ (b ^^ c))) :=
      by decide +kernel
    exact t _ _ _ _ _
  rw [e]
  exact fits_moves p.2 q.2

theorem flipped_turn (h : i ≠ j) (x : Bits I) :
    Bonds.flipped (turn i j x) = moves (Bonds.flipped x) (tip i j) := by
  have e (k : Sites I) : turn i j x k = (x k ^^ tip i j k) := by
    by_cases a : k = i
    · subst k
      simp [turn,tip,h]
    by_cases b : k = j
    · subst k
      simp [turn,tip,a]
    simp [turn,tip,a,b]
  funext k
  cases k with
  | inl k => exact e _
  | inr k =>
    change (!(turn i j x (.inr k))) = ((!(x (.inr k))) ^^ tip i j (.inr k))
    rw [e]
    cases x (.inr k) <;> cases tip i j (.inr k) <;> rfl

theorem solves_iff (h : i ≠ j) :
    Solves P Q i j (Bonds.flipped x) ↔ Twist P Q i j x := by
  rw [Solves,Twist,Star.accepts,Star.accepts,flipped_turn h]

theorem Solves.twist (p : Solves P Q i j x) (h : i ≠ j) :
    Twist P Q i j (Bonds.flipped x) := by
  rw [←solves_iff h,Support.flipped_twice]
  exact p

def Aligned (P Q R S : Drawing E) (i j : Sites I) :=
  ∃ x, Solves P Q i j x ∧ Solves R S i j x

theorem Aligned.refl (P Q R S : Drawing E) (i : Sites I) : Aligned P Q R S i i :=
  ⟨_,Solves.zero ..,Solves.zero ..⟩

theorem Aligned.symm (p : Aligned P Q R S i j) : Aligned P Q R S j i := by
  obtain ⟨x,t,u⟩ := p
  exact ⟨x,t.comm,u.comm⟩

theorem Aligned.trans (p : Aligned P Q R S i j) (q : Aligned P Q R S j k) :
    Aligned P Q R S i k := by
  obtain ⟨x,t,u⟩ := p
  obtain ⟨y,v,w⟩ := q
  exact ⟨_,t.combine v,u.combine w⟩

theorem aligned_equivalence (P Q R S : Drawing E) : Equivalence (Aligned P Q R S) :=
  ⟨Aligned.refl P Q R S,Aligned.symm,Aligned.trans⟩

assert_kernel_only Solves.combine
assert_kernel_only solves_iff
assert_kernel_only aligned_equivalence
end
end TetraStereo.Clar.Physical
