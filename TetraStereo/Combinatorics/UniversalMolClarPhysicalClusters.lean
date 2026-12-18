import TetraStereo.Combinatorics.UniversalMolClarPhysicalLoops

/-! # Two kinds of invisible pair form a single equivalence relation

The two twisted supports may meet directly or after reversing the
second drawing pair. They cannot meet in different ways on two
distinct pairs sharing just one endpoint. Otherwise their composed
twists would disagree at one endpoint but agree at the other,
contradicting balance.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j k : Sites I} {x y : Bits I}

def Cluster (P Q R S : Drawing E) (i j : Sites I) :=
  Aligned P Q R S i j ∨ Aligned P Q S R i j

theorem Cluster.refl (P Q R S : Drawing E) (i : Sites I) : Cluster P Q R S i i :=
  .inl (Aligned.refl ..)

theorem Cluster.symm (p : Cluster P Q R S i j) : Cluster P Q R S j i :=
  p.imp Aligned.symm Aligned.symm

omit [DecidableEq I] in
theorem paired_moves (x y : Bits I) (a : Sites I) :
    moves (Bonds.flipped x) (Bonds.flipped y) a = moves x y a := by
  cases a with
  | inl k => rfl
  | inr k =>
    change ((!(x (.inr k))) ^^ (!(y (.inr k)))) = (x (.inr k) ^^ y (.inr k))
    cases x (.inr k) <;> cases y (.inr k) <;> rfl

variable [Fintype I]

theorem Solves.ends (p : Solves P Q i k x) (q : Solves R S i k y) (h : i ≠ k) :
    moves x y i = moves x y k := by
  have e : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) := by decide +kernel
  rw [←paired_moves,←paired_moves x y k]
  exact e _ _ _ _ ((p.twist h).opposite h) ((q.twist h).opposite h)

theorem Aligned.incompatible (p : Aligned P Q R S i j) (q : Aligned P Q S R j k)
    (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) : False := by
  obtain ⟨x,u,v⟩ := p
  obtain ⟨y,w,t⟩ := q
  have e := (u.combine w).ends (v.combine t.reverse) c
  have m : moves (moves x y) (moves x (moves y (tip j k))) = tip j k := by
    funext l
    simp only [moves]
    cases x l <;> cases y l <;> cases tip j k l <;> rfl
  rw [m] at e
  simp [tip,a,b.symm,c] at e

theorem Cluster.trans (p : Cluster P Q R S i j) (q : Cluster P Q R S j k) :
    Cluster P Q R S i k := by
  by_cases a : i = j
  · exact a.symm ▸ q
  by_cases b : j = k
  · exact b ▸ p
  by_cases c : i = k
  · exact c ▸ Cluster.refl P Q R S i
  rcases p with p|p <;> rcases q with q|q
  · exact .inl (p.trans q)
  · exact False.elim (p.incompatible q a b c)
  · exact False.elim (p.incompatible q a b c)
  · exact .inr (p.trans q)

theorem cluster_equivalence (P Q R S : Drawing E) : Equivalence (Cluster P Q R S) :=
  ⟨Cluster.refl P Q R S,Cluster.symm,Cluster.trans⟩

theorem Cluster.joined (p : Cluster P Q R S i j) : joined P Q i j :=
  p.elim aligned_joined aligned_joined

assert_kernel_only Aligned.incompatible
assert_kernel_only cluster_equivalence
assert_kernel_only Cluster.joined
end
end TetraStereo.Clar.Physical
