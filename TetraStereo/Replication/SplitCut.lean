import TetraStereo.Replication.SplitFlow
import TetraStereo.Replication.SplitColor

/-!
# A weighted cut bound from the continuation count

A retained subgraph can omit inexpensive edges. The product bound on
penalties only tests continuations inside that subgraph.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

variable {I : Type*}

/-- The charge for each monochromatic edge must fit every two-edge
product through either endpoint within the chosen support. -/
structure CutPrices (G H : Graph I) (p : I → I → ℕ) : Prop where
  sub : ∀ i j, 0 < H.q i j → 0 < G.q i j
  symm : ∀ i j, p i j = p j i
  support : ∀ i j, 0 < p i j → 0 < H.q i j
  turn : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k → p i j ≤ G.q i j * G.q i k

namespace SplitFlow
variable [Fintype I] [DecidableEq I]
variable {G H : Graph I} {d p : I → I → ℕ} {R : I → I → Prop}

private theorem oneEnd (hp : CutPrices G H p)
    (i j : I) (e : 0 < H.q i j) (other : ∃ k, k ≠ j ∧ R i k ∧ 0 < H.q i k) :
    p i j ≤ G.q i j * rest (weight G R) i j := by
  obtain ⟨k,ne,ar,ek⟩ := other
  apply (hp.turn i j k ne.symm e ek).trans
  apply Nat.mul_le_mul_left
  have t := single_le_sum (f := weight G R i) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ k⟩)
  simpa only [weight,if_pos ar] using t

omit [Fintype I] [DecidableEq I] in
private theorem share {p q a b u v : ℕ} (base : q ≤ a + b)
    (left : p ≤ q * u) (right : p ≤ q * v) : p ≤ a*u + b*v := by
  rcases le_total u v with h|h
  · exact left.trans ((Nat.mul_le_mul_right u base).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))
  exact right.trans ((Nat.mul_le_mul_right v base).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))

private theorem pointwise (h : Arrows G d R) (hp : CutPrices G H p) :
    ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤
      d i j * rest (weight G R) i j + d j i * rest (weight G R) j i := by
  obtain ⟨r,hr⟩ := rank h
  let A := fun i j => R i j ∧ 0 < H.q i j
  obtain ⟨b,hb⟩ := branch_color A r (fun i j a => hr i j a.1)
  let X := fun i j => d i j * rest (weight G R) i j
  have pay (i j : I) : (if b i = b j then p i j else 0) ≤ X i j + X j i := by
    by_cases eq : b i = b j
    · rw [if_pos eq]
      by_cases pp : 0 < p i j
      · have e := hp.support i j pp
        have e' : 0 < H.q j i := by rwa [H.symm]
        have alt : (∃ k, k ≠ j ∧ A i k) ∧ (∃ k, k ≠ i ∧ A j k) := by
          rcases h.2 _ _ (hp.sub i j e) with f|f
          · exact hb i j ⟨f,e⟩ eq
          exact (hb j i ⟨f,e'⟩ eq.symm).symm
        have l := oneEnd (R := R) hp i j e alt.1
        have t := oneEnd (R := R) hp j i e' alt.2
        rw [hp.symm j i,G.symm j i] at t
        have base := (Nat.le_add_right _ _).trans (both h i j)
        exact share base l t
      omega
    simp [eq]
  exact ⟨b,pay⟩

/-- One budget works simultaneously for every subgraph and price vector. -/
theorem reserve (h : Arrows G d R) :
    ∃ Z : I → I → ℕ, (∑ i, ∑ j, G.q i j) + (∑ i, ∑ j, Z i j) ≤ 2 * ∑ i, ∑ j, d i j ∧
      ∀ (H : Graph I) (p : I → I → ℕ), CutPrices G H p →
      ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤ Z i j := by
  let X := fun i j => d i j * rest (weight G R) i j
  refine ⟨fun i j => X i j + X j i,?_,fun _ _ hp => pointwise h hp⟩
  rw [doubleSum X]
  exact continuations h

#print axioms reserve
end SplitFlow
end Replication.GraphMargin
