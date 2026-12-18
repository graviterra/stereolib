import TetraStereo.Combinatorics.UniversalMolClarSixPureMinimum
import TetraStereo.Combinatorics.UniversalMolClarSixPureStar

/-! # A single scalar controls every real discrepancy -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Columns Matching MvPolynomial
open scoped Classical
noncomputable section

variable {r : ℕ} {a : Coeff G.edge} {b : Fin r → Coeff G.edge}
  {p q : Drawing50} {d : Double50}

theorem Consistent.shortest (h : Consistent a b) (z : gap a b p q ≠ 0) :
    Shortest a b p q := by
  obtain ⟨x,y,s⟩ := Six.Pure.shortest z
  obtain ⟨v,e⟩ := h.minimum s
  have l : distance x y = Fintype.card Idx := by
    rcases exceptional e with ⟨rfl,rfl|rfl⟩|⟨rfl|rfl,rfl⟩
    · exact full true
    · exact full false
    · rw [distance_comm];exact full true
    rw [distance_comm];exact full false
  exact ⟨z,fun u t g => s.near u t (l.symm ▸ g.trans_le (Six.Pure.upper p q))⟩

theorem Consistent.only (h : Consistent a b) (z : gap a b p q ≠ 0) :
    (p = P ∧ (q = Q ∨ q = R)) ∨ ((p = Q ∨ p = R) ∧ q = P) := by
  obtain ⟨_,e⟩ := h.minimum (h.shortest z)
  exact exceptional e

theorem Consistent.aggregate_only (h : Consistent a b) (z : aggregate a b d ≠ 0) :
    d = duo P Q ∨ d = duo P R := by
  obtain ⟨p,q,rfl,n⟩ := member z
  obtain ⟨v,e⟩ := h.minimum (h.shortest n)
  cases v
  · exact .inr (e.trans cluster_left)
  exact .inl (e.trans cluster_right)

theorem Consistent.split {L : Type*} [AddCommMonoid L] (h : Consistent a b) (f : Double50 → ℂ → L) (w : ∀ t, f t 0 = 0) :
    ∑ d, f d (aggregate a b d) =
      f (duo P Q) (gap a b P Q) + f (duo P R) (gap a b P R) := by
  have e : duo P Q ≠ duo P R := fun t => qr (duo_cancel t)
  have val (t : Drawing50) :
      aggregate a b (duo P t) = gap a b P t := by
    by_cases n : gap a b P t = 0
    · rw [n]
      by_contra z
      obtain ⟨x,y,g,k⟩ := member z
      rcases h.only k with ⟨rfl,rfl|rfl⟩|⟨rfl|rfl,rfl⟩
      · rw [←duo_cancel g] at n; exact k n
      · rw [←duo_cancel g] at n; exact k n
      · rw [duo_comm] at g;rw [←duo_cancel g,gap_swap] at n; exact k n
      · rw [duo_comm] at g;rw [←duo_cancel g,gap_swap] at n; exact k n
    exact (h.shortest n).value h.toBalanced
  rw [←sum_subset (subset_univ ({duo P Q,duo P R} : Finset Double50)),
    sum_pair e,val Q,val R]
  intro t _ n
  by_cases z : aggregate a b t = 0
  · rw [z,w]
  exact (n (by simpa using h.aggregate_only z)).elim

assert_kernel_only Consistent.only
assert_kernel_only Consistent.split
end
end TetraStereo.Clar.Patch50.Rigidity
