import TetraStereo.Combinatorics.UniversalEnergyLimit
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Finite packings and centres of overlapping balls

Open balls of radius ε overlap along their centre segment in a
normed space when their centres have distance strictly below 2ε.
Equality must be on the packing side of the comparison.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric

section Metric

variable {X : Type} [MetricSpace X] {K : Set X} {ε : ℝ}

/-- A packing uses the non-strict separation threshold. -/
def Packing (K : Set X) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ p : Fin n → X, (∀ i, p i ∈ K) ∧ ∀ i j, i ≠ j → 2*ε ≤ dist (p i) (p j)

/-- All stored vertices belong to K. Repetitions are permitted. -/
def Centres (K : Set X) (ε : ℝ) (x y : X) (n : ℕ) (p : Fin (n+1) → X) : Prop :=
  p 0 = x ∧ p (Fin.last n) = y ∧ (∀ i, p i ∈ K) ∧
    ∀ i : Fin n, dist (p i.castSucc) (p i.succ) < 2*ε

/-- A finite cover by ε-balls bounds the size of a packing at
separation 2ε, since distinct packed points cannot share a ball. -/
theorem exists_not_packing (hc : IsCompact K) (he : 0 < ε) :
    ∃ N, ¬ Packing K ε (N+1) := by
  obtain ⟨t,_,ht,hcov⟩ := hc.finite_cover_balls he
  letI := ht.fintype
  refine ⟨Fintype.card t,?_⟩
  rintro ⟨p,hp,hd⟩
  have cover (i : Fin (Fintype.card t+1)) : ∃ c : t, dist (p i) c < ε := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hcov (hp i))
    obtain ⟨htz,hball⟩ := mem_iUnion.mp hz
    exact ⟨⟨z,htz⟩,hball⟩
  choose f hf using cover
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have close := dist_triangle_right (p i) (p j) (f i)
    have hi := hf i
    rw [hij] at hi close
    linarith only [hi,hf j,close,hd i j hne]
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

end Metric

/-- Each straight link is covered by the two open balls at its ends.
This implication uses no compactness or convexity of K. -/
theorem Centres.chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {x y : X} {ε : ℝ} {n : ℕ} {p : Fin (n+1) → X}
    (h : Centres K ε x y n p) (he : 0 < ε) :
    Chain {z | ∃ w ∈ K, dist z w < ε} x y n p := by
  obtain ⟨h0,hn,hp,hd⟩ := h
  refine ⟨h0,hn,⟨x,h0 ▸ hp 0,by rwa [dist_self]⟩,?_⟩
  intro i z hz
  by_cases hl : dist (p i.castSucc) z < ε
  · exact ⟨_,hp i.castSucc,by rwa [dist_comm]⟩
  refine ⟨_,hp i.succ,?_⟩
  linarith only [dist_add_dist_of_mem_segment hz,hd i,hl]

assert_kernel_only exists_not_packing
assert_kernel_only Centres.chain

end TetraStereo.Combinatorics.Universal.Energy
