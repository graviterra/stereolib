import TetraStereo.Combinatorics.UniversalMolClarSixPureRows

/-! # Distances within a doubled drawing

A third orientation of the same edge union lies strictly closer
to both endpoints in Hamming distance.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching Columns
open scoped Classical
noncomputable section

variable {I : Type*} {E : I → I → Prop} {p q u v : Drawing E}

def SamePair (p q u v : I → I) :=
  ∀ i, (p i = u i ∧ q i = v i) ∨ (p i = v i ∧ q i = u i)

theorem same_iff : duo p q = duo u v ↔ SamePair p.val q.val u.val v.val := by
  constructor
  · intro h i
    exact Sym2.eq_iff.mp (congrFun (congrArg Subtype.val h) i)
  exact fun h => Subtype.ext (funext fun i => Sym2.eq_iff.mpr (h i))

variable [Fintype I] [DecidableEq I]

def active (p q : I → I) := univ.filter fun i => p i ≠ q i
def distance (p q : Drawing E) := (active p.val q.val).card

theorem active_comm (p q : I → I) : active p q = active q p := by
  ext i
  simp [active,ne_comm]

theorem active_same {p q u v : I → I} (h : SamePair p q u v) :
    active p q = active u v := by
  ext i
  rcases h i with ⟨x,y⟩|⟨x,y⟩ <;> simp [active,x,y,ne_comm]

theorem distance_comm (p q : Drawing E) : distance p q = distance q p :=
  congrArg Finset.card (active_comm _ _)

theorem upper (p q : Drawing E) : distance p q ≤ Fintype.card I := card_le_univ _

theorem shorter (h : duo u v = duo p q) (n : u ≠ q) : distance p u < distance p q := by
  have k := same_iff.mp h
  apply card_lt_card
  constructor
  · intro i t
    simp only [active,mem_filter,mem_univ,true_and] at t ⊢
    rcases k i with r|r
    · exact (t r.1.symm).elim
    rwa [←r.1]
  intro sub
  apply n
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rcases k i with r|r
  · by_contra ne
    have b : i ∈ active p.val q.val := mem_filter.mpr ⟨mem_univ _,r.1 ▸ ne⟩
    exact (mem_filter.mp (sub b)).2 r.1.symm
  exact r.1

theorem between (h : duo u v = duo p q) (a : u ≠ p) (b : u ≠ q) :
    distance p u < distance p q ∧ distance q u < distance p q := by
  refine ⟨shorter h b,?_⟩
  rw [distance_comm p q]
  exact shorter (h.trans (duo_comm _ _)) a

assert_kernel_only active_same
assert_kernel_only between
end
end TetraStereo.Clar.Six.Pure
