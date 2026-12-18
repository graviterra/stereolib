import TetraStereo.Combinatorics.FourLawUThirteen

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

/-- At length two there are four possible words and the mass scan
already separates the two classes. -/
def solve (D : Data n) : Finset (Word n) :=
  if n = 2 then univ.filter (fun w => (ones w).card ∈ weights D) else program D

theorem two_same (v w : Word 2) (e : (ones v).card = (ones w).card) : v ∈ views w := by
  have on (u : Word 2) : wt u = raw 0 u + raw 1 u := by
    have eq : (univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [wt,eq,sum_pair (by decide)]
  have a : wt v = wt w := by rw [wt_card,wt_card,e]
  rw [on,on] at a
  have sites (j : ZMod 2) : j=0 ∨ j=1 := by revert j;decide
  apply has_view.mpr
  by_cases h : v 0 = w 0
  · refine ⟨0,1,Or.inl ?_⟩
    funext i
    rcases sites i with rfl|rfl
    · simp [step,h]
    simp [step]
    cases s : v 1 <;> cases t : w 1 <;> first | rfl | norm_num [raw,s,t,h] at a
  have z : v 0 = w 1 ∧ v 1 = w 0 := by
    cases b : v 0 <;> cases c : w 0 <;> cases d : v 1 <;> cases f : w 1 <;>
      first | decide | norm_num [b,c] at h; done | norm_num [raw,b,c,d,f] at a
  refine ⟨1,1,Or.inl ?_⟩
  funext i
  rcases sites i with rfl|rfl
  · simp [step,z.1]
  simp [step,show (1:ZMod 2)+1=0 by decide,z.2]

theorem solves_two (v : Word 2) :
    (solve (parityCounts 6 v)).Nonempty ∧ solve (parityCounts 6 v) ⊆ views v := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [solve,if_pos rfl]
  refine ⟨⟨v,mem_filter.mpr ⟨mem_univ _,(weight_eq v _).mpr (Or.inl rfl)⟩⟩,?_⟩
  intro w g
  rcases (weight_eq v _).mp (mem_filter.mp g).2 with h|h
  · exact two_same w v h
  have m := two_same w (flip v) h
  exact (cutoff (n := 2) (k := orderAt 2)).mp le_rfl w v
    ((view_eq m _).trans (view_eq (switched v) _))

assert_kernel_only solves_two

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
