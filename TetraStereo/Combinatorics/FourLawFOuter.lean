import TetraStereo.Combinatorics.FourLawFChannels

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {n a : ℕ} [NeZero n]

theorem outer_of_rank {d : ℕ} (r : RankLe (Frame n) d) (hd : 0 < d) (a : ℕ) :
    QuotientBound n a (3*(d+1)) := by
  intro x y h
  have eq : Deck (3*(d+1)) (channels a y) (channels a x) := by
    intro L hl
    change ∑ g, shiftedProd (channels a y) L g = ∑ g, shiftedProd (channels a x) L g
    rw [channel_sum,channel_sum,h (L.map request) (by rwa [List.length_map]) ?_]
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact j.2.property
  obtain ⟨g,hg⟩ := reconstruct r hd (channels_rat a y) (channels_rat a x) eq
  refine ⟨g.1.toMul,bit g.2,?_⟩
  intro L hL
  have e := congrFun (congrFun hg 0) (⟨L,hL⟩ : Channel n a)
  rw [add_zero] at e
  change (feature x 1 false L : ℂ) = (feature y g.1.toMul (bit g.2) L : ℂ) at e
  have same : feature x 1 false L = trans L x := by
    change trans L (step 0 1 x) = _
    exact roll L 0 x
  rw [same] at e
  exact Complex.ofReal_injective e

theorem outer_bound (n a : ℕ) [NeZero n] :
    QuotientBound n a (3*(n.primeFactors.card+3)) :=
  outer_of_rank (frame_rank n) (by omega) a

assert_kernel_only outer_bound

end Spectral

end Law

end
end TetraStereo.Four
