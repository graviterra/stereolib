import TetraStereo.Combinatorics.FourLawYFirst

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] {x y : Word n} {A B S : Finset (ZMod n)} {f q : Scalar n}

/-- The ten coefficients on the pairs in a five-set B. -/
def pairsum (B : Finset (ZMod n)) (c : Finset (ZMod n) → ℝ) (z : Word n) :=
  ∑ J ∈ B.powersetCard 2, c J * allUp J z

omit [NeZero n] in
theorem pairsum_cost (B : Finset (ZMod n)) (c : Finset (ZMod n) → ℝ) :
    Order raw 2 (pairsum B c) := by
  let g := fun J : Finset (ZMod n) => if J.card = 2 then allUp J else (fun _ => (0 : ℝ))
  have e : pairsum B c = fun z => ∑ J ∈ B.powersetCard 2, c J * g J z := by
    funext z
    exact sum_congr rfl fun J h => by simp only [g,if_pos (mem_powersetCard.mp h).2]
  rw [e]
  refine Order.sum' _ (f := fun J z => c J * g J z) fun J => ?_
  have o : Order raw 2 (g J) := by
    unfold g
    split
    · next h => exact (match_order J).raise h.le
    · exact (Order.const 0).raise (by decide)
  exact (Order.const _).mul o

/-- After multiplying by the remaining sites, only the chosen pair can
still see the first discrepancy. -/
theorem extract (A B S J : Finset (ZMod n))
    (c : Finset (ZMod n) → ℝ) (z : Word n) :
    total (fun w => allUp (S \ (A ∪ J)) w * (allUp A w * pairsum B c w)) z =
      ∑ K ∈ B.powersetCard 2, c K * total (allUp (S \ (A ∪ J) ∪ (A ∪ K))) z := by
  unfold total pairsum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro K _
  apply sum_congr rfl
  intro u _
  rw [join,join A K]
  ring

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
