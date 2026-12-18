import TetraStereo.Combinatorics.FourLawWProduct

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

/-- The negative witness only needs to reproduce marked singles, pairs
and the constant. Repetitions of a site are allowed. -/
def Replica (x b : Word n) (h : Scalar n) :=
  pairCost x b h h ≤ 1 ∧ ∀ L : List (ZMod n), L.length ≤ 2 →
    pairCost x b h (mono L) = mono L b

theorem replica_iff (h : Scalar n) : Replica x b h ↔ Dual x b h := by
  constructor
  · rintro ⟨lo,eq⟩
    refine ⟨lo,?_⟩
    intro g og
    apply generate og (fun f => pairCost x b h f = f b)
    · intro u v m l
      simpa only [pairCost,mul_add,sum_add_distrib] using congrArg₂ (· + ·) m l
    · intro u v m l
      simpa only [pairCost,mul_sub,sum_sub_distrib] using congrArg₂ (· - ·) m l
    intro c L len
    change _ = c * mono L b
    rw [← eq L len]
    unfold pairCost
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rintro ⟨lo,eq⟩
  exact ⟨lo,fun L len => eq _ ((mono_cost _).raise len)⟩

def AllReplicated (x : Word n) := ∀ b ∈ blocks x, ∃ h, Replica x b h

theorem replicated_iff (x : Word n) : AllReplicated x ↔ ¬ Wins x := by
  rw [no_fit_iff]
  simp only [AllReplicated,replica_iff]

variable [Fact p.Prime]

theorem empty_iff (v : Word p) :
    execute (parityCounts 6 v) = ∅ ↔ AllReplicated v ∧ AllReplicated (flip v) := by
  rw [replicated_iff,replicated_iff,← not_or,← precise,not_nonempty_iff_eq_empty]

theorem no_joint_replica (v : Word p) (h : ¬ (AllReplicated v ∧ AllReplicated (flip v)))
    (w : Word p) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w :=
  identified v (nonempty_iff_ne_empty.mpr (mt (empty_iff v).mp h)) w

theorem single_replica_obstruction :
    6 < orderAt p ↔ ∃ v w : Word p,
      parityCounts 6 v = parityCounts 6 w ∧ v ∉ views w ∧
      AllReplicated v ∧ AllReplicated (flip v) ∧ AllReplicated w ∧ AllReplicated (flip w) := by
  constructor
  · intro high
    obtain ⟨_,_,v,w,e,ne,no,_⟩ := remaining.mp high
    refine ⟨v,w,e,ne,((empty_iff v).mp no).1,((empty_iff v).mp no).2,(empty_iff w).mp ?_⟩
    rwa [← e]
  rintro ⟨v,w,e,ne,_⟩
  exact lt_of_not_ge fun h => ne (cutoff.mp h v w
    ((one_arity (by decide) (by decide)).mp e))

assert_kernel_only replica_iff
assert_kernel_only empty_iff
assert_kernel_only single_replica_obstruction
#print axioms single_replica_obstruction

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
