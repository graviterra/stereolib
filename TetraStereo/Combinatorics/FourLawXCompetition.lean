import TetraStereo.Combinatorics.FourLawXRecovery

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

/-- Presentations that are neither periodic nor changes of direction
at the selected origin, and that incur a strictly positive charge. -/
def Rival (b z : Word p) :=
  ¬ Periodic z ∧ (¬ ∃ d : ZMod p, d ≠ 0 ∧ rotate b d = z) ∧ 1 < missing b z

def rivals (x b : Word p) := (blocks x).filter (Rival b ·)

def SelectorAt (b : Word p) (f : Scalar p) :=
  Order raw 2 f ∧ f b ≠ 0 ∧
    (∀ d : ZMod p, d ≠ 0 → d ≠ 1 → f (rotate b d) = 0) ∧
    ∀ y, Periodic y → f y = 0

theorem cost_support (hb : b ∈ blocks x) {f : Scalar p} (s : SelectorAt b f) :
    pairCost x b f f = ∑ z ∈ rivals x b, (missing b z-1) * f z^2 := by
  have van {z : Word p} (hz : z ∈ blocks x) (no : ¬ Rival b z) :
      charge b z * f z * f z = 0 := by
    by_cases same : z = b
    · simp [charge,same]
    by_cases per : Periodic z
    · simp [s.2.2.2 z per]
    by_cases dil : ∃ d : ZMod p, d ≠ 0 ∧ rotate b d = z
    · obtain ⟨d,hd,rfl⟩ := dil
      have ne : d ≠ 1 := fun e => same (by rw [e];funext i;simp [rotate])
      simp [s.2.2.1 d hd ne]
    have eq : missing b z = 1 := le_antisymm
      (le_of_not_gt (fun h => no ⟨per,dil,h⟩))
      (apart ((block_wt hb).trans (block_wt hz).symm) (Ne.symm same))
    simp [charge,same,eq]
  unfold pairCost rivals
  rw [sum_filter]
  refine sum_congr rfl fun z hz => ?_
  split
  next h =>
    have ne : z ≠ b := by
      intro e
      have u := h.2.2
      rw [e,missing_self] at u
      norm_num at u
    rw [charge,if_neg ne,sq,mul_assoc]
  next h => exact van hz h

theorem leakage (fail : ¬ Wins x) (hb : b ∈ blocks x) {f : Scalar p}
    (s : SelectorAt b f) :
    f b ^ 2 ≤ ∑ z ∈ rivals x b, (missing b z-1) * f z^2 := by
  rw [← cost_support hb s,← sub_nonpos,← subtract_cost hb]
  exact le_of_not_gt fun pos => fail ⟨b,hb,f,s.1,pos⟩

theorem competition (fail : ¬ Wins x) (hp : Odd p)
    {a : ZMod p} (ha : a ∈ ones x) (g : Good (origin x a)) :
    ∃ q ∈ ones x, ¬ Periodic (origin x q) ∧ ¬ Related a q x ∧
      ∃ d : ZMod p, d ≠ 0 ∧ 1 < missing (origin x a) (rotate (origin x q) d) := by
  obtain ⟨f,s⟩ : ∃ f, SelectorAt (origin x a) f := isolate hp g
  have pos := (sq_pos_of_ne_zero s.2.1).trans_le (leakage fail (present ha) s)
  obtain ⟨z,hz⟩ := nonempty_of_sum_ne_zero pos.ne'
  obtain ⟨h,r⟩ := mem_filter.mp hz
  obtain ⟨q,hq,d,hd,rfl⟩ := factor h
  refine ⟨q,hq,fun t => r.1 (scale_periodic t d),?_,d,hd,r.2.2⟩
  rintro ⟨e,he,eq⟩
  apply r.2.1
  exact ⟨d*e,mul_ne_zero hd he,by rw [← eq]; funext i;simp [rotate,mul_assoc]⟩

assert_kernel_only cost_support
assert_kernel_only leakage
assert_kernel_only competition
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
