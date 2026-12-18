import TetraStereo.Combinatorics.FourLawXBrake

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

/-- At any prime, more than a quarter of the nonzero steps fixing
one center guarantee amplification and six-site reconstruction. -/
theorem quarter (K : Projector x) (L : Projector (flip x))
    (c : ZMod p) (h : p-1 < 4*(symmetries x c).card) :
    (∃ i, ∀ j ≥ i, joint K L j < joint K L (j+1)) ∧
    ∀ w, parityCounts 6 x = parityCounts 6 w ↔ x ∈ views w := by
  rcases dichotomy K L with d|d
  · exact False.elim (((precise x).mpr (large_symmetry c h)).ne_empty d.2)
  exact d.2.2

def Constrained (x : Word p) :=
  AllReplicated x ∧
  (∀ c, 4*(symmetries x c).card ≤ p-1) ∧
  ∀ a ∈ ones x, Good (origin x a) →
    (rivals x (origin x a)).Nonempty ∧
    ∀ f, SelectorAt (origin x a) f →
      f (origin x a)^2 ≤
        ∑ z ∈ rivals x (origin x a), (missing (origin x a) z - 1) * f z^2

theorem constrained (h : Stalled x) : Constrained x := by
  have bad := (not_or.mp h).1
  have hp : Odd p := (Fact.out : p.Prime).odd_of_ne_two (fun e =>
    h (through_thirteen (by omega) x))
  refine ⟨(replicated_iff x).mpr bad,four_fans h,?_⟩
  intro a ha g
  have q := fun f (s : SelectorAt (origin x a) f) => leakage bad (present ha) s
  obtain ⟨f,s⟩ : ∃ f, SelectorAt (origin x a) f := isolate hp g
  exact ⟨nonempty_of_sum_ne_zero ((sq_pos_of_ne_zero s.2.1).trans_le (q f s)).ne',q⟩

theorem boundary :
    6 < orderAt p ↔ ∃ x y : Word p, parityCounts 6 x = parityCounts 6 y ∧ x ∉ views y ∧
      Constrained x ∧ Constrained (flip x) ∧ Constrained y ∧ Constrained (flip y) := by
  rw [single_replica_obstruction]
  constructor
  · rintro ⟨x,y,t,bad,a,b,c,d⟩
    have s : Stalled x := not_or.mpr ⟨(replicated_iff x).mp a,(replicated_iff _).mp b⟩
    have q : Stalled y := not_or.mpr ⟨(replicated_iff y).mp c,(replicated_iff _).mp d⟩
    exact ⟨x,y,t,bad,constrained s,constrained (stalled_flip s),
      constrained q,constrained (stalled_flip q)⟩
  rintro ⟨x,y,t,bad,a,b,c,d⟩
  exact ⟨x,y,t,bad,a.1,b.1,c.1,d.1⟩

/-- The enclosure hypotheses are independently checked by the
finite calculation. Only the implication is asserted here. -/
theorem reversal29 (v : Word 29) (K : Projector v) (L : Projector (flip v))
    (r : capacity v = 224) (s : capacity (flip v) = 378)
    (a : joint K L 1 < 5992/10)
    (b : 5996/10 < joint K L 2) (d : joint K L 2 < 5999/10)
    (e : 6033/10 < joint K L 3) :
    joint K L 1 < joint K L 0 ∧ joint K L 2 < joint K L 0 ∧
    joint K L 0 < joint K L 3 ∧
    (∀ i ≥ 1, joint K L i < joint K L (i+1)) ∧
    ∀ w, parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  haveI : Fact (Nat.Prime 29) := ⟨by decide⟩
  have u : joint K L 0 = 602 := by rw [joint_start,r,s];norm_num
  have g : joint K L 1 < joint K L 2 := by linarith
  exact ⟨by linarith,by linarith,by linarith,rising_forever K L g,
    six_of_increase K L (by decide : 1 ≤ 2) g⟩

assert_kernel_only isolate
assert_kernel_only at_most_three
assert_kernel_only exact_family
assert_kernel_only lower
assert_kernel_only family_deadline
assert_kernel_only coset_six
assert_kernel_only coset_amplifies
assert_kernel_only competition
assert_kernel_only quarter
assert_kernel_only rank_forecast
assert_kernel_only full_rank_exact
assert_kernel_only turn_by_rank
assert_kernel_only braking
assert_kernel_only turn29
assert_kernel_only reversal29
assert_kernel_only constrained
assert_kernel_only boundary
#print axioms quarter
#print axioms reversal29
#print axioms boundary
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
