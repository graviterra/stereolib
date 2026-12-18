import TetraStereo.Combinatorics.FourLawWReturn

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

def totalReturn (t : ℝ) (j : ℕ) : ℝ :=
  ∑ b ∈ blocks x, walk K b t (K.P b) (2*j) b

theorem total_mass (t : ℝ) (j : ℕ) :
    totalReturn K t j = ∑ b ∈ blocks x, mass x (walk K b t (K.P b) j) :=
  sum_congr rfl fun _ hb => return_mass K hb _ _

theorem unique_on_blocks (L : Projector x) (hb : b ∈ blocks x) {z : Word n}
    (hz : z ∈ blocks x) : K.P b z = L.P z b := by
  rw [← L.rep z hz _ (K.cost b),swap,K.rep b hb _ (L.cost z)]

theorem initial (t : ℝ) : totalReturn K t 0 = capacity x := by
  obtain ⟨F,h,o,rep⟩ := full_basis x
  rw [← trace h]
  refine sum_congr rfl fun b hb => ?_
  exact unique_on_blocks K ⟨kernel F,kernel_cost o,rep⟩ hb hb

theorem total_growth (ht : 0 < t) (ok : t * (wt x - 2) ≤ 1) (win0 : Wins x)
    (R : ℝ) : ∃ j, R < totalReturn K t j := by
  obtain ⟨b,hb,f,o,pos⟩ := win0
  obtain ⟨j,hj⟩ := escape K hb (safe_step hb ht.le ok) ht o pos R
  refine ⟨j,?_⟩
  rw [total_mass]
  exact hj.trans_le (single_le_sum
    (f := fun z => mass x (walk K z t (K.P z) j)) (fun _ _ => mass_nonneg _ _) hb)

theorem declining (ht : 0 < t) (ok : t * (wt x - 2) ≤ 1) (bad : ¬ Wins x) :
    Antitone (totalReturn K t) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [total_mass,total_mass]
  refine sum_le_sum fun b hb => ?_
  have lo (i) : scoreAt x b (walk K b t (K.P b) i) ≤ 0 :=
    le_of_not_gt fun pos => bad ⟨b,hb,_,walk_cost K _ _ (K.cost b) i,pos⟩
  exact contracts K (safe_step hb ht.le ok) ht.le _ (lo j) (lo (j+1))

theorem total_iff (ht : 0 < t) (ok : t * (wt x - 2) ≤ 1) :
    Wins x ↔ ∃ j, (capacity x : ℝ) < totalReturn K t j := by
  refine ⟨fun w => total_growth K ht ok w _,?_⟩
  rintro ⟨j,h⟩
  by_contra bad
  exact h.not_ge ((declining K ht ok bad (Nat.zero_le j)).trans_eq (initial K t))

/-- An increase anywhere in this one sequence is decisive. -/
theorem any_increase (ht : 0 < t) (ok : t * (wt x - 2) ≤ 1) :
    Wins x ↔ ∃ j, totalReturn K t j < totalReturn K t (j+1) := by
  constructor
  · intro h
    by_contra! no
    obtain ⟨j,hi⟩ := (total_iff K ht ok).mp h
    exact hi.not_ge ((antitone_nat_of_succ_le no (Nat.zero_le j)).trans_eq (initial K t))
  rintro ⟨j,h⟩
  exact Classical.byContradiction fun bad => h.not_ge (declining K ht ok bad (Nat.le_succ j))

assert_kernel_only initial
assert_kernel_only total_iff
assert_kernel_only any_increase
#print axioms total_iff

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
