import TetraStereo.Combinatorics.UniversalMolResonanceExchangeVariance
import TetraStereo.Combinatorics.UniversalMolResonanceSingletAudit

/-!
# A lower energy trial state at the representative V₆ couplings

The shared vector D is an exact eigenvector. A variational witness
excludes it as a ground state at the displayed zero-field parameters.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
open Finset

def trial := amp (pos 1)
def step (s : Config) := fun e : Edge => 2 * trial (swapAt s e) - trial s

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 12000 in
theorem trial_rows : ip trial trial = 8 ∧ ∀ e ∈ model,
    ip trial (fun s => step s e) = if e ∈ edges (pos 1) then -24 else 0 := by
  decide +kernel

noncomputable section

def expectation (J : Weight) (v : Config → ℤ) :=
  (∑ s, (v s : ℝ) * exchange J v s) / (∑ s, (v s : ℝ)^2)

theorem trial_value (x y z : ℝ) :
    expectation (couplings x y z) trial = -3 * (2*x + z) / 4 := by
  let J := couplings x y z
  have combine (s : Config) (e : Edge) :
      (trial s : ℝ) * (J e * (2 * (trial (swapAt s e) : ℝ) - trial s)) =
      J e * (trial s * (step s e : ℝ)) := by
    unfold step
    push_cast
    ring
  have linear (es : List Edge) (ok : ∀ e ∈ es, e ∈ model) :
      (∑ s, (trial s : ℝ) * (es.map fun e =>
        J e * (2 * (trial (swapAt s e) : ℝ) - trial s)).sum) =
      (es.map fun e => J e * if e ∈ edges (pos 1) then -24 else 0).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,
        ih (fun f hf => ok f (List.mem_cons_of_mem _ hf)),combine,← mul_sum]
      rw [ip_cast trial (fun s => step s e),trial_rows.2 e (ok _ List.mem_cons_self)]
      split_ifs <;> norm_num
  have wt : edges (pos 1) = [(0,1),(2,4),(3,5)] := rfl
  unfold expectation exchange
  simp only [← mul_div_assoc,← sum_div,pow_two,ip_cast trial trial,trial_rows.1]
  rw [linear model (fun _ h => h)]
  simp [wt,J,couplings,model,base,weak,strong]
  ring

theorem below : ip trial trial = 8 ∧
    expectation (couplings 65 7 (3/10)) trial = -3909 / 40 ∧
    expectation (couplings 65 7 (3/10)) trial < expectation (couplings 65 7 (3/10)) D := by
  have val : expectation (couplings 65 7 (3/10)) D = -1379 / 20 := by
    change mean _ = _
    rw [mean_eq,← ((eigen_iff ..).mp (molecular 65 7 (3/10))).2]
    norm_num
  rw [val,trial_value]
  exact ⟨trial_rows.1,by norm_num,by norm_num⟩

assert_kernel_only trial_rows
assert_kernel_only trial_value
assert_kernel_only below
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
