import TetraStereo.Gaussian.ScalarCopiesSupport
import TetraStereo.Gaussian.ScalarMixTripleScores

/-!
# Graviterra — conjugacy in the three-component family

The label none denotes the shear, and the other two labels denote
the two integer actions. Component multiplicities may change.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

theorem SplitsAt.component {s : Finset I} {X Y : V I u hu →+ V I u hu} (h : SplitsAt s X Y)
    {i : I} (hi : i ∈ s) (x : V I u hu) :
    broadcast u hu i (X x) = Y (broadcast u hu i x) := by
  rw [← at_mask u hu (X x) hi,← h.fwd,← show Y (broadcast u hu i (mask u hu s x)) =
    broadcast u hu i (Y (mask u hu s x)) from h.unif _ _,at_mask u hu x hi]

def colour (s t : Finset I) (i : I) : Option Bool :=
  if i ∈ t then some true else if i ∈ s then some false else none

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "B" => broadcast u hu

def letter : Option Bool → W → W
  | none => shear (Copies n) u hu
  | some true => twice _
  | some false => id

theorem letter_graph (b) :
    (ambient (model (Copies n) u hu)).alg.has (ScalarTerms.graph (letter n u hu b)) := by
  cases b with
  | none => exact (reference n u hu).graph
  | some k =>
    cases k
    · exact (ambient _).alg.diag
    exact (raw n u hu).inside (twice_old (raw n u hu).linear)

omit [Module ℚ (V (Copies n) u hu)] in
theorem triple_component (dis : Disjoint s t) (i : Copies n) (x : W) :
    B i (tripleAction u hu s t x) = letter n u hu (colour s t i) (B i x) := by
  unfold colour
  split
  · rename_i h
    exact (triple_second u hu s t).component h x
  rename_i ht
  split
  · rename_i h
    exact (triple_first u hu s t dis).component h x
  rename_i hs
  exact (triple_rest u hu s t).component (i := i) (by simp [hs,ht]) x

theorem triple_similar (dis : Disjoint s t) (dis' : Disjoint r w)
    (h : Set.range (colour s t) = Set.range (colour r w)) :
    Similar (tripleAction u hu s t) (tripleAction u hu r w) :=
  by_support (letter_graph n u hu) (triple_component n u hu dis) (triple_component n u hu dis') h

#print axioms SplitsAt.component
#print axioms letter_graph
#print axioms triple_component
#print axioms triple_similar

end Graviterra.Gaussian.Cycle
end
