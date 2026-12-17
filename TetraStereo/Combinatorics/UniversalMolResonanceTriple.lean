import TetraStereo.Combinatorics.UniversalMolResonanceReadHull

/-!
# A third matching as a reference

An event on one side of the bipartition probes the simultaneous
support of three drawings through a superposition of just two.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Triple
open Equiv Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def number (P Q R : I → I) : ℕ :=
  #{z : I → Bool | z ∘ P = z ∘ R ∧ z ∘ P = z ∘ Q}

def panelCounts (P Q R : I → I) :=
  (number P Q Q, number P R R, number Q R R, number P Q R)

variable (P Q R : Perm I)

noncomputable def joint := (number P Q R : ℝ) / Fintype.card (I → Bool)

theorem triple_entry : entry P R (compatible P Q) = joint P Q R := by
  rw [entry_eq,joint,number]
  simp only [compatible,← ite_and,sum_boole]

theorem pair_entry : overlap P Q = joint P Q Q := by
  rw [overlap,entry_eq,joint,number]
  simp only [sum_boole,and_self]

noncomputable def probe :=
  read (overlap P R) (diagonal P R (compatible P Q)) 1 1

theorem probe_eq :
    probe P Q R = (overlap P Q + joint P Q R) / (1 + overlap P R) := by
  have s : 0 < overlap P R := by rw [overlap_components]; positivity
  rw [probe,diagonal,compatible_base,compatible_base,triple_entry]
  simp only [read,mass]
  field_simp
  ring

theorem recover :
    joint P Q R = (1 + overlap P R) * probe P Q R - overlap P Q := by
  have s : 0 < overlap P R := by rw [overlap_components]; positivity
  rw [probe_eq]
  field_simp
  ring

assert_kernel_only triple_entry
assert_kernel_only pair_entry
assert_kernel_only probe_eq
assert_kernel_only recover
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Triple
