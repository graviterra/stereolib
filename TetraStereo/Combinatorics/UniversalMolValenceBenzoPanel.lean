import TetraStereo.Combinatorics.UniversalMolValenceSpinPanel
import TetraStereo.Combinatorics.UniversalMolValenceBenzoSource
import TetraStereo.Combinatorics.UniversalMolResonanceBenzoChain

/-!
# One source, one three-term state, and a 28-bit decoder

The reference bits are computed from pair components and proved to agree
with the exact probability comparisons. No spin histogram or external
measurement is assumed in the replay.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Chain
open Equiv Valence

def questions := SpinSource.panel source 14

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
theorem size :
    questions.length = 28 ∧ (4,5) ∈ questions ∧ (2,11) ∈ questions := by
  decide +kernel

def bit (j k : Site) :=
  pq.label j == pq.label k || pr.label j == pr.label k || qr.label j == qr.label k

theorem exact_bit (j k : Site) : bit j k = true ↔ mismatch j k < 1/2 := by
  by_cases h : j = k
  · subst k
    have zero (A B : Perm Site) : entry A B (differing j j) = 0 := by
      rw [entry_eq]
      simp [differing]
    simp [bit,mismatch,many,zero]
  rw [formula j k h]
  simp only [bit,Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> simp_all <;> norm_num

theorem from_source : ∀ t, SpinSource.Matches source (drawings t) := by
  obtain ⟨p,q,r,_⟩ := four_placements
  intro t
  fin_cases t
  · exact p
  · exact q
  · exact r

theorem verified (z : Site → Bool) :
    SpinSource.accepts questions bit z = true ↔ Rebuild.Shared drawings (fun _ => 1) z :=
  SpinSource.decode drawings (fun _ => 1) (by simp) ⟨0,one_ne_zero⟩
    (fun t _ => from_source t) bit (fun j k _ => exact_bit j k) z

def family (A : Perm Site) : Fin 3 → Perm Site := ![P,Q,A]

variable (A : Perm Site) (a : Fin 3 → ℝ)

theorem common_iff (nz : ∀ t, a t ≠ 0) (z : Site → Bool) :
    Rebuild.Shared (family A) a z ↔ z ∘ P = z ∘ A ∧ z ∘ P = z ∘ Q := by
  constructor
  · exact fun h => ⟨h 0 2 (nz 0) (nz 2),h 0 1 (nz 0) (nz 1)⟩
  rintro ⟨hr,hq⟩
  have same (t : Fin 3) : z ∘ family A t = z ∘ P := by
    fin_cases t
    · rfl
    · exact hq.symm
    · exact hr.symm
  exact fun t u _ _ => (same t).trans (same u).symm

theorem triple (z : Site → Bool) :
    SpinSource.accepts questions bit z = true ↔ z ∘ P = z ∘ R ∧ z ∘ P = z ∘ Q :=
  (verified z).trans (common_iff R (fun _ => 1) (by simp) z)

theorem count_verified :
    (Finset.univ.filter fun z : Site → Bool => SpinSource.accepts questions bit z).card = 4 := by
  simp_rw [triple]
  exact count pqr

assert_kernel_only size
assert_kernel_only exact_bit
assert_kernel_only from_source
assert_kernel_only verified
assert_kernel_only common_iff
assert_kernel_only triple
assert_kernel_only count_verified
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Chain
