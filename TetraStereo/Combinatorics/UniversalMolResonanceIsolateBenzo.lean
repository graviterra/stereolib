import TetraStereo.Combinatorics.UniversalMolResonanceIsolateSupport
import TetraStereo.Combinatorics.UniversalMolValenceSpinPanel
import TetraStereo.Combinatorics.UniversalMolResonanceBenzoData

/-!
# Every source-matched benzo[a]coronene contributor is identifiable

The two-degeneracy certificate checks three vertex layers directly
on the aromatic edges of the parsed source, independently of the
runtime count of placements. Arbitrary real expansion coefficients
may have either sign. Each contributor is used at most once.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
open Equiv Finset Valence.SpinSource

abbrev Carbon := Fin 14

def bond (i j : Carbon) : Prop := pair i j ∈ aromaticKeys Benzo.source

instance : DecidableRel bond := fun i j =>
  inferInstanceAs (Decidable (pair i j ∈ aromaticKeys Benzo.source))

def rightRank : Carbon → ℕ := ![2,2,2,1,0,0,1,0,0,1,0,0,1,0]
def leftRank : Carbon → ℕ := ![2,2,2,1,0,0,1,0,1,0,0,1,0,0]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem benzo_sparse : Sparse bond := by
  apply of_ranks bond rightRank leftRank <;> decide +kernel

theorem benzo_unique {T : Type*} [Fintype T] (P : T → Perm Carbon)
    (matched : ∀ t, Valence.SpinSource.Matches Benzo.source (P t)) (inj : Function.Injective P)
    (a b : T → ℝ)
    (same : ∀ z w, (∑ u, a u * amp (P u) z w) = ∑ u, b u * amp (P u) z w) :
    a = b :=
  signed_unique bond benzo_sparse P (fun t i => edge_of_matches (matched t) i) inj a b same

/-- It even suffices to know which full spin configurations have
zero amplitude. Squaring or multiplying by a nonzero normalizing
factor preserves this zero pattern. -/
theorem benzo_shared_unique {T U : Type*} [Fintype T] [Fintype U]
    (P : T → Perm Carbon) (Q : U → Perm Carbon)
    (left : ∀ t, Valence.SpinSource.Matches Benzo.source (P t))
    (right : ∀ u, Valence.SpinSource.Matches Benzo.source (Q u))
    (pi : Function.Injective P) (qi : Function.Injective Q)
    (a : T → ℝ) (b : U → ℝ)
    (same : ∀ z w, (∑ t, a t * amp (P t) z w) = 0 ↔ (∑ u, b u * amp (Q u) z w) = 0)
    (z : Carbon → Bool) : Rebuild.Shared P a z ↔ Rebuild.Shared Q b z :=
  shared_unique benzo_sparse (fun t i => edge_of_matches (left t) i)
    (fun u i => edge_of_matches (right u) i) pi qi same z

assert_kernel_only benzo_sparse
assert_kernel_only benzo_shared_unique
assert_kernel_only benzo_unique
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
