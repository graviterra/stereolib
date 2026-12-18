import TetraStereo.Combinatorics.UniversalMolResonancePhaseData

/-!
# Checking all 64 spin columns

The spin Casimir on six sites is the sum of the fifteen transpositions
minus three times the identity. The first twelve edges form the V₆ model.
The integer certificates cover each magnetic copy of each block.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

open SingletWitness

def pairs : List Edge := model ++ [(0,3),(1,4),(2,5)]

def spinSqZ (v : Config → ℤ) (s : Config) : ℤ :=
  (pairs.map fun e => v (swapAt s e)).sum - 3 * v s

def spinValue (i : Idx) : ℤ :=
  let t : ℤ := (spin i.1.1).val
  t * (t + 1)

def imageZ (A : (b : Block) → Fin (dim b) → Fin (dim b) → ℤ)
    (i : Idx) (s : Config) : ℤ :=
  ∑ j, A i.1.1 j i.2 * col ⟨i.1,j⟩ s

def Checks (i : Idx) (s : Config) : Prop :=
  twiceMz s * col i s = 2 * mag i.1 * col i s ∧
  spinSqZ (col i) s = spinValue i * col i s ∧
  9 * block strong (col i) s = imageZ cx i s ∧
  9 * block base (col i) s = imageZ cy i s ∧
  9 * block weak (col i) s = imageZ cz i s

instance (i : Idx) (s : Config) : Decidable (Checks i s) := by
  unfold Checks
  infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

private theorem ck0 : ∀ (m : Magnetic 0) (j : Fin (dim 0)) s,
    Checks ⟨⟨0,m⟩,j⟩ s := by decide +kernel

private theorem ck1 : ∀ (m : Magnetic 1) (j : Fin (dim 1)) s,
    Checks ⟨⟨1,m⟩,j⟩ s := by decide +kernel

private theorem ck2 : ∀ (m : Magnetic 2) (j : Fin (dim 2)) s,
    Checks ⟨⟨2,m⟩,j⟩ s := by decide +kernel

private theorem ck3 : ∀ (m : Magnetic 3) (j : Fin (dim 3)) s,
    Checks ⟨⟨3,m⟩,j⟩ s := by decide +kernel

private theorem ck4 : ∀ (m : Magnetic 4) (j : Fin (dim 4)) s,
    Checks ⟨⟨4,m⟩,j⟩ s := by decide +kernel

private theorem ck5 : ∀ (m : Magnetic 5) (j : Fin (dim 5)) s,
    Checks ⟨⟨5,m⟩,j⟩ s := by decide +kernel

private theorem ck6 : ∀ (m : Magnetic 6) (j : Fin (dim 6)) s,
    Checks ⟨⟨6,m⟩,j⟩ s := by decide +kernel

private theorem ck7 : ∀ (m : Magnetic 7) (j : Fin (dim 7)) s,
    Checks ⟨⟨7,m⟩,j⟩ s := by decide +kernel

private theorem ck8 : ∀ (m : Magnetic 8) (j : Fin (dim 8)) s,
    Checks ⟨⟨8,m⟩,j⟩ s := by decide +kernel

private theorem ck9 : ∀ (m : Magnetic 9) (j : Fin (dim 9)) s,
    Checks ⟨⟨9,m⟩,j⟩ s := by decide +kernel

private theorem ck10 : ∀ (m : Magnetic 10) (j : Fin (dim 10)) s,
    Checks ⟨⟨10,m⟩,j⟩ s := by decide +kernel

private theorem ck11 : ∀ (m : Magnetic 11) (j : Fin (dim 11)) s,
    Checks ⟨⟨11,m⟩,j⟩ s := by decide +kernel

private theorem ck12 : ∀ (m : Magnetic 12) (j : Fin (dim 12)) s,
    Checks ⟨⟨12,m⟩,j⟩ s := by decide +kernel

private theorem ck13 : ∀ (m : Magnetic 13) (j : Fin (dim 13)) s,
    Checks ⟨⟨13,m⟩,j⟩ s := by decide +kernel

theorem all_checks (i : Idx) (s : Config) : Checks i s := by
  obtain ⟨⟨b,m⟩,j⟩ := i
  fin_cases b
  · exact ck0 m j s
  · exact ck1 m j s
  · exact ck2 m j s
  · exact ck3 m j s
  · exact ck4 m j s
  · exact ck5 m j s
  · exact ck6 m j s
  · exact ck7 m j s
  · exact ck8 m j s
  · exact ck9 m j s
  · exact ck10 m j s
  · exact ck11 m j s
  · exact ck12 m j s
  · exact ck13 m j s

assert_kernel_only all_checks

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
