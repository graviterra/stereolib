import TetraStereo.Combinatorics.UniversalMolIdealMichelData

/-! # Sign certificates in microångström coordinates

At index i take edges i,i+1,i+2. The plane comparison is centered on
edge i+1. Symmetrizing the volume matters because mixed determinants
of the two minima can have the wrong sign in isolation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel

def hand : Fin 16 → ℤ := ![1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def planes : Fin 16 → ℤ := ![1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,-1,-1]

def snapshot : Fin 3 → Points := ![reactant,transition,product]

def triple (i : Fin 16) (a b c : Fin 3) :=
  idet (iedge (snapshot a) i) (iedge (snapshot b) (i+1)) (iedge (snapshot c) (i+2))

def polar (i : Fin 16) (a b c : Fin 3) :=
  triple i a b c + triple i a c b + triple i b a c +
  triple i b c a + triple i c a b + triple i c b a

def normals (i : Fin 16) (a b c d : Fin 3) :=
  pair (iedge (snapshot a) i) (iedge (snapshot b) (i+1))
    (iedge (snapshot c) (i+1)) (iedge (snapshot d) (i+2))

set_option maxHeartbeats 4000000 in
theorem polar_cert : ∀ i a b c, 0 < hand i * polar i a b c := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem normals_cert : ∀ i a b c d, 0 < planes i * normals i a b c d := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem legs : ∀ i, Strong reactant transition i (hand i) (planes i) ∧
    Strong transition product i (hand i) (planes i) := by
  unfold Strong
  decide +kernel

assert_kernel_only polar_cert
assert_kernel_only normals_cert
assert_kernel_only legs
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
