import TetraStereo.Combinatorics.DiamondRotor

/-! # Two rotation choices for a terminal methyl group

The first terminal is the origin, with its carbon neighbour on ray 0.
The lists below record the other carbon in four lattice coordinates,
followed by its carbon-bond index (for a terminal) or hydrogen-bond
index (for a fixed hydrogen). The geometric filtering and completeness
of these lists are separate from the arithmetic checked in this file.
They come from near_leaf_cases and clearance_table in tools/diamond_free.py.
-/

namespace TetraStereo.Combinatorics.DiamondPhase

open DiamondRotor

structure Row where
  a : Int
  b : Int
  c : Int
  d : Int
  ray : Fin 4

def origin : Row := ⟨0, 0, 0, 0, 0⟩

def side (p : Row) : Int := 1 - 2 * (p.a + p.b + p.c + p.d)

def center (p : Row) : Vec :=
  let v := ((D 0).scale p.a).add ((D 1).scale p.b)
  let w := ((D 2).scale p.c).add ((D 3).scale p.d)
  (v.add w).scale 154

def fixed (p : Row) : Position :=
  ⟨(center p).add ((D p.ray).scale (109 * side p)), 1⟩

/-- Positive and negative phases use m = 15 and -15, respectively.
Central inversion exchanges layers and reverses the rotation sense. -/
def phase (positive : Bool) : Fin 41 := if positive then 35 else 5

def methyl (p : Row) (positive : Bool) (j : Fin 4) : Position :=
  let s := side p
  let i := phase (if s = 1 then positive else !positive)
  let h := hydrogen ((center p).scale s) p.ray i j
  ⟨h.num.scale s, h.den⟩

/-- Squared separation in pm² is greater than 195². -/
def Clear (a b : Position) : Prop :=
  let v := (a.num.scale b.den).add (b.num.scale (-a.den))
  let d := a.den * b.den
  3 * 195 * 195 * d * d < v.dot v

instance (a b : Position) : Decidable (Clear a b) := by
  unfold Clear
  infer_instance

/-- Strictly below the scaled staggered cutoff, used to reject a phase. -/
def Short (a b : Position) : Prop :=
  let v := (a.num.scale b.den).add (b.num.scale (-a.den))
  let d := a.den * b.den
  v.dot v < 106968 * d * d

instance (a b : Position) : Decidable (Short a b) := by
  unfold Short
  infer_instance

def terminals : List Row :=
  [⟨1, -1, -1, 1, 1⟩, ⟨1, -1, -1, 1, 2⟩, ⟨1, -1, 0, 0, 1⟩,
   ⟨1, -1, 0, 1, 3⟩, ⟨1, -1, 1, -1, 1⟩, ⟨1, -1, 1, -1, 3⟩,
   ⟨1, -1, 1, 0, 2⟩, ⟨1, 0, -1, 0, 2⟩, ⟨1, 0, -1, 1, 3⟩,
   ⟨1, 0, 0, -1, 3⟩, ⟨1, 0, 1, -1, 2⟩, ⟨1, 1, -1, -1, 2⟩,
   ⟨1, 1, -1, -1, 3⟩, ⟨1, 1, -1, 0, 1⟩, ⟨1, 1, 0, -1, 1⟩,
   ⟨2, -1, 0, 0, 0⟩, ⟨2, 0, -1, 0, 0⟩, ⟨2, 0, 0, -1, 0⟩]

def ordinary : List Row :=
  [⟨1, -1, -1, 1, 0⟩, ⟨1, -1, -1, 1, 3⟩, ⟨1, -1, 0, 0, 0⟩,
   ⟨1, -1, 0, 0, 2⟩, ⟨1, -1, 0, 0, 3⟩, ⟨1, -1, 0, 1, 1⟩,
   ⟨1, -1, 0, 1, 2⟩, ⟨1, -1, 1, -1, 0⟩, ⟨1, -1, 1, -1, 2⟩,
   ⟨1, -1, 1, 0, 1⟩, ⟨1, -1, 1, 0, 3⟩, ⟨1, 0, -1, 0, 0⟩,
   ⟨1, 0, -1, 0, 1⟩, ⟨1, 0, -1, 0, 3⟩, ⟨1, 0, -1, 1, 1⟩,
   ⟨1, 0, -1, 1, 2⟩, ⟨1, 0, 0, -1, 0⟩, ⟨1, 0, 0, -1, 1⟩,
   ⟨1, 0, 0, -1, 2⟩, ⟨1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 2⟩,
   ⟨1, 0, 0, 0, 3⟩, ⟨1, 0, 1, -1, 1⟩, ⟨1, 0, 1, -1, 3⟩,
   ⟨1, 1, -1, -1, 0⟩, ⟨1, 1, -1, -1, 1⟩, ⟨1, 1, -1, 0, 2⟩,
   ⟨1, 1, -1, 0, 3⟩, ⟨1, 1, 0, -1, 2⟩, ⟨1, 1, 0, -1, 3⟩,
   ⟨2, -1, 0, 0, 1⟩, ⟨2, -1, 0, 0, 2⟩, ⟨2, -1, 0, 0, 3⟩,
   ⟨2, 0, -1, 0, 1⟩, ⟨2, 0, -1, 0, 2⟩, ⟨2, 0, -1, 0, 3⟩,
   ⟨2, 0, 0, -1, 1⟩, ⟨2, 0, 0, -1, 2⟩, ⟨2, 0, 0, -1, 3⟩]

def contacts : List Row :=
  [⟨1, -1, 0, 1, 0⟩, ⟨1, -1, 1, 0, 0⟩, ⟨1, 0, -1, 1, 0⟩,
   ⟨1, 0, 1, -1, 0⟩, ⟨1, 1, -1, 0, 0⟩, ⟨1, 1, 0, -1, 0⟩]

theorem phase_value (s : Bool) : m (phase s) = if s then 15 else -15 := by
  cases s <;> decide

theorem methyl_den (p : Row) (s : Bool) (j : Fin 4) :
    0 < (methyl p s j).den := by
  exact den_pos ((center p).scale (side p)) p.ray (phase (if side p = 1 then s else !s)) j

theorem table_sizes :
    terminals.length = 18 ∧ ordinary.length = 39 ∧ contacts.length = 6 := by decide

theorem valid_layers :
    ∀ p ∈ origin :: (terminals ++ ordinary ++ contacts), side p = 1 ∨ side p = -1 := by
  decide +kernel

/-- Both choices on each methyl group can be made independently. -/
theorem terminal_clear :
    ∀ p ∈ terminals, ∀ s t : Bool, ∀ j k : Fin 4, j ≠ 0 → k ≠ p.ray →
      Clear (methyl origin s j) (methyl p t k) := by
  decide +kernel

theorem ordinary_clear :
    ∀ p ∈ ordinary, ∀ s : Bool, ∀ j : Fin 4, j ≠ 0 →
      Clear (methyl origin s j) (fixed p) := by
  decide +kernel

/-- At each listed face contact one phase works for all three rays.
The opposite phase has a pair strictly below the staggered cutoff. -/
theorem contact_choice :
    ∀ p ∈ contacts, ∃ s : Bool,
      (∀ j : Fin 4, j ≠ 0 → Clear (methyl origin s j) (fixed p)) ∧
      (∃ k : Fin 4, k ≠ 0 ∧ Short (methyl origin (!s) k) (fixed p)) := by
  decide +kernel

assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.phase_value
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.methyl_den
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.table_sizes
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.valid_layers
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.terminal_clear
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.ordinary_clear
assert_kernel_only TetraStereo.Combinatorics.DiamondPhase.contact_choice

end TetraStereo.Combinatorics.DiamondPhase
