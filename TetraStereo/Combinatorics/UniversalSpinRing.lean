import TetraStereo.Combinatorics.UniversalSpinNetwork

/-!
# The eight-site experiment with its actual decoder

Both the ring weights and reflection action are fixed here. The two
parameters are arbitrary real numbers. This proves an exact test for
all triples of controls. The values of the crossings in the experiment
are a separate polynomial calculation.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice.Ring
open Equiv Network

abbrev Site := Fin 8
abbrev Mirror := Multiplicative (ZMod 2)

def flip : Perm Site := ⟨fun i => -i,fun i => -i,neg_neg,neg_neg⟩

def move (x : Mirror) : Perm Site := if x.toAdd = 0 then 1 else flip

def symmetry : Mirror →* Perm Site where
  toFun := move
  map_one' := by rfl
  map_mul' x y := by
    apply Equiv.ext
    intro i
    exact (by decide : ∀ x y i, move (x * y) i = move x (move y i)) x y i

def part (i j : Site) : ℕ :=
  if i+1 = j ∨ j+1 = i then 1 else
  if (i = 0 ∧ (j = 2 ∨ j = 6)) ∨ (j = 0 ∧ (i = 2 ∨ i = 6)) then 2 else
  if (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) then 3 else
  if (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) then 4 else 0

def strength (t k : ℝ) : ℕ → ℝ
  | 1 => 1
  | 2 => 2
  | 3 => k
  | 4 => t
  | _ => 0

/-- The operator sums over ordered pairs. Each rim bond has weight one
and the four extra bonds 02,06,26,35 have weights 2,2,k,t. -/
def J (t k : ℝ) : Coupling Site := fun i j => strength t k (part i j) / 2

theorem invariant (t k : ℝ) : SymmetricWeights symmetry (J t k) := by
  intro x i j
  have e : ∀ x i j, part (symmetry x i) (symmetry x j) = part i j := by decide
  rw [J,J,e]

def reflection : Mirror := Multiplicative.ofAdd 1

theorem mirror_action (i : Site) : symmetry reflection i = -i := by
  change move reflection i = _
  rw [move,if_neg (by decide)]
  rfl

/-- Recovery at the identity and at reflection, also at ties. -/
theorem ground_character (t k : ℝ) (g : Mirror) (E z : ℂ) :
    (bonds (J t k)).characterAt decoder32 (symmetry g) E z ↔
    E = energy (J t k) ∧ character symmetry (J t k) (invariant t k) g = z :=
  reconstruct_character decoder32 symmetry _ (invariant t k) g E z

/-- No hypotheses, even on the order of the three controls. Substitute
t = 1, 3/2, 2 and k = 1/2 or 1 for the paired experiments. -/
theorem singlet_return (a b d k : ℝ) :
    detected decoder32 (spin Site) (bonds (J a k)) (bonds (J b k))
      (bonds (J d k)) symmetry 0 ↔
    Concealed (system symmetry (J a k) (invariant a k))
      (system symmetry (J b k) (invariant b k))
      (system symmetry (J d k) (invariant d k)) 0 :=
  eight_sites symmetry _ _ _ (invariant a k) (invariant b k) (invariant d k) 0

assert_kernel_only mirror_action
assert_kernel_only invariant
assert_kernel_only ground_character
assert_kernel_only singlet_return

end TetraStereo.Combinatorics.SpinReturn.Lattice.Ring
