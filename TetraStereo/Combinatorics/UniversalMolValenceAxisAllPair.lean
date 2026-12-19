import TetraStereo.Combinatorics.UniversalMolValenceAxisTilt

/-!
# Geometry at a double bond without an assigned direction

An unspecified double bond still has to fit one angular sector, using
the same coordinates for both branches. The two alternatives refer
to the selected pair of carriers, even if neither endpoint is a
stereogenic centre. No name or priority label is assigned here.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap)

variable {α : Type} {n : ℕ}

def Reading (q : ℚ) (p : Fin n → V) (a b : Wing n) (g : Geometry) : Prop :=
  Tilt.Possible q g (p b.root-p a.root) (p a.fst-p a.root) (p b.fst-p b.root)
    (a.snd.map fun i => p i-p a.root) (b.snd.map fun i => p i-p b.root)

def Check (q : ℚ) (p : Fin n → V) (a b : Wing n) : Prop :=
  Tilt.Check q p a b ∧ ∃ g, Reading q p a b g

theorem specified (q : ℚ) (p : Fin n → V) {a b : Wing n} {x y : Bool}
    (hx : a.up = some x) (hy : b.up = some y) :
    Check q p a b ↔ Reading q p a b (reading x y) := by
  constructor
  · exact fun h => h.1 x y hx hy
  intro h
  refine ⟨?_,reading x y,h⟩
  simpa [Tilt.Check,hx,hy] using h

theorem missing (q : ℚ) (p : Fin n → V) {a b : Wing n}
    (h : a.up = none ∨ b.up = none) :
    Check q p a b ↔ Reading q p a b .E ∨ Reading q p a b .Z := by
  have free : Tilt.Check q p a b := by
    rcases h with ha|hb
    · simp [Tilt.Check,ha]
    simp [Tilt.Check,hb]
  rw [Check,and_iff_right free]
  constructor
  · rintro ⟨g,hg⟩
    cases g <;> first | exact Or.inl hg | exact Or.inr hg
  rintro (he|hz)
  · exact ⟨.E,he⟩
  exact ⟨.Z,hz⟩

def branch (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) (g : Geometry) : Formula α :=
  Tilt.visibleTest q g
    (minus (w b.root) (w a.root)) (minus (w a.fst) (w a.root))
    (minus (w b.fst) (w b.root)) (a.snd.map fun i => minus (w i) (w a.root))
    (b.snd.map fun i => minus (w i) (w b.root))

def test (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) : Formula α :=
  match a.up,b.up with
  | some x,some y => branch q w a b (reading x y)
  | _,_ => .or (branch q w a b .E) (branch q w a b .Z)

theorem branch_iff (ρ : α → ℝ) (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) (g : Geometry) :
    (branch q w a b g).Holds ρ ↔ Reading q (fun i => Vec.realize ρ (w i)) a b g := by
  simp [branch,Reading,Tilt.visibleTest_iff,Option.map_map,Function.comp_def]

theorem test_iff (ρ : α → ℝ) (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) :
    (test q w a b).Holds ρ ↔ Check q (fun i => Vec.realize ρ (w i)) a b := by
  cases ha : a.up <;> cases hb : b.up
  · simp [test,ha,hb,branch_iff,missing q _ (a := a) (b := b) (.inl ha)]
  · simp [test,ha,hb,branch_iff,missing q _ (a := a) (b := b) (.inl ha)]
  · simp [test,ha,hb,branch_iff,missing q _ (a := a) (b := b) (.inr hb)]
  · simp [test,ha,hb,branch_iff,specified q _ ha hb]

assert_kernel_only specified
assert_kernel_only missing
assert_kernel_only branch_iff
assert_kernel_only test_iff

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All
