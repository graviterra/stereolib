import TetraStereo.Combinatorics.UniversalPathHydrogen
import TetraStereo.Combinatorics.UniversalPathTranscriptLift

/-! # Local hydrogen exchange in reflected carbon windows

An ideal arm depends only on the center and two neighboring carbons.
Reflecting those three through the horizontal plane reverses the cross
product. Exchanging the two arms compensates exactly. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
open HexagonStrip Atlas.Height Reach
noncomputable section

variable {I : Type}

def turn (v : V) : V := !₂[v 0,v 1,-v 2]

theorem turn_twice (v : V) : turn (turn v) = v := by
  ext i
  fin_cases i <;> simp [turn]

theorem turn_sq (v w : V) : ‖turn v - turn w‖^2 = ‖v-w‖^2 := by
  rw [Transcript.xyz,Transcript.xyz]
  simp [turn]
  ring

theorem turn_sub (v w : V) : turn (v-w) = turn v-turn w := by
  ext i
  fin_cases i <;> simp [turn,sub_eq_add_neg]; abel

theorem turn_add (v w : V) (r : ℝ) : turn (v+r • w) = turn v+r • turn w := by
  ext i
  fin_cases i <;> simp [turn]; ring

theorem turn_ray (u v : V) (e : Bool) :
    Cycle.ray (turn u) (turn v) (!e) = turn (Cycle.ray u v e) := by
  ext i
  cases e <;> fin_cases i <;> simp [Cycle.ray,turn,cp] <;> ring

abbrev Atom (I : Type) := I × Option Bool

def swap (b : Bool) (x : Atom I) : Atom I :=
  (x.1, x.2.map fun e => if b then !e else e)

theorem swap_twice (b : Bool) (x : Atom I) : swap b (swap b x) = x := by
  rcases x with ⟨i,_|e⟩ <;> cases b <;> simp [swap]

variable (l r : I → I)

def uses (x : Atom I) (i : I) :=
  x.1 = i ∨ x.2 ≠ none ∧ (l x.1 = i ∨ r x.1 = i)

def atoms (p : I → V) (ρ : ℝ) : Atom I → V
  | (i,none) => p i
  | (i,some e) => p i + ρ • Cycle.ray (p (l i)-p i) (p (r i)-p i) e

def change (b : Bool) (v : V) := if b then turn v else v

theorem swap_coord {p q : I → V} (x : Atom I) (ρ : ℝ) (b : Bool)
    (ok : ∀ i, uses l r x i → q i = change b (p i)) :
    atoms l r q ρ (swap b x) = change b (atoms l r p ρ x) := by
  rcases x with ⟨i,_|e⟩
  · exact ok i (.inl rfl)
  have L := ok (l i) (.inr ⟨by simp,.inl rfl⟩)
  have R := ok (r i) (.inr ⟨by simp,.inr rfl⟩)
  have C := ok i (.inl rfl)
  cases b <;> simp [atoms,swap,L,R,C,change,turn_add,← turn_sub,turn_ray]

def Patch (l r : I → I) (p q : I → V) (W : Set (Atom I)) (ρ : ℝ) :=
  ∃ b, ∀ x ∈ W, ∀ y ∈ W,
    table (atoms l r p ρ) x y = table (atoms l r q ρ) (swap b x) (swap b y)

theorem patch_of_one {p q : I → V} (W : Set (Atom I)) (ρ : ℝ) (b : Bool)
    (ok : ∀ x ∈ W, ∀ i, uses l r x i → q i = change b (p i)) :
    Patch l r p q W ρ := by
  refine ⟨b,fun x hx y hy => ?_⟩
  rw [table,table,swap_coord l r x ρ b (ok _ hx),swap_coord l r y ρ b (ok _ hy)]
  cases b
  · rfl
  exact (turn_sq _ _).symm

def flipped (p : I → V) (f : I → Bool) (i : I) := change (f i) (p i)

theorem patch {p : I → V} (f g : I → Bool) (W : Set (Atom I)) (ρ : ℝ)
    (isolated : ∀ x ∈ W, ∀ y ∈ W, ∀ i j, uses l r x i → uses l r y j →
      p i 2 ≠ 0 → p j 2 ≠ 0 → i = j) :
    Patch l r (flipped p f) (flipped p g) W ρ := by
  have flat (i) (h : p i 2 = 0) (b : Bool) : change b (p i) = p i := by
    cases b
    · rfl
    ext k
    fin_cases k <;> simp [change,turn,h]
  by_cases ex : ∃ x ∈ W, ∃ i, uses l r x i ∧ p i 2 ≠ 0
  · obtain ⟨x,hx,i,hi,off⟩ := ex
    apply patch_of_one l r W ρ (f i ^^ g i)
    intro y hy j hj
    by_cases hz : p j 2 = 0
    · simp only [flipped,flat j hz]
    obtain rfl := isolated x hx y hy i j hi hj off hz
    unfold flipped
    cases f i <;> cases g i <;> simp [change,turn_twice]
  apply patch_of_one l r W ρ false
  intro x hx i hi
  have hz : p i 2 = 0 := Classical.byContradiction fun h => ex ⟨x,hx,i,hi,h⟩
  simp only [flipped,flat i hz]

assert_kernel_only turn_ray
assert_kernel_only swap_twice
assert_kernel_only swap_coord
assert_kernel_only patch
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Exchange
