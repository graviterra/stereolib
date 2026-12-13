import TetraStereo.KernelOnly

/-! # Discrete methyl rotations at a shared diamond vacancy

Coordinates are measured in pm multiplied by √3. The only inputs are
the listed local frames and independently chosen grid angles. Comparisons
are exact integer inequalities after clearing the positive denominators.
No claim about interpolation is made here.
-/

namespace TetraStereo.Combinatorics.DiamondRotor

structure Vec where
  x : Int
  y : Int
  z : Int

def D (k : Fin 4) : Vec :=
  match k.val with
  | 0 => ⟨1, 1, 1⟩
  | 1 => ⟨1, -1, -1⟩
  | 2 => ⟨-1, 1, -1⟩
  | _ => ⟨-1, -1, 1⟩

def Vec.scale (v : Vec) (n : Int) : Vec := ⟨n*v.x, n*v.y, n*v.z⟩

def Vec.add (u v : Vec) : Vec := ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩

def Vec.dot (u v : Vec) : Int := u.x*v.x + u.y*v.y + u.z*v.z

def Vec.cross (u v : Vec) : Vec :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def X := (D 0).scale (-154)
def Y := (D 1).scale (-154)
def A := X.add ((D 2).scale 154)
def Z := A.add ((D 1).scale (-154))

/-- The grid points are indexed from 0 through 40 inclusive. -/
def m (i : Fin 41) : Int := (i.val : Int) - 20

theorem grid_iff (s : Int) : (∃ i : Fin 41, m i = s) ↔ -20 ≤ s ∧ s ≤ 20 := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold m
    omega
  · intro h
    refine ⟨⟨(s + 20).toNat, by omega⟩, ?_⟩
    change ((s + 20).toNat : Int) - 20 = s
    omega

structure Position where
  num : Vec
  den : Int

/-- Rodrigues rotation of direction j around D k with half-angle tangent
√3 m / 60, followed by translation to a methyl carbon. -/
def hydrogen (c : Vec) (k : Fin 4) (i : Fin 41) (j : Fin 4) : Position :=
  let s := m i
  let d := 3600 + 3*s*s
  let u := D k
  let v := D j
  let r := ((v.scale (3600 - 3*s*s)).add ((u.cross v).scale (120*s))).add
    (u.scale (2*s*s*(u.dot v)))
  ⟨(c.scale d).add (r.scale 109), d⟩

def fixedH : Position := ⟨A.add ((D 1).scale (-109)), 1⟩

/-- Squared separation strictly below 90828, with denominators cleared. -/
def Near (a b : Position) : Prop :=
  let v := (a.num.scale b.den).add (b.num.scale (-a.den))
  let d := a.den*b.den
  v.dot v < 90828*d*d

instance (a b : Position) : Decidable (Near a b) := by
  unfold Near
  infer_instance

/-- A pair on different methyl groups. The two axis directions are
excluded because they lead to carbon neighbours. -/
def Clash (c : Vec) (k : Fin 4) (i : Fin 41) (c' : Vec) (k' : Fin 4) (i' : Fin 41) : Prop :=
  ∃ j j' : Fin 4, j ≠ k ∧ j' ≠ k' ∧ Near (hydrogen c k i j) (hydrogen c' k' i' j')

theorem den_pos (c : Vec) (k : Fin 4) (i : Fin 41) (j : Fin 4) :
    0 < (hydrogen c k i j).den := by
  have h : ∀ t : Fin 41, 0 < 3600 + 3 * m t * m t := by decide +kernel
  exact h i

/- We only try direction pairs needed to cover the grid. The kernel
checks the disjunction pointwise, including both ends of each grid. -/

set_option maxHeartbeats 20000000 in
private theorem cover10 : ∀ i j : Fin 41,
    Near (hydrogen X 1 i 0) (hydrogen Y 0 j 1) ∨
    Near (hydrogen X 1 i 0) (hydrogen Y 0 j 2) ∨
    Near (hydrogen X 1 i 0) (hydrogen Y 0 j 3) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem cover12 : ∀ i j : Fin 41,
    Near (hydrogen X 1 i 0) (hydrogen Y 2 j 1) ∨
    Near (hydrogen X 1 i 0) (hydrogen Y 2 j 3) ∨
    Near (hydrogen X 1 i 3) (hydrogen Y 2 j 3) ∨
    Near (hydrogen X 1 i 3) (hydrogen Y 2 j 1) ∨
    Near (hydrogen X 1 i 2) (hydrogen Y 2 j 1) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem cover22 : ∀ i j : Fin 41,
    Near (hydrogen X 2 i 0) (hydrogen Y 2 j 1) ∨
    Near (hydrogen X 2 i 3) (hydrogen Y 2 j 3) ∨
    Near (hydrogen X 2 i 0) (hydrogen Y 2 j 3) ∨
    Near (hydrogen X 2 i 3) (hydrogen Y 2 j 1) := by
  decide +kernel

/- In the fourth frame, failure to find such a pair restricts the second
angle alone. Hence the remaining checks still use at most two angles. -/
set_option maxHeartbeats 20000000 in
private theorem cover23 : ∀ i j : Fin 41,
    Near (hydrogen X 2 i 0) (hydrogen Y 3 j 1) ∨
    Near (hydrogen X 2 i 0) (hydrogen Y 3 j 2) ∨
    Near (hydrogen X 2 i 3) (hydrogen Y 3 j 1) ∨
    Near (hydrogen X 2 i 3) (hydrogen Y 3 j 2) ∨
    8 ≤ m j := by
  decide +kernel

private theorem coverFixed : ∀ j : Fin 41, 8 ≤ m j →
    Near (hydrogen Y 3 j 2) fixedH := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem coverThird : ∀ j l : Fin 41, 8 ≤ m j →
    Near (hydrogen Y 3 j 2) (hydrogen Z 1 l 0) ∨
    Near (hydrogen Y 3 j 2) (hydrogen Z 1 l 3) := by
  decide +kernel

theorem clash10 (i j : Fin 41) : Clash X 1 i Y 0 j := by
  rcases cover10 i j with h | h | h
  · exact ⟨0, 1, by decide, by decide, h⟩
  · exact ⟨0, 2, by decide, by decide, h⟩
  · exact ⟨0, 3, by decide, by decide, h⟩

theorem clash12 (i j : Fin 41) : Clash X 1 i Y 2 j := by
  rcases cover12 i j with h | h | h | h | h
  · exact ⟨0, 1, by decide, by decide, h⟩
  · exact ⟨0, 3, by decide, by decide, h⟩
  · exact ⟨3, 3, by decide, by decide, h⟩
  · exact ⟨3, 1, by decide, by decide, h⟩
  · exact ⟨2, 1, by decide, by decide, h⟩

theorem clash22 (i j : Fin 41) : Clash X 2 i Y 2 j := by
  rcases cover22 i j with h | h | h | h
  · exact ⟨0, 1, by decide, by decide, h⟩
  · exact ⟨3, 3, by decide, by decide, h⟩
  · exact ⟨0, 3, by decide, by decide, h⟩
  · exact ⟨3, 1, by decide, by decide, h⟩

theorem clash23_or_bound (i j : Fin 41) : Clash X 2 i Y 3 j ∨ 8 ≤ m j := by
  rcases cover23 i j with h | h | h | h | h
  · exact .inl ⟨0, 1, by decide, by decide, h⟩
  · exact .inl ⟨0, 2, by decide, by decide, h⟩
  · exact .inl ⟨3, 1, by decide, by decide, h⟩
  · exact .inl ⟨3, 2, by decide, by decide, h⟩
  · exact .inr h

theorem clash23_fixed (i j : Fin 41) :
    Clash X 2 i Y 3 j ∨ ∃ r : Fin 4, r ≠ 3 ∧ Near (hydrogen Y 3 j r) fixedH := by
  rcases clash23_or_bound i j with h | h
  · exact .inl h
  · exact .inr ⟨2, by decide, coverFixed j h⟩

theorem clash23_methyl (i j l : Fin 41) :
    Clash X 2 i Y 3 j ∨ Clash Y 3 j Z 1 l := by
  rcases clash23_or_bound i j with h | h
  · exact .inl h
  right
  rcases coverThird j l h with h' | h'
  · exact ⟨2, 0, by decide, by decide, h'⟩
  · exact ⟨2, 3, by decide, by decide, h'⟩

assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.grid_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.den_pos
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash10
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash12
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash22
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash23_or_bound
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash23_fixed
assert_kernel_only TetraStereo.Combinatorics.DiamondRotor.clash23_methyl

end TetraStereo.Combinatorics.DiamondRotor
