import TetraStereo.Engine.RingMancudeConstitution

namespace CrosslinkedSpanWidth
open TetraStereo.OneCenter TetraStereo.Engine

/-- Endpoint criterion on a selected arc. At equal arrival depth the path
entering the shorter arc first has the senior constitutional branch. -/
def viaOwn (u v travelled remaining : Nat) : Prop :=
  travelled < v + remaining ∨ (travelled = v + remaining ∧ u < v)

theorem shorter_arc {u v t : Nat} (shorter : u < v) (site : t ≤ u) :
    viaOwn u v t (u-t) ∧ viaOwn u v (u-t) t := by
  unfold viaOwn
  omega

theorem balanced_interior {u t : Nat} (positive : 0 < t) (interior : t < u) :
    viaOwn u u t (u-t) ∧ viaOwn u u (u-t) t := by
  unfold viaOwn
  omega

theorem longer_arc_window {u v t : Nat} (longer : v < u) (site : t ≤ u) :
    (viaOwn u v t (u-t) ∧ viaOwn u v (u-t) t) ↔
      (u < 2*t + v ∧ 2*t < u + v) := by
  unfold viaOwn
  omega

/-- Exactly when one mark in the longer arc can select its two attachments. -/
theorem one_mark_possible {u v : Nat} (positive : 0 < v) (longer : v < u) :
    (∃ t, 0 < t ∧ t < u ∧ viaOwn u v t (u-t) ∧ viaOwn u v (u-t) t) ↔
      (1 < v ∨ u % 2 = 0) := by
  constructor
  · rintro ⟨t, ht, htu, hp, hq⟩
    have hw := (longer_arc_window longer (Nat.le_of_lt htu)).mp ⟨hp,hq⟩
    omega
  · intro feasible
    have ht : u / 2 < u := by omega
    exact ⟨u / 2, by omega, ht,
      (longer_arc_window longer (Nat.le_of_lt ht)).mpr (by constructor <;> omega)⟩

assert_kernel_only longer_arc_window
assert_kernel_only one_mark_possible
assert_kernel_only shorter_arc
assert_kernel_only balanced_interior

private def graph (u v : Nat) (heavy : List Nat) : RawMolecule :=
  let path (a b offset len : Nat) : List RawBond :=
    let nodes := [a] ++ List.range' offset (len-1) ++ [b]
    (nodes.zip nodes.tail).map fun (s,t) => (⟨s,t,.single⟩ : RawBond)
  -- Two three-bond tails on each side. Junctions 2,3 are on the left; 4,5 on the right.
  let tails := path 0 2 6 3 ++ path 0 3 8 3 ++ path 1 4 10 3 ++ path 1 5 12 3
  let du := u-1
  let dv := v-1
  let arcs := path 2 4 14 u ++ path 2 5 (14+du) v ++
    path 3 4 (14+du+dv) v ++ path 3 5 (14+du+dv+dv) u
  let atoms := (List.range (14+2*du+2*dv)).map fun i =>
    if heavy.contains i then ({element := .C, isotope? := some 13} : AtomSpec)
    else .aliphatic .C
  ({atoms, bonds := [⟨0,1,.double⟩] ++ tails ++ arcs} : RawMolecule).withExplicitHydrogens

private def checkCase (u v : Nat) (marks : List Nat) (left right : Ordering) : IO Unit := do
  let some basis := RingMancudeConstitution.prepare? (graph u v marks)
    | throw (IO.userError "unsupported molecular graph")
  for history in [[0],[1,0]] do
    let found := basis.rank? history 6 8
    unless found == some left do throw (IO.userError s!"{u}/{v}, {marks}, left {repr found}")
  for history in [[1],[0,1]] do
    let found := basis.rank? history 10 12
    unless found == some right do throw (IO.userError s!"{u}/{v}, {marks}, right {repr found}")
  IO.println s!"{u}/{v} marked {marks}: {repr left}, {repr right}"

#eval show IO Unit from do
  -- One end ties on distance at each of the two internal sites of the 3-bond arc.
  checkCase 3 1 [14] .gt .lt
  checkCase 3 1 [15] .lt .gt
  checkCase 3 1 [6,10] .gt .gt
  -- At balanced widths the two sites are constitutionally equivalent under a right-end swap.
  checkCase 3 3 [] .eq .eq
  checkCase 3 3 [14] .gt .gt
  checkCase 3 3 [16] .gt .lt
  checkCase 3 3 [6] .gt .eq
  -- Longer 5, shorter 3. Longitudinal positions t=1 and t=4 lie exactly on the boundaries.
  checkCase 5 3 [14] .gt .lt
  checkCase 5 3 [15] .gt .gt
  checkCase 5 3 [17] .lt .gt

end CrosslinkedSpanWidth
