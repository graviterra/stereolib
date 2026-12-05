import TetraStereo.Engine.RingAlkeneAuxiliary

/-! A cycloalkylidene carrying two C(H)(D)(T) groups. A single ¹³C
can distinguish the two paths around the ring, while Rule 5 chooses
between the exocyclic arms. The ring has atoms 0, 4, ..., n+2. -/
namespace IsotopicCycloalkylidene
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

/-- The successive carbon masses on an arm with one heavy carbon. The
position is zero-based from its entry atom. -/
def carbonMasses (ordinary heavy : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,0 => heavy :: List.replicate n ordinary
  | n+1,j+1 => ordinary :: carbonMasses ordinary heavy n j

/-- For any arm length and heavy mass, the first encounter wins, and equal
positions tie. Applies to both directions of a one-label carbon cycle. -/
theorem compare_carbonMasses (ordinary heavy n i j : Nat) (mass : ordinary < heavy) (hi : i < n) (hj : j < n) :
    List.compareLex compare (carbonMasses ordinary heavy n i) (carbonMasses ordinary heavy n j) = compare j i := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i <;> cases j
    · simp [carbonMasses]
    · simp [carbonMasses,List.compareLex,compare_gt_iff_gt.mpr mass]
      exact (compare_gt_iff_gt.mpr (Nat.zero_lt_succ _)).symm
    · simp [carbonMasses,List.compareLex,compare_lt_iff_lt.mpr mass]
      exact (compare_lt_iff_lt.mpr (Nat.zero_lt_succ _)).symm
    · rename_i i j
      simp [carbonMasses,List.compareLex,ih i j (by omega) (by omega)]
      rcases lt_trichotomy j i with lt | eq | gt
      · rw [compare_lt_iff_lt.mpr lt, compare_lt_iff_lt.mpr (Nat.succ_lt_succ lt)]
      · simp [eq]
      · rw [compare_gt_iff_gt.mpr gt, compare_gt_iff_gt.mpr (Nat.succ_lt_succ gt)]

private def molecule (n position : Nat) (methyl : Bool) : RawMolecule :=
  let ring := List.range' 4 (n-1)
  let chain := 0 :: ring ++ [0]
  let start := n+3
  let carbon := AtomSpec.aliphatic .C
  let hydrogen := fun mass => {AtomSpec.aliphatic .H with isotope? := mass}
  let labels := if methyl then [carbon,hydrogen (some 2),hydrogen none] else
    [hydrogen (some 2),hydrogen (some 3),hydrogen none]
  let cs := List.replicate start carbon
  let atoms := if position == 0 then cs else cs.set (3+position) {carbon with isotope? := some 13}
  let donorBonds := [2,3].flatMap fun v => (List.range 3).map fun j =>
    (⟨v,start+3*(v-2)+j,.single⟩ : RawBond)
  let attachment := [(⟨0,1,.double⟩ : RawBond),⟨1,2,.single⟩,⟨1,3,.single⟩]
  let ringBonds := (chain.zip chain.tail).map fun (a,b) => (⟨a,b,.single⟩ : RawBond)
  let hs := ring.flatMap fun v => [⟨v,start+6+2*(v-4),.single⟩,⟨v,start+7+2*(v-4),.single⟩]
  let base : RawMolecule := {atoms := atoms ++ labels ++ labels ++ List.replicate (2*(n-1)) (hydrogen none)
                             bonds := attachment ++ ringBonds ++ donorBonds ++ hs}
  if methyl then base.withExplicitHydrogens else base

private def coords (n : Nat) (x y methyl : Bool) : SpatialConfiguration :=
  let ring := (List.range' 1 (n-1)).map fun j =>
    (⟨-(min j (n-j) : Nat),if 2*j < n then 1 else if n < 2*j then -1 else 0,0⟩ : CartesianPoint3)
  let leaves := fun (side : ℚ) (swap : Bool) =>
    let z : ℚ := if swap then -1 else 1
    [⟨11/5,side,z⟩,⟨11/5,side,-z⟩,⟨3,3*side/2,0⟩]
  let hs := ring.flatMap fun p => [{p with z := 1},{p with z := -1}]
  let points : List CartesianPoint3 := [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,1,0⟩,⟨2,-1,0⟩] ++ ring ++
    leaves 1 x ++ leaves (-1) y ++ hs
  let extra := [n+3,n+6].flatMap fun i =>
    let p := points.getD i ⟨0,0,0⟩
    [{p with x := p.x+1},{p with y := p.y+1},{p with y := p.y-1}]
  ⟨if methyl then points ++ extra else points⟩

/-- Read the first unequal Rule 2 sphere from the production branch keys.
Both earlier rules must tie over the complete arms before mass can decide. -/
private def firstMassSphere? (m : RawMolecule) (a b : Nat) : Option (Option (Nat × Ordering)) := do
  let x ← RingMonoalkeneReport.key? m 0 a
  let y ← RingMonoalkeneReport.key? m 0 b
  guard (x.rule1a == y.rule1a && x.rule1b == y.rule1b)
  let cmp := RawMolecule.compareSparseCanonicalLayers compare
  let sphere := (List.range' 1 (max x.rule2.length y.rule2.length)).find? fun d =>
    cmp (x.rule2.take d) (y.rule2.take d) != .eq
  return sphere.map fun d => (d,cmp x.rule2 y.rule2)

def replay : IO Unit := do
  let mut tested := 0
  for methyl in [false,true] do
    for n in List.range' 3 8 do
      for j in List.range n do
        let m := molecule n j methyl
        let tied := j == 0 || 2*j == n
        let upper := 2*j < n
        let ringPriority := certainEndPriority? m (fun _ => none) 0 1
        let expected := if tied then none else some (if upper then 4 else n+2)
        unless RingAlkeneConfiguration.supportedWithIsotopes m &&
            ringPriority.map Rank.senior == expected do
          throw (IO.userError s!"wrong physical ring path at size {n}, label position {j}")
        let expectedSphere := if tied then none else some (min j (n-j),if upper then Ordering.gt else .lt)
        unless firstMassSphere? m 4 (n+2) == some expectedSphere do
          throw (IO.userError s!"wrong first Rule 2 sphere at ring {n}/{j}: {repr (firstMassSphere? m 4 (n+2))}")
        for x in [false,true] do
          for y in [false,true] do
            let g := coords n x y methyl
            let result := if tied || x != y then none else
              some (StereoOutcome.enantiomorphicDoubleBond (if (upper != x) != methyl then .seqCis else .seqTrans))
            unless stereoFromRaw? m g 0 1 == result && stereoFromRaw? m g 1 0 == result do
              throw (IO.userError s!"wrong sequence descriptor at ring {n}/{j}, hands {x}/{y}")
            tested := tested+1
  IO.println s!"{tested} cycloalkylidene configurations passed in both axis orientations, ring sizes 3 through 10."

end IsotopicCycloalkylidene

assert_kernel_only IsotopicCycloalkylidene.compare_carbonMasses

def main := IsotopicCycloalkylidene.replay
