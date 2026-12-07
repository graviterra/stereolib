import TetraStereo.Engine.RingMancudeConstitution

namespace CrosslinkedBridgeIsotope
open TetraStereo.OneCenter TetraStereo.Engine

/-- For a span of length 2h, the direct rail is strictly closer at both
ends precisely at its midpoint. Distances omit the identical access tails. -/
theorem midpoint (h t : Nat) (inside : t ≤ 2*h) :
    (t < 1 + (2*h - t) ∧ 2*h - t < 1 + t) ↔ t = h := by omega

/-- Away from that midpoint the two ends have strictly opposite preferences. -/
theorem off_midpoint (h t : Nat) (inside : t ≤ 2*h) (off : t ≠ h) :
    (t < 1 + (2*h - t) ∧ 1 + t < 2*h - t) ∨
    (1 + (2*h - t) < t ∧ 2*h - t < 1 + t) := by omega

assert_kernel_only midpoint
assert_kernel_only off_midpoint

private def specimen (heavy : Option Nat) (crossed : Bool) : RawMolecule :=
  let atoms := (List.range 22).map fun i =>
    if heavy == some i then ({element := .C, isotope? := some 13} : AtomSpec)
    else .aliphatic .C
  let rail (start : Nat) :=
    let path := [0] ++ List.range' start 10 ++ [1]
    (path.zip path.tail).map fun (u,v) => (⟨u,v,.single⟩ : RawBond)
  let extra : List RawBond := if crossed then [⟨3,17,.single⟩,⟨13,7,.single⟩] else []
  let bonds := [⟨0,1,.double⟩] ++ rail 2 ++ rail 12 ++ extra
  ({atoms,bonds} : RawMolecule).withExplicitHydrogens

/-- Six carrier-frame coordinates from the deposited conformer, in units of
0.0001 angstrom. No other positions enter the double-bond projection. -/
private def frame (m : RawMolecule) : SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i => match i with
    | 0 => ⟨219,9787,-3163⟩ | 1 => ⟨3249,22728,-4797⟩
    | 2 => ⟨4253,-139,-14175⟩ | 11 => ⟨-6597,33552,-751⟩
    | 12 => ⟨-5021,5836,10654⟩ | 21 => ⟨17175,26466,-9867⟩
    | _ => ⟨0,0,0⟩⟩

#eval show IO Unit from do
  for crossed in [false,true] do
    for heavy in [none,some 4,some 5,some 6] do
      let m := specimen heavy crossed
      let some basis := RingMancudeConstitution.prepare? m | throw (IO.userError "unsupported graph")
      let left : Ordering := if heavy.isNone then .eq else if crossed && heavy == some 6 then .lt else .gt
      let right : Ordering := if heavy.isNone then .eq else if crossed && heavy == some 4 then .lt else .gt
      let label := RingAlkeneRefinement.label false left right
      for history in [[0],[1,0]] do
        unless basis.rank? history 2 12 == some left do throw (IO.userError "left end")
      for history in [[1],[0,1]] do
        unless basis.rank? history 11 21 == some right do throw (IO.userError "right end")
      unless basis.alkene? (frame m) 0 1 == label && basis.alkene? (frame m) 1 0 == label do
        throw (IO.userError "geometry or endpoint reversal")
      IO.println s!"crossed={crossed} isotope={repr heavy} left={repr left} right={repr right} label={repr label}"

end CrosslinkedBridgeIsotope
