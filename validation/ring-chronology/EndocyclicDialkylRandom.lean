import EndocyclicDialkylFace

/-! Fixed-seed graphs with independently branched alkyl trees on the two
alkene ends. Predict from the first branch; replay the full production keys. -/
namespace EndocyclicDialkylRandom
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open EndocyclicDialkylOrder RingAlkeneConfiguration

private structure Sample where
  spacers : Nat
  degree : Nat
  childDegrees : List Nat
  bonds : List RawBond
  first : Nat
  next : Nat

private def Sample.headDegree (s : Sample) : Fin 4 :=
  if s.spacers == 0 then Fin.ofNat 4 s.degree else 1

private def Sample.kind (s : Sample) : Tip :=
  match s.childDegrees with
  | [b,c,e] => .quaternary (Fin.ofNat 4 b) (Fin.ofNat 4 c) (Fin.ofNat 4 e)
  | [_,_] => .methine
  | _ => .methyl

private def grow (r root first : Nat) : IO Sample := do
  let n ← IO.rand 0 (r+1)
  let degree := [0,2,3][(← IO.rand 0 2)]!
  let mut bs : Array RawBond := #[]
  for j in [:n+1] do bs := bs.push ⟨if j == 0 then root else first+j-1,first+j,.single⟩
  let tip := first+n
  let mut next := tip+1
  let mut cs := #[]
  let mut leaves := #[]
  for _ in [:degree] do
    let child := next
    bs := bs.push ⟨tip,child,.single⟩
    next := next+1
    let fan ← IO.rand 0 3
    cs := cs.push fan
    for _ in [:fan] do
      leaves := leaves.push next
      bs := bs.push ⟨child,next,.single⟩
      next := next+1
  -- Add asymmetric structure beyond every sphere used in the local formula.
  for leaf in leaves do
    for _ in [:(← IO.rand 0 2)] do
      bs := bs.push ⟨leaf,next,.single⟩
      next := next+1
  return ⟨n,degree,cs.toList,bs.toList,first,next⟩

private def compareEnd (m : RawMolecule) (r root ring : Nat) (arm far : Sample) : IO (Nat × Bool) := do
  let some x := RingEndocyclicClosure.armKey? m [root] ring | throw (IO.userError "no ring key")
  let some y := RingEndocyclicClosure.armKey? m [root] arm.first | throw (IO.userError "no alkyl key")
  let cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
  let mut first := 0
  for d in [:r+2] do
    let actual := cmp (x.rule1a.take (d+1)) (y.rule1a.take (d+1))
    let predicted := orderAt far.headDegree arm.kind (r-2) arm.spacers d
    unless actual == predicted do throw (IO.userError s!"prefix {d+1} at endpoint {root}")
    if first == 0 && actual != .eq then first := d+1
  let finalOrder := orderAt far.headDegree arm.kind (r-2) arm.spacers (m.atomCount+1)
  unless first > 0 && finalOrder != .eq && RingEndocyclicClosure.rule1a x y == finalOrder do
    throw (IO.userError "full keys")
  return (first,finalOrder == .gt)

private def run (id : Nat) : IO Unit := do
  let r ← IO.rand 4 12
  let a ← grow r 0 r
  let b ← grow r 1 a.next
  let cycle := (List.range r).map fun i => (⟨i,(i+1)%r,if i == 0 then .double else .single⟩ : RawBond)
  let raw : RawMolecule := {atoms := List.replicate b.next (.aliphatic .C),bonds := (cycle ++ a.bonds ++ b.bonds).reverse}
  let m := raw.withExplicitHydrogens
  let (ld,l) ← compareEnd m r 0 (r-1) a b
  let (rd,h) ← compareEnd m r 1 2 b a
  let mut g := List.replicate m.atomCount (⟨0,0,0⟩ : CartesianPoint3)
  g := (g.set 1 ⟨1,0,0⟩).set (r-1) ⟨0,1,0⟩
  g := (g.set a.first ⟨0,-1,0⟩).set 2 ⟨1,1,0⟩
  g := g.set b.first ⟨1,-1,0⟩
  let cis := endpointRootedBond? m ⟨g⟩ 0 1
  let swap := (g.set 2 ⟨1,-1,0⟩).set b.first ⟨1,1,0⟩
  let transRead := endpointRootedBond? m ⟨swap⟩ 1 0
  unless cis == some (if l == h then .Z else .E) && transRead == some (if l == h then .E else .Z) do
    throw (IO.userError s!"geometry on random case {id}")
  IO.println s!"{id}\t{r}\t{b.next}\t{a.spacers}\t{a.degree}\t{b.spacers}\t{b.degree}\t{ld}\t{rd}\t{l}\t{h}\t{if l == h then "Z" else "E"}"

#eval show IO Unit from do
  IO.setRandSeed 917245
  IO.println "case\tring_size\tcarbons\tleft_spacers\tleft_tip_degree\tright_spacers\tright_tip_degree\tleft_first\tright_first\tleft_ring_senior\tright_ring_senior\tcis"
  for i in [:96] do run i

end EndocyclicDialkylRandom
