import TetraStereo.Engine.RingAlkeneConfiguration

/-! Node-by-node transcription of the heavy-atom digraph in Blue Book
P-92.4.2.2 example 1, for C-3 of 1,3-diethylidenecyclobutane. -/
namespace BlueBookAlkeneRoot
open TetraStereo.OneCenter TetraStereo.Engine
open RingEndocyclicCoreCut
open RawMolecule (CanonicalBranchNode)

private def single (a b : Nat) : RawBond := ⟨a-1,b-1,.single⟩
private def double (a b : Nat) : RawBond := ⟨a-1,b-1,.double⟩

private def molecule : RawMolecule where
  atoms := List.replicate 8 (.aliphatic .C) ++ List.replicate 12 (.aliphatic .H)
  bonds := [single 1 2, single 2 3, single 3 4, single 4 1, double 1 5, single 5 6,
    double 3 7, single 7 8] ++
    ([2,2,4,4,5,6,6,6,7,8,8,8].zipIdx.map fun (a,i) => single a (9+i))

/-- Paths are expressed in published locants. A parenthesized atom has a
negative last locant. H atoms are hidden as in the figure. Exhausted depth
returns none, so a passing transcription includes every heavy descendant. -/
private def drawPaths? (m : RawMolecule) (suppressCopyOf : Option Nat) : Nat → List Int → CanonicalBranchNode → Option (List (List Int))
  | 0, _, _ => none
  | fuel+1, before, n => do
    let omitted := match n.provenance with
      | .multipleBondDuplicate _ => suppressCopyOf == some n.atom
      | _ => false
    if m.atomZAt n.atom == 1 || omitted then return []
    let locant : Int := n.atom+1
    let path := before ++ [if n.forcedLeaf then -locant else locant]
    let children ← (m.canonicalChildren n).mapM (drawPaths? m suppressCopyOf fuel path)
    return path :: children.flatten

private abbrev paths? (m : RawMolecule) := drawPaths? m none

private def displays (paths : Option (List (List Int))) (expected : List (List Int)) : Bool :=
  paths.any fun rows => rows.isPerm expected
private def published : List (List Int) :=
  [[3], [3,2], [3,4], [3,7], [3,-7], [3,7,8], [3,7,-3],
   [3,2,1], [3,2,1,4], [3,2,1,4,-3], [3,2,1,5], [3,2,1,-5], [3,2,1,5,6], [3,2,1,5,-1],
   [3,4,1], [3,4,1,2], [3,4,1,2,-3], [3,4,1,5], [3,4,1,-5], [3,4,1,5,6], [3,4,1,5,-1]]

theorem published_root : RingAlkeneConfiguration.supported molecule = true ∧
    displays (paths? molecule 8 [] (canonicalCenterRoot 2)) published = true := by
  decide +kernel

/-- Removing the multiple-bond copy loses features actually drawn at C-3
and C-7. This is a test of the displayed axis, not yet a comparison on an
exterior ligand of an endocyclic alkene. -/
theorem without_pi_loses_displayed_copies :
    displays (paths? (RingAlkeneConfiguration.withoutAxisPi molecule 2 6) 8 [] (canonicalCenterRoot 2))
      ((published.erase [3,-7]).erase [3,7,-3]) = true := by decide +kernel

/-- OPSIN's source condition suppresses the copy *of the initial atom*.
If applied to this displayed frame, that directional condition removes
precisely (3) under 7, while retaining (7) at the root. -/
theorem suppress_only_copy_of_start :
    displays (drawPaths? molecule (some 2) 8 [] (canonicalCenterRoot 2))
      (published.erase [3,7,-3]) = true := by decide +kernel

/-- The two exterior ring branches being ranked at C-3 remain identical
under either history. The partner C-7 lies exclusively on the axis side. -/
theorem both_exterior_histories :
    ∀ a ∈ [1,3], displays (paths? molecule 8 [3] (RawMolecule.canonicalRoot 2 a))
      (published.filter fun path => path[1]? == some ((a+1 : Nat) : Int)) = true ∧
    displays (paths? molecule 8 [3] ⟨a,2,[a,2,6],.realAtom⟩)
      (published.filter fun path => path[1]? == some ((a+1 : Nat) : Int)) = true := by
  intro a ha
  simp at ha
  rcases ha with rfl | rfl <;> decide +kernel

/-- Display both atoms and both copies of the central double bond. For the
exterior arms only, enter the near endpoint from its partner before expansion.
The axis itself is rendered in the same frame as the printed figure. -/
private def displayWithEnteredArms? (m : RawMolecule) (p q : Nat) : Option (List (List Int)) := do
  let root := canonicalCenterRoot p
  let here : List Int := [((p+1 : Nat) : Int)]
  let children ← (m.canonicalChildren root).mapM fun (child : CanonicalBranchNode) =>
    let n := if child.atom == q || child.forcedLeaf then child
      else {child with history := child.history ++ [q]}
    paths? m 7 here n
  return here :: children.flatten

/-- Both exterior ranking policies reproduce all 21 printed heavy-atom
occurrences when the central C=C is depicted in its published frame. -/
theorem entered_with_published_axis :
    displays (displayWithEnteredArms? molecule 2 6) published = true := by decide +kernel

end BlueBookAlkeneRoot
assert_kernel_only BlueBookAlkeneRoot.published_root
assert_kernel_only BlueBookAlkeneRoot.without_pi_loses_displayed_copies
assert_kernel_only BlueBookAlkeneRoot.both_exterior_histories
assert_kernel_only BlueBookAlkeneRoot.entered_with_published_axis
assert_kernel_only BlueBookAlkeneRoot.suppress_only_copy_of_start
