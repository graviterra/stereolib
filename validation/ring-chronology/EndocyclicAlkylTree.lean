import EndocyclicAlkylBranch

/-! Exhaust the rooted, hydrogen-complete saturated alkyl trees in arbitrary
child order. The constitutional comparison needs only the first fork. -/
namespace EndocyclicAlkylTree
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingEndocyclicCoreCut
open EndocyclicAlkylBranch MethyleneOpening OpeningPriorityCertificate PartnerCorridorOrders
open private isH one h_key carbon methyl from MethyleneOpening
open private stack from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private recognize from ExpandedMethylene

/-- A rooted saturated alkyl occurrence reached across one single bond.
Each ordinary carbon's three forward valences carry carbon or hydrogen. -/
inductive Alkyl (m : RawMolecule) : Tree → Type where
  | methyl {v cs h i j} (z : m.atomZAt v = 6) (p : cs.Perm [h,i,j])
      (hh : isH m h = true) (hi : isH m i = true) (hj : isH m j = true) : Alkyl m (.node v cs)
  | methylene {v cs x h j} (z : m.atomZAt v = 6) (p : cs.Perm [x,h,j])
      (a : Alkyl m x) (hh : isH m h = true) (hj : isH m j = true) : Alkyl m (.node v cs)
  | methine {v cs x y h} (z : m.atomZAt v = 6) (p : cs.Perm [x,y,h])
      (a : Alkyl m x) (b : Alkyl m y) (hh : isH m h = true) : Alkyl m (.node v cs)
  | quaternary {v cs x y w} (z : m.atomZAt v = 6) (p : cs.Perm [x,y,w])
      (a : Alkyl m x) (b : Alkyl m y) (c : Alkyl m w) : Alkyl m (.node v cs)

private theorem root {m t} (a : Alkyl m t) : nuclear m 0 t = carbon ∧ isH m t = false := by
  cases a <;> simp_all [nuclear,isH] <;> rfl

private def degree {m t} : Alkyl m t → Fin 4
  | .methyl .. => 0
  | .methylene .. => 1
  | .methine .. => 2
  | .quaternary .. => 3

private theorem nextRow {m t} (a : Alkyl m t) : nuclear m 1 t = shell (degree a) := by
  cases a with
  | methyl z p hh hi hj =>
    rw [nuclear,z,stack_perm (p.map (nuclear m 0))]
    simp only [List.map_cons,List.map_nil,h_key hh,h_key hi,h_key hj]; rfl
  | methylene z p a hh hj =>
    rw [nuclear,z,stack_perm (p.map (nuclear m 0))]
    simp only [List.map_cons,List.map_nil,(root a).1,h_key hh,h_key hj]; rfl
  | methine z p a b hh =>
    rw [nuclear,z,stack_perm (p.map (nuclear m 0))]
    simp only [List.map_cons,List.map_nil,(root a).1,(root b).1,h_key hh]; rfl
  | quaternary z p a b c =>
    rw [nuclear,z,stack_perm (p.map (nuclear m 0))]
    simp only [List.map_cons,List.map_nil,(root a).1,(root b).1,(root c).1]; rfl

inductive Outcome (m : RawMolecule) (t : Tree) : Type where
  | straight (n : Nat) (shape : AlkylCutLength.Alkyl m n t)
  | branched (b : Nat) (q : Bool) (tip : Tree) (walk : peel? m b t = some tip)
      (fork : Fork (nuclear m 2 tip) q)

/-- Total classification; recursion follows only methylenes. A methine
requires one additional shell at its two children. -/
def classify {m t} (a : Alkyl m t) : Outcome m t :=
  match a with
  | .methyl z p hh hi hj => .straight 0 ⟨_,_,_,_,_,rfl,z,p,hh,hi,hj⟩
  | .methylene z p a hh hj => by
    have step := recognize z p hh hj (root a).2
    cases classify a with
    | straight n shape =>
      apply Outcome.straight (n+1)
      obtain ⟨v,cs,h,i,j,walk,rest⟩ := shape
      exact ⟨v,cs,h,i,j,by simp [peel?,step,walk],rest⟩
    | branched b q tip walk fork =>
      exact .branched (b+1) q tip (by simp [peel?,step,walk]) fork
  | .methine z p a b hh => by
    refine .branched 0 false _ rfl (.methine (degree a) (degree b) ?_)
    rw [nuclear_prefix m (d := 2) (by decide),nuclear,z,stack_perm (p.map (nuclear m 1))]
    simp only [List.map_cons,List.map_nil,nextRow a,nextRow b,h_key hh]
    rfl
  | .quaternary z p a b c => by
    refine .branched 0 true _ rfl (.quaternary ?_)
    exact (nuclear_prefix m (d := 1) (f := 2) (by decide) _).trans
      (nextRow (Alkyl.quaternary z p a b c))

/-- Exact ring-versus-pendant comparison for every saturated alkyl tree,
at every sphere horizon. n and b in the classification count preceding CH₂. -/
theorem comparison {m t} (a : Alkyl m t) (k d : Nat) :
    compareTable ((extend k EndocyclicDoubleReturn.returnTable).take (d+1)) (nuclear m d t) =
      match classify a with
      | .straight n _ => if d ≤ min k n then .eq else .gt
      | .branched b q .. => if d+1 < firstSphere k b q then .eq else if k < b then .gt else .lt := by
  cases classify a with
  | straight n shape =>
    rw [AlkylCutLength.rows shape]
    exact EndocyclicFreshOrder.profiles k n d
  | branched b q tip walk fork => exact measured walk fork k d

open OccurrenceNuclearKey EndocyclicDoubleReturn
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private project from TetraStereo.Engine.RingRationalLigand
open private root_arm next_row from EndocyclicFreshKeys

/-- On a written ring and any actual live branch carrying such a tree,
the production keys exist. Their projected Rule 1a prefixes obey the
classification at every horizon supported by the reader. -/
theorem molecular {m : RawMolecule} {root t u} (ad : m.Admissible) (r : Ring m root)
    (dom : Ordinary m.withExplicitHydrogens)
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens
      (m.withExplicitHydrogens.atomCount+2) (canonicalCenterRoot root) = some t)
    (child : u ∈ children t) (live : (source u).forcedLeaf = false)
    (shape : Alkyl m.withExplicitHydrogens (forwardTree u)) :
    ∃ x y, RingEndocyclicClosure.armKey? m.withExplicitHydrogens [root] r.first = some x ∧
      RingEndocyclicClosure.armKey? m.withExplicitHydrogens [root] (source u).atom = some y ∧
      ∀ d ≤ m.withExplicitHydrogens.atomCount+1,
        compareTable ((project x).take (d+1)) ((project y).take (d+1)) =
        match classify shape with
        | .straight n _ => if d ≤ min r.spacers n then .eq else .gt
        | .branched b q .. => if d+1 < firstSphere r.spacers b q then .eq else if r.spacers < b then .gt else .lt := by
  let out := m.withExplicitHydrogens
  have old : root < m.atomCount := listGet?_eq_some_implies_lt _ _ _ r.rootCarbon
  have inside : root < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  obtain ⟨tree,v,rt,mem,name,ringRows⟩ := EndocyclicDoubleReturn.rows ad r
  have eq := Option.some.inj (built.symm.trans rt)
  subst tree
  obtain ⟨x,hx,px⟩ := root_arm dom inside built mem (by rw [ringRows]; exact next_row (tail := returnTable) rfl r.rest.length)
  obtain ⟨y,hy,py⟩ := EndocyclicFreshKeys.real_arm dom inside built child live
  refine ⟨x,y,name ▸ hx,hy,fun d le => ?_⟩
  rw [px,py,nuclear_prefix out le,nuclear_prefix out le,ringRows]
  have rule := comparison shape r.spacers d
  cases h : classify shape <;> simpa only [h] using rule

end EndocyclicAlkylTree
assert_kernel_only EndocyclicAlkylTree.comparison
assert_kernel_only EndocyclicAlkylTree.molecular
