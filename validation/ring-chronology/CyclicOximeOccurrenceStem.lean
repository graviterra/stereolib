import CyclicOximeSparseStem
import TetraStereo.Examples.CumuleneRingRankedAddress
import TetraStereo.UniversalProof.NextFrontier.NativeRingRuntimeChildren

namespace CyclicOximeOccurrenceStem
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine CyclicOximeSparseStem
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private hydrogen_less from TetraStereo.Examples.CumuleneRingRankedAddress
open TetraStereo.UniversalProof.NativeRingRuntimeChildren (perm_three_cases)

abbrev Tree := CanonicalSourceTree
def labeled (m : RawMolecule) (t : Tree) (z : Nat) : Prop :=
  m.canonicalRule1aLabelAuthoritative? (RingAlkeneAuxiliary.source t) = some ⟨z,1⟩

instance (m : RawMolecule) (t : Tree) (z : Nat) : Decidable (labeled m t z) := by
  unfold labeled
  infer_instance

abbrev HLeaf (m : RawMolecule) (t : Tree) := labeled m t 1 ∧ RingAlkeneAuxiliary.children t = []

/-- An occurrence-level stem ending at a particular carbon in the projected
digraph. Every sibling on the stem is a terminal hydrogen. -/
inductive Path (m : RawMolecule) : Nat → Tree → Tree → Prop
  | stop {t} (carbon : labeled m t 6) : Path m 0 t t
  | step {n t c h j tip} (carbon : labeled m t 6)
      (kids : (RingAlkeneAuxiliary.children t).Perm [c,h,j])
      (h₁ : HLeaf m h) (h₂ : HLeaf m j) (rest : Path m n c tip) : Path m (n+1) t tip

def peel? (m : RawMolecule) : (n : Nat) → (t : Tree) → Option {tip // Path m n t tip}
  | 0,t => if hz : labeled m t 6 then some ⟨t,.stop hz⟩ else none
  | n+1,t => do
    if hz : labeled m t 6 then
      let kids := RingAlkeneAuxiliary.children t
      let [c] := kids.filter (fun u => decide (labeled m u 6)) | none
      let [h,j] := kids.erase c | none
      if good : kids.Perm [c,h,j] ∧ HLeaf m h ∧ HLeaf m j then
        let tip ← peel? m n c
        return ⟨tip.val,.step hz good.1 good.2.1 good.2.2 tip.property⟩
      else none
    else none

abbrev key? (m : RawMolecule) (fuel depth : Nat) (back t : Tree) :=
  RingAlkeneAuxiliary.component? m RingAlkeneAuxiliary.remoteDistance (fun _ _ _ => some none) fuel depth back t none

private theorem root_layer {m : RawMolecule} {t : Tree} {z observe root}
    (tag : labeled m t z) (ok : m.canonicalRootKeyAuthoritativeWithRule1b? observe (RingAlkeneAuxiliary.source t) true = some root) :
    root.rule1a = [atom z] := by
  unfold canonicalRootKeyAuthoritativeWithRule1b? at ok
  obtain ⟨label,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  rw [tag] at h
  cases h
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  rfl

private theorem head_layer {m fuel depth back t z k} (tag : labeled m t z)
    (read : key? m fuel depth back t = some k) : ∃ rest, k.constitutional.rule1a = atom z :: rest := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨root,built,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    change ∃ _, root.rule1a ++ _ = _
    rw [root_layer tag built]
    exact ⟨_,rfl⟩

private theorem leaf_layer {m fuel depth back t z k} (tag : labeled m t z)
    (leaf : RingAlkeneAuxiliary.children t = []) (read : key? m fuel depth back t = some k) :
    k.constitutional.rule1a = [atom z] := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    unfold key? RingAlkeneAuxiliary.component? at read
    rw [leaf] at read
    obtain ⟨ks,empty,rest⟩ := Option.bind_eq_some_iff.mp read
    cases empty
    obtain ⟨root,built,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    change root.rule1a ++ [] = _
    simpa using root_layer tag built

private theorem sorted_three {root : CanonicalBranchKey} {c h j : CanonicalRule3Key} {xs ks}
    (r : root.rule1a = [atom 6]) (carbon : c.constitutional.rule1a = atom 6 :: xs)
    (h₁ : h.constitutional.rule1a = [atom 1]) (h₂ : j.constitutional.rule1a = [atom 1])
    (perm : ks.Perm [c,h,j]) :
    (assembleCanonicalRule3Key root none (sortCanonicalRule3Keys ks)).constitutional.rule1a = atom 6 :: stem 1 xs := by
  letI := compareCanonicalRule3Keys_transCmp
  have hc := hydrogen_less (ts := []) h₁ carbon
  have jc := hydrogen_less (ts := []) h₂ carbon
  have ch := Std.OrientedCmp.gt_of_lt hc
  have cj := Std.OrientedCmp.gt_of_lt jc
  rcases perm_three_cases _ _ _ _ perm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases hh : compareCanonicalRule3Keys h j <;> cases jj : compareCanonicalRule3Keys j h <;>
    simp only [sortCanonicalRule3Keys,insertCanonicalRule3Key,hc,jc,ch,cj,hh,jj] <;>
    first | exact assemble_methylene r carbon h₁ h₂ | exact assemble_methylene r carbon h₂ h₁

/-- The donor-ray compiler lifts the terminal key through every methylene
on an actual occurrence path, independently of the input sibling ordering. -/
theorem compiled_stem {m n t tip} (spine : Path m n t tip) {fuel depth back k}
    (read : key? m fuel depth back t = some k) :
    ∃ d p bk tk rest, key? m d p bk tip = some tk ∧
      tk.constitutional.rule1a = atom 6 :: rest ∧ k.constitutional.rule1a = atom 6 :: stem n rest := by
  induction spine generalizing fuel depth back k with
  | stop tag =>
    obtain ⟨xs,h⟩ := head_layer tag read
    exact ⟨_,_,_,_,_,read,h,h⟩
  | @step n t c h j tip z perm hl jl child ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      unfold key? RingAlkeneAuxiliary.component? at read
      obtain ⟨ks,built,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨root,rootRead,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      let readChild := fun u => key? m f (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u
      change (RingAlkeneAuxiliary.children t).mapM readChild = some ks at built
      obtain ⟨others,oth,per⟩ := RawLocalizedActualConstructedKeyTransport.mapM_perm_of_perm readChild perm built
      simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at oth
      obtain ⟨ck,rc,_,⟨hk,rh,_,⟨jk,rj,_,rfl,rfl⟩,rfl⟩,rfl⟩ := oth
      obtain ⟨d,p,bk,tk,xs,rtip,tipEq,ckEq⟩ := ih rc
      exact ⟨_,_,_,_,_,rtip,tipEq,sorted_three (root_layer z rootRead) ckEq
        (leaf_layer hl.1 hl.2 rh) (leaf_layer jl.1 jl.2 rj) per⟩

end CyclicOximeOccurrenceStem
assert_kernel_only CyclicOximeOccurrenceStem.compiled_stem
