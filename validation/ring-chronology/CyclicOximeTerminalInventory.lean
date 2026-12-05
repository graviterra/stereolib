import CyclicOximeOccurrenceStem
import TetraStereo.OneCenter.CanonicalRule3SortInvariance

namespace CyclicOximeTerminalInventory
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open CyclicOximeSparseStem CyclicOximeOccurrenceStem
open private head_layer root_layer leaf_layer from CyclicOximeOccurrenceStem
open private RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.component? from
  TetraStereo.Engine.RingAlkeneAuxiliary
open private pairwise_sortCanonicalRule3Keys descendingKey from TetraStereo.OneCenter.CanonicalRule3SortInvariance
open private le_foldl_max from TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery

private def keyZ (k : CanonicalRule3Key) :=
  ((k.constitutional.rule1a.head?.getD []).head?.map fun e => e.2.numerator).getD 0

private theorem root_lt {a b : Nat} {x y : CanonicalRule3Key} {xs ys : Layers}
    (hx : x.constitutional.rule1a = atom a :: xs) (hy : y.constitutional.rule1a = atom b :: ys)
    (lt : a < b) : compareCanonicalRule3Keys x y = .lt := by
  simp only [compareCanonicalRule3Keys,Ordering.byKey,canonicalRule3Observable,compareCanonicalRule3Observable,
    compareConstitutionalObservable,compareLex,hx,hy,mapCanonicalAtomicLayers,List.map_cons,
    compareSparseCanonicalLayers,List.compareLex_cons_cons]
  have cmp : compareSparseCanonicalLayer compareRule1aValue (mapCanonicalAtomicLayer (atom a))
        (mapCanonicalAtomicLayer (atom b)) = .lt := by
    simp only [mapCanonicalAtomicLayer,atom,List.map_cons,List.map_nil,canonicalAtomicEntryValue,
      compareSparseCanonicalLayer,List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath]
    have rat : (a : ℚ) < b := by exact_mod_cast lt
    simp [canonicalLabelValue,CIPAtomicLabel.effectiveDenominator,compareRule1aValue,compareOfLessAndEq,rat]
  rw [cmp]
  rfl

private theorem merged_head {ks : List CanonicalBranchKey} {zs : CanonicalBranchKey → Nat}
    (nonempty : ks ≠ []) (heads : ∀ k ∈ ks, ∃ rest, k.rule1a = atom (zs k) :: rest) :
    ∃ rest, mergeCanonicalAtomicChildren ks = row (ks.map zs) :: rest := by
  cases ks with
  | nil => contradiction
  | cons k ks =>
    let all := k :: ks
    have ⟨_,positive⟩ := heads k (.head _)
    have bound : 0 < canonicalChildLayerCount all (·.rule1a) := by
      have after := le_foldl_max (fun v : CanonicalBranchKey => v.rule1a.length) ks k.rule1a.length
      simp only [canonicalChildLayerCount,all,List.foldl_cons,Nat.zero_max]
      exact lt_of_lt_of_le (by simp [positive]) after
    unfold mergeCanonicalAtomicChildren
    change ∃ _, (List.range (canonicalChildLayerCount all (·.rule1a))).map _ = _ :: _
    obtain ⟨n,hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt bound)
    rw [hh,List.range_succ_eq_map,List.map_cons]
    refine ⟨_,congrArg₂ List.cons ?_ rfl⟩
    unfold row
    rw [List.zipIdx_map,List.map_map,List.map_eq_flatMap]
    apply List.flatMap_congr
    rintro ⟨c,i⟩ member
    obtain ⟨rest,hr⟩ := heads _ (List.fst_mem_of_mem_zipIdx member)
    change c.rule1a = atom (zs c) :: rest at hr
    simp [hr,atom,prefixCanonicalAtomicLayer]

/-- The second sphere of a compiled carbon component is fixed by the local
multiset of child charges, including multiplicities, at any nonzero degree.
The child subtrees may have arbitrary depth and sibling order. -/
theorem inventory {m fuel depth back t k} (read : key? m fuel depth back t = some k)
    (carbon : labeled m t 6) (charge : Tree → Nat) (zs : List Nat) (ne : zs ≠ [])
    (labels : ∀ c ∈ RingAlkeneAuxiliary.children t, labeled m c (charge c))
    (perm : ((RingAlkeneAuxiliary.children t).map charge).Perm zs) (desc : zs.Pairwise (· ≥ ·)) :
    ∃ rest, k.constitutional.rule1a = atom 6 :: row zs :: rest := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    unfold key? RingAlkeneAuxiliary.component? at read
    obtain ⟨keys,built,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨root,rootRead,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    let child := fun u => key? m f (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u
    change (RingAlkeneAuxiliary.children t).mapM child = some keys at built
    have hdr {c v} (hc : c ∈ RingAlkeneAuxiliary.children t) (ok : child c = some v) :
        ∃ rest, v.constitutional.rule1a = atom (charge c) :: rest := head_layer (labels c hc) ok
    have chargeEq {c v} (hc : c ∈ RingAlkeneAuxiliary.children t) (ok : child c = some v) :
        keyZ v = charge c := by obtain ⟨rest,h⟩ := hdr hc ok; simp [keyZ,h,atom]
    have sortedPerm := sortCanonicalRule3Keys_perm keys
    have headers (v) (hv : v ∈ sortCanonicalRule3Keys keys) :
        ∃ rest, v.constitutional.rule1a = atom (keyZ v) :: rest := by
      obtain ⟨c,hc,ok⟩ := RingRetainedUnitPass.forOutput built (sortedPerm.mem_iff.mp hv)
      rw [chargeEq hc ok]
      exact hdr hc ok
    have numbers : keys.map keyZ = (RingAlkeneAuxiliary.children t).map charge := by
      have aligned := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ built
      have lift {cs vs} (p : List.Forall₂ (fun c k => child c = some k) cs vs)
          (inside : cs ⊆ RingAlkeneAuxiliary.children t) : vs.map keyZ = cs.map charge := by
        induction p with
        | nil => rfl
        | cons ok _ ih => exact congrArg₂ List.cons (chargeEq (inside (.head _)) ok) (ih fun _ mem => inside (.tail _ mem))
      exact lift aligned (fun _ h => h)
    have permZ := sortedPerm.map keyZ
    rw [numbers] at permZ
    have sortedZ : ((sortCanonicalRule3Keys keys).map keyZ).Pairwise (· ≥ ·) := by
      apply List.pairwise_map.mpr
      apply (pairwise_sortCanonicalRule3Keys keys).imp_of_mem
      intro x y hx hy good
      obtain ⟨_,rx⟩ := headers x hx
      obtain ⟨_,ry⟩ := headers y hy
      by_contra! bad
      exact good (root_lt rx ry bad)
    have nums := List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ a b => Nat.le_antisymm b a)
      sortedZ desc (permZ.trans perm)
    let order := (sortCanonicalRule3Keys keys).map (·.constitutional)
    let getZ := fun (v : CanonicalBranchKey) =>
      ((v.rule1a.head?.getD []).head?.map fun e => e.2.numerator).getD 0
    have zn : order.map getZ = zs := by simpa only [order,List.map_map] using nums
    have nonempty : order ≠ [] := fun e => ne (by simpa [e] using zn.symm)
    obtain ⟨tail,roots⟩ := merged_head (ks := order) (zs := getZ) nonempty (by
      intro k hk
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
      exact headers v hv)
    change ∃ _, root.rule1a ++ mergeCanonicalAtomicChildren order = _
    rw [root_layer carbon rootRead,roots,zn]
    exact ⟨tail,rfl⟩

open private RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary

def charge (m : RawMolecule) (t : Tree) := m.atomZAt (RingAlkeneAuxiliary.source t).atom

/-- Only local unsorted nuclear charges and their multiplicities are
supplied at the terminal carbon of the methylene path. -/
def Inventory (m : RawMolecule) (t : Tree) (zs : List Nat) : Prop :=
  (∀ c ∈ RingAlkeneAuxiliary.children t, labeled m c (charge m c)) ∧
    ((RingAlkeneAuxiliary.children t).map (charge m)).Perm zs ∧ zs.Pairwise (· ≥ ·)

instance (m : RawMolecule) (t : Tree) (zs : List Nat) : Decidable (Inventory m t zs) := by
  unfold Inventory
  infer_instance

private theorem terminal_carbon {m n t endAtom} (sp : Path m n t endAtom) : labeled m endAtom 6 := by
  induction sp with
  | stop z => exact z
  | step _ _ _ _ _ ih => exact ih

structure Ray (m : RawMolecule) (n : Nat) (zs : List Nat) (key : CanonicalRule3Key) where
  tree : Tree
  tip : Tree
  path : Path m n tree tip
  localCharges : Inventory m tip zs
  compiled : ∃ fuel depth back, key? m fuel depth back tree = some key

theorem ray_layers {m n zs key} (ray : Ray m n zs key) :
    ∃ tail : Layers, key.constitutional.rule1a = atom 6 ::
      stem n (if zs.isEmpty then [] else row zs :: tail) := by
  obtain ⟨d,p,b,hit⟩ := ray.compiled
  obtain ⟨_,_,_,tk,rest,tipRead,tipEq,keyEq⟩ := compiled_stem ray.path hit
  have z := terminal_carbon ray.path
  obtain ⟨tags,perm,desc⟩ := ray.localCharges
  cases zs with
  | nil =>
    have noKids : RingAlkeneAuxiliary.children ray.tip = [] := by
      simpa using List.Perm.nil_eq perm.symm
    have eqn := leaf_layer z noKids tipRead
    rw [tipEq] at eqn
    cases eqn
    exact ⟨[],keyEq⟩
  | cons a as =>
    obtain ⟨tail,eqn⟩ := inventory tipRead z (charge m) (a::as) (by simp) tags perm desc
    rw [tipEq] at eqn
    exact ⟨tail,by simpa [List.cons.inj eqn |>.2] using keyEq⟩

/-- On actual donor-component reads from any three certified occurrence
paths, both Rule 1a comparisons first differ in sphere min(t,k)+2. -/
theorem deciding_spheres {m t k p c r} (tip : Tip) (next : List Nat)
    (pendant : Ray m t tip.labels p) (closure : Ray m k [] c) (realArm : Ray m k (7::next) r) :
    let first := firstAt 1 p.constitutional.rule1a
    first c.constitutional.rule1a = some (min t k + 2, if t < k then tip.early else .gt) ∧
    first r.constitutional.rule1a = some (min t k + 2, if t < k then tip.early else .lt) := by
  obtain ⟨x,hp⟩ := ray_layers pendant
  obtain ⟨_,hc⟩ := ray_layers closure
  obtain ⟨y,hr⟩ := ray_layers realArm
  have nonempty : tip.labels.isEmpty = false := by cases tip <;> rfl
  simp only [nonempty,Bool.false_eq_true,if_false] at hp
  dsimp only
  rw [hp,hc,hr]
  have rr : ∃ later : Layer, row (7::next) = ([0],⟨7,1⟩) :: later := ⟨_,rfl⟩
  obtain ⟨later,rr⟩ := rr
  rw [rr]
  change firstAt 2 _ _ = _ ∧ firstAt 2 _ _ = _
  simp only [List.isEmpty_nil,List.isEmpty_cons,Bool.false_eq_true,if_false,if_true] at *
  rw [closure_frontier,real_frontier,Nat.add_comm 2]
  exact ⟨rfl,rfl⟩

/-- Passing exactly one ring arm in the production Rule 1a order has the
stem-length threshold even when the pendant branches below the terminal. -/
theorem production_crossing {m t k p c r} (tip : Tip) (next : List Nat)
    (pendant : Ray m t tip.labels p) (closure : Ray m k [] c) (realArm : Ray m k (7::next) r) :
    let ahead := fun other : CanonicalRule3Key => compareSparseCanonicalLayers compareCIPAtomicLabel
      p.constitutional.rule1a other.constitutional.rule1a == .gt
    (ahead c != ahead r) = decide (k ≤ t) := by
  obtain ⟨hc,hr⟩ := deciding_spheres tip next pendant closure realArm
  dsimp only
  rw [← firstAt_order 1 _ _,← firstAt_order 1 _ _,hc,hr]
  by_cases h : t < k
  · cases tip <;> simp [h,Tip.early,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_lt h]

end CyclicOximeTerminalInventory
assert_kernel_only CyclicOximeTerminalInventory.inventory
assert_kernel_only CyclicOximeTerminalInventory.deciding_spheres
assert_kernel_only CyclicOximeTerminalInventory.production_crossing
