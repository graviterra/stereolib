import TetraStereo.Engine.RingOximeClosureFamily

/-! Exact domain of the mixed Rule 1b reader on compiled arms and raw oxime
inputs. An independent order can be chosen at every occurrence. -/
namespace TetraStereo.Engine.RingOximeClosureExact
open OneCenter RawMolecule RingAlkeneAuxiliary RingAlkeneDonors RingOximeClosureChoices
open LocalizedGenericMarkedRecalculation (Geometry mirror)
open private common? common_all profiles? decideBoth? from TetraStereo.Engine.RingOximeClosureChoices
open private mixed_complete from TetraStereo.Engine.RingOximeClosureFamily
open private saturatedArmKey? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

mutual
  theorem of_variant (l l' : Tree) {x} (mem : x ∈ variants l l') : Mix l l' x := by
    cases l with
    | node s f =>
      cases l' with
      | node t g =>
        obtain ⟨u,hu,h,hh,rfl⟩ := (by simpa only [variants,List.mem_flatMap,List.mem_map] using mem :
          ∃ u ∈ (if s == t then [s] else [s,t]), ∃ h ∈ forestVariants f g, RingAlkeneDonors.Tree.node u h = x)
        apply Mix.node _ (of_forest_variant f g hh)
        split at hu <;> simp_all
  theorem of_forest_variant (f g : Forest) {h} (mem : h ∈ forestVariants f g) : ForestMix f g h := by
    cases f with
    | nil =>
      cases g <;> simp [forestVariants] at mem
      subst h
      exact .nil
    | cons a b x f =>
      cases g with
      | nil => simp [forestVariants] at mem
      | cons c d y g =>
        by_cases ha : a = c
        · subst c
          by_cases hb : b = d
          · subst d
            simp only [forestVariants,beq_self_eq_true,Bool.and_self,if_true,List.mem_flatMap,List.mem_map] at mem
            obtain ⟨z,hz,t,ht,rfl⟩ := mem
            exact .cons (of_variant x y hz) (of_forest_variant f g ht)
          · simp [forestVariants,hb] at mem
        · simp [forestVariants,ha] at mem
end

theorem variant_iff {l r x} : x ∈ variants l r ↔ Mix l r x :=
  ⟨of_variant l r, Mix.mem⟩

mutual
  /-- Count independent disagreements without materializing the mixed trees.
  An incompatible tree shape or sibling rank gives no family. -/
  def differences : Tree → Tree → Option Nat
    | .node s f,.node t g => (forestDifferences f g).map (fun n => if s = t then n else n+1)
  def forestDifferences : Forest → Forest → Option Nat
    | .nil,.nil => some 0
    | .cons a b x f,.cons c d y g => do
      guard (a == c && b == d)
      return (← differences x y) + (← forestDifferences f g)
    | _,_ => none
end

private def count (n : Option Nat) := (n.map (fun k => 2^k)).getD (0 : Nat)

private theorem cross_length {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) :
    (xs.flatMap (fun x => ys.map (f x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem cross_nodup {α β γ : Type} {f : α → β → γ} {xs : List α} {ys : List β}
    (inj : ∀ a b c d, f a b = f c d → a = c ∧ b = d) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (f x))).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => hy.map (fun b d h => (inj a b a d h).2),?_⟩
  apply hx.imp
  intro a c ne z ha hc
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨d,_,h⟩ := List.mem_map.mp hc
  exact ne (inj c d a b h).1.symm

mutual
  theorem variant_count (l l' : Tree) : (variants l l').length = count (differences l l') := by
    cases l with
    | node s f =>
      cases l' with
      | node t g =>
        rw [variants,cross_length,forest_count]
        cases h : forestDifferences f g <;> by_cases eqn : s = t <;>
          simp [differences,h,eqn,count,pow_succ,Nat.mul_comm]
  theorem forest_count (f g : Forest) : (forestVariants f g).length = count (forestDifferences f g) := by
    cases f with
    | nil => cases g <;> rfl
    | cons a b x f =>
      cases g with
      | nil => rfl
      | cons c d y g =>
        by_cases eqn : a = c ∧ b = d
        · obtain ⟨rfl,rfl⟩ := eqn
          simp only [forestVariants,beq_self_eq_true,Bool.and_self,if_true,cross_length,variant_count x y,forest_count f g]
          cases h : differences x y <;> cases k : forestDifferences f g <;>
            simp [forestDifferences,h,k,count,pow_add]
        · simp [forestVariants,forestDifferences,eqn,guard,count]
end

/-- Each disagreeing occurrence doubles the number of distinct orders. -/
theorem length_of_differences {l r : Tree} {k : Nat} (h : differences l r = some k) :
    (variants l r).length = 2^k := by
  simp [variant_count,h,count]

theorem empty_of_incompatible {l r : Tree} (h : differences l r = none) :
    variants l r = [] := by
  apply List.length_eq_zero_iff.mp
  simp [variant_count,h,count]

mutual
  theorem variant_nodup (l l' : Tree) : (variants l l').Nodup := by
    cases l with
    | node s f =>
      cases l' with
      | node t g =>
        apply cross_nodup (fun _ _ _ _ h => RingAlkeneDonors.Tree.node.inj h) _ (forest_nodup f g)
        split <;> simp_all
  theorem forest_nodup (f g : Forest) : (forestVariants f g).Nodup := by
    cases f with
    | nil => cases g <;> simp [forestVariants]
    | cons a b x f =>
      cases g with
      | nil => simp [forestVariants]
      | cons c d y g =>
        rw [forestVariants]
        split
        · exact cross_nodup (fun _ _ _ _ h => ⟨(Forest.cons.inj h).2.2.1,(Forest.cons.inj h).2.2.2⟩)
            (variant_nodup x y) (forest_nodup f g)
        · simp
end

private theorem common_member {α β : Type} [DecidableEq β] {xs : List α} {read : α → Option β} {v}
    (h : common? xs read = some v) : ∃ x, x ∈ xs := by
  cases xs <;> simp_all [common?]

/-- A populated choice space and the native decisions for all legal mixtures,
including orders chosen differently on the two arms. -/
def Common (d : Nat) (g : Geometry) (l l' r r' : Tree) (k : Reading) : Prop :=
  (∃ x, Mix l l' x) ∧ (∃ y, Mix r r' y) ∧
  ∀ x y, Mix l l' x → Mix r r' y →
    compareTrees? d x y g = some k.1 ∧ compareTrees? d x y (mirror g) = some k.2

theorem mixed_iff {d g l l' r r' k} : mixed? d g l l' r r' = some k ↔ Common d g l l' r r' k := by
  constructor
  · intro h
    have law (x y) (hx : Mix l l' x) (hy : Mix r r' y) := mixed_sound h hx hy
    unfold mixed? at h
    obtain ⟨ls,hl,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha⟩ := common_member h
    obtain ⟨b,hb⟩ := common_member (common_all h ha)
    obtain ⟨x,hx,_⟩ := RingRetainedUnitPass.forOutput hl ha
    obtain ⟨y,hy,_⟩ := RingRetainedUnitPass.forOutput hr hb
    exact ⟨⟨x,of_variant _ _ hx⟩,⟨y,of_variant _ _ hy⟩,law⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,all⟩
    apply mixed_complete (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hx.mem))
      (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hy.mem))
    exact fun a ha b hb => all a b (of_variant _ _ ha) (of_variant _ _ hb)

/-- One possible observable, including an unreadable geometry. -/
def Possible (d : Nat) (g : Geometry) (l l' r r' : Tree) (out : Option Reading) : Prop :=
  ∃ x y, Mix l l' x ∧ Mix r r' y ∧
    (do return (← compareTrees? d x y g, ← compareTrees? d x y (mirror g))) = out

private theorem result_eq {x y : Option RingRetainedStereoDecision.Result} {k : Reading} :
    (do return (← x, ← y)) = some k ↔ x = some k.1 ∧ y = some k.2 := by
  rcases k with ⟨a,b⟩
  cases x <;> cases y <;> simp

theorem singleton_iff {d g l l' r r' k} :
    mixed? d g l l' r r' = some k ↔
    Possible d g l l' r r' (some k) ∧ ∀ out, Possible d g l l' r r' out → out = some k := by
  rw [mixed_iff]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,all⟩
    refine ⟨⟨x,y,hx,hy,result_eq.mpr (all x y hx hy)⟩,?_⟩
    rintro out ⟨u,v,hu,hv,eqn⟩
    exact eqn.symm.trans (result_eq.mpr (all u v hu hv))
  · rintro ⟨⟨x,y,hx,hy,_⟩,unique⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun u v hu hv => result_eq.mp (unique _ ⟨u,v,hu,hv,rfl⟩)⟩

/-- With inhabited arms and readable comparisons, failure is equivalent to
two conflicting readings realized by concrete legal choices. -/
theorem refusal_iff_conflict {d g l l' r r'} {x y}
    (hl : Mix l l' x) (hr : Mix r r' y) (readable : ¬Possible d g l l' r r' none) :
    mixed? d g l l' r r' = none ↔ ∃ a b : Reading, a ≠ b ∧
      Possible d g l l' r r' (some a) ∧ Possible d g l l' r r' (some b) := by
  classical
  let baseline : Option Reading := do return (← compareTrees? d x y g, ← compareTrees? d x y (mirror g))
  have ex : Possible d g l l' r r' baseline := ⟨x,y,hl,hr,rfl⟩
  cases h : baseline with
  | none => exact (readable (h ▸ ex)).elim
  | some a =>
    have witness : Possible d g l l' r r' (some a) := h ▸ ex
    constructor
    · intro no
      by_contra! noConflict
      have unique (out) (w : Possible d g l l' r r' out) : out = some a := by
        cases out with
        | none => exact (readable w).elim
        | some b =>
          by_contra ne
          exact noConflict a b (fun eq => ne (congrArg some eq.symm)) witness w
      have assigned := singleton_iff.mpr ⟨witness,unique⟩
      rw [no] at assigned
      contradiction
    · rintro ⟨b,c,ne,wb,wc⟩
      cases hit : mixed? d g l l' r r' with
      | none => rfl
      | some k =>
        have all := (singleton_iff.mp hit).2
        exact (ne (Option.some.inj ((all _ wb).trans (all _ wc).symm))).elim

/-- Exact molecular admission. The constitutional tie and source digraph
are required, and every imine-copy projection must have a common reading. -/
theorem raw_iff {m i n first second g k} : raw? m i n first second g = some k ↔
    ∃ left right tree, saturatedArmKey? m i first = some left ∧ saturatedArmKey? m i second = some right ∧
      compareCanonicalBranchKeys? left right = some .eq ∧ coreTree? m i [(i,n)] = some tree ∧
      ∀ chosen, chosen.Sublist [(i,n)] →
        let v := RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree
        ∃ l l' r r', arm? m i first v .construction = some l ∧ arm? m i first v .auxiliary = some l' ∧
          arm? m i second v .construction = some r ∧ arm? m i second v .auxiliary = some r' ∧
          Common (m.atomCount+2) g l l' r r' k := by
  have view (v : CanonicalSourceTree) : view? m i first second g v = some k ↔
      ∃ l l' r r', arm? m i first v .construction = some l ∧ arm? m i first v .auxiliary = some l' ∧
        arm? m i second v .construction = some r ∧ arm? m i second v .auxiliary = some r' ∧
        Common (m.atomCount+2) g l l' r r' k := by
    simp [view?,Option.bind_eq_some_iff,mixed_iff]
  constructor
  · intro h
    unfold raw? at h
    obtain ⟨left,hl,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨right,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,tie,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tree,root,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨left,right,tree,hl,hr,by simpa [guard] using tie,root,
      fun chosen sub => (view _).mp ((RingCoreCopies.projectionConsensus_iff ..).mp h chosen sub)⟩
  · rintro ⟨left,right,tree,hl,hr,tie,root,all⟩
    simpa [raw?,hl,hr,tie,root] using (RingCoreCopies.projectionConsensus_iff [(i,n)] tree (view? m i first second g) k).mpr
      (fun chosen sub => (view _).mpr (all chosen sub))

end TetraStereo.Engine.RingOximeClosureExact
assert_kernel_only TetraStereo.Engine.RingOximeClosureExact.raw_iff
assert_kernel_only TetraStereo.Engine.RingOximeClosureExact.variant_count
assert_kernel_only TetraStereo.Engine.RingOximeClosureExact.variant_nodup
assert_kernel_only TetraStereo.Engine.RingOximeClosureExact.refusal_iff_conflict
