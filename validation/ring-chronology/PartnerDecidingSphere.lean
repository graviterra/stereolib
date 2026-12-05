import PartnerTetherExclusion

/-! A finite upper bound on the first strict Rule 1a decision for every
shared-donor ring and every projection. -/
namespace PartnerDecidingSphere
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerDonorBranches PartnerCutSpheres PartnerLocalPrefix RingAlkeneAuxiliary
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private returned_side four_rays from PartnerDonorHalogens
open private donorPath from PartnerHalogenSpheres
open private strict_take from TetraStereo.Engine.RingCoreDistance

/-- The sphere number is one-based. All comparisons use the addressed,
rational Rule 1a rows. Each component is read only through the given horizon. -/
def firstDecision? (m : RawMolecule) (h : Nat) (a b : CanonicalSourceTree) : Option (Nat × Ordering) := do
  let x ← observe? m h a
  let y ← observe? m h b
  let j ← (List.range h).find? (fun i => x.take (i+1) != y.take (i+1))
  return (j+1,compareTable (x.take (j+1)) (y.take (j+1)))

private theorem first_in_range (pred : Nat → Bool) (h : Nat) (existsHit : ∃ j < h, pred j = true) :
    ∃ j < h, (List.range h).find? pred = some j ∧ pred j = true ∧ ∀ i < j, pred i = false := by
  induction h with
  | zero => obtain ⟨_,h,_⟩ := existsHit; omega
  | succ h ih =>
    by_cases prior : ∃ j < h, pred j = true
    · obtain ⟨j,lt,found,yes,earlier⟩ := ih prior
      exact ⟨j,by omega,by simp [List.range_succ,List.find?_append,found],yes,earlier⟩
    · have no (i) (small : i < h) : pred i = false := Bool.eq_false_iff.mpr (fun yes => prior ⟨i,small,yes⟩)
      have empty : (List.range h).find? pred = none := List.find?_eq_none.mpr
        (fun i hi => by simp [no i (List.mem_range.mp hi)])
      obtain ⟨j,small,yes⟩ := existsHit
      have eq : j = h := by by_contra diff; exact prior ⟨j,by omega,yes⟩
      subst j
      exact ⟨h,by omega,by simp [List.range_succ,List.find?_append,empty,yes],yes,no⟩

private theorem find_congr {α : Type} {p q : α → Bool} (l : List α) (agree : ∀ i ∈ l, p i = q i) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.find?_cons,agree a List.mem_cons_self,ih (fun i hi => agree i (List.mem_cons_of_mem _ hi))]

private def valueRow (key : CanonicalBranchKey) (d : Nat) := (mapCanonicalAtomicLayers key.rule1a).getD d []

private theorem row_map (k : CanonicalBranchKey) (d : Nat) :
    valueRow k d = (k.rule1a.getD d []).map canonicalAtomicEntryValue := by
  simp only [valueRow,mapCanonicalAtomicLayers,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : k.rule1a[d]? <;> rfl

private theorem prefix_ne_of_row {x y : Table} {d : Nat} (row : x.getD d [] ≠ y.getD d []) :
    x.take (d+1) ≠ y.take (d+1) := by
  intro same
  apply row
  have eq := congrArg (fun t : Table => t[d]?) same
  simp only [List.getElem?_take_of_lt (Nat.lt_succ_self d)] at eq
  simp only [List.getD_eq_getElem?_getD,eq]

/-- The first strict decision is recovered by a bounded local reading.
It agrees with the full production comparison. All earlier rational
Rule 1a prefixes agree, even if either component continues past the horizon. -/
theorem bounded_decision {m : RawMolecule} {a b f g da db ba bb x y d}
    (left : readSide m f da ba a = some x) (right : readSide m g db bb b = some y)
    (different : valueRow x.constitutional d ≠ valueRow y.constitutional d) :
    ∃ j ≤ d, ∃ order, firstDecision? m (d+1) a b = some (j+1,order) ∧ order ≠ .eq ∧
      (table x).take j = (table y).take j ∧ (table x).take (j+1) ≠ (table y).take (j+1) ∧
      compareSparseCanonicalLayers compareCIPAtomicLabel x.constitutional.rule1a y.constitutional.rule1a = order := by
  let xx := table x
  let yy := table y
  let pred := fun i : Nat => xx.take (i+1) != yy.take (i+1)
  have hit : pred d = true := by simpa [pred,xx,yy] using prefix_ne_of_row different
  obtain ⟨j,small,find,yes,prior⟩ := first_in_range pred (d+1) ⟨d,by omega,hit⟩
  have neq : xx.take (j+1) ≠ yy.take (j+1) := by simpa [pred] using yes
  have pre : xx.take j = yy.take j := by
    cases j with
    | zero => rfl
    | succ j => simpa [pred] using prior j (by omega)
  let o := compareTable (xx.take (j+1)) (yy.take (j+1))
  have strict : o ≠ .eq := fun eq => neq ((compareSparseCanonicalLayers_rat_eq_iff _ _).mp eq)
  have search := find_congr (List.range (d+1)) (p := fun i =>
    ((xx.take (d+1)).take (i+1) != (yy.take (d+1)).take (i+1))) (q := pred)
    (by intro i hi; have h := List.mem_range.mp hi; simp [pred,List.take_take,Nat.min_eq_left (by omega : i+1 ≤ d+1)])
  refine ⟨j,by omega,o,?_,strict,pre,neq,?_⟩
  · unfold firstDecision?
    rw [prefix_of_component left,prefix_of_component right]
    change (do
      let i ← (List.range (d+1)).find? (fun i => (xx.take (d+1)).take (i+1) != (yy.take (d+1)).take (i+1))
      pure (i+1,compareTable ((xx.take (d+1)).take (i+1)) ((yy.take (d+1)).take (i+1)))) = some (j+1,o)
    rw [search,find]
    simp [o,List.take_take,Nat.min_eq_left (by omega : j ≤ d)]
  · rw [← compare_projection]
    exact strict_take _ _ _ _ strict

/-- At the marker sphere the incoming table contains an atomic value that
occurs nowhere in the tether table. Both are keys returned by the production
donor reader. A strict comparison must therefore have occurred by this sphere. -/
theorem donor_decides (n : Nat) (once high right : Bool) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let d := 2*n+7
    ∃ t rays, comparisonRoot? m 0 = some t ∧
      donorRays? m 0 (donorPath n right) (RingCoreCopies.project core policy t) = some rays ∧ rays.length = 4 ∧
      ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        valueRow a.key d ≠ valueRow b.key d ∧
        ∃ (c : Cursor) (back out : CanonicalSourceTree), RingTwoSidedDonors.follow? (donorPath n right)
            ⟨RingCoreCopies.project core policy t,none⟩ = some c ∧ c.back = some back ∧
          (source back).atom = a.atom ∧ out ∈ children c.tree ∧ (source out).atom = b.atom ∧
          ∃ j ≤ d, ∃ order, firstDecision? m (d+1) back out = some (j+1,order) ∧ order ≠ .eq ∧
          (mapCanonicalAtomicLayers a.key.rule1a).take j = (mapCanonicalAtomicLayers b.key.rule1a).take j ∧
          (mapCanonicalAtomicLayers a.key.rule1a).take (j+1) ≠ (mapCanonicalAtomicLayers b.key.rule1a).take (j+1) ∧
          compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a = order ∧
          donorRayBefore m a b = (order == .gt) := by
  intro m d
  obtain ⟨t,built,c,back,out,ka,kb,_,_,pa,_,walk,prev,pid,mem,oid,ra,rb,_,_,_,_,_,_,_,_,marked,_⟩ :=
    PartnerHalogenEntries.paired_entries n once high right core policy
  obtain ⟨rays,got⟩ := PartnerDonorHalogens.donor_read n once high right built core policy
  have ma := returned_side walk got (s := back) (by simp [Cursor.sides,prev]) ra
  have mb := returned_side walk got (s := out) (List.mem_append_right _ mem) rb
  have diff : valueRow ka.constitutional d ≠ valueRow kb.constitutional d := by
    intro same
    rw [row_map,row_map] at same
    let lab : CIPAtomicLabel := ⟨if high then 35 else 9,1⟩
    have hm : canonicalAtomicEntryValue (pa,lab) ∈ (ka.constitutional.rule1a.getD d []).map canonicalAtomicEntryValue := List.mem_map.mpr ⟨(pa,lab),marked,rfl⟩
    rw [same] at hm
    obtain ⟨⟨p,l⟩,seen,e⟩ := List.mem_map.mp hm
    have no := PartnerTetherExclusion.tether_excludes n once high right built core policy walk mem oid rb d seen
    have equal := congrArg Prod.snd e
    change canonicalLabelValue l = canonicalLabelValue lab at equal
    cases high <;> simp [lab,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator] at equal no <;> tauto
  obtain ⟨j,limit,o,run,strict,prior,split,cmp⟩ := bounded_decision ra rb diff
  refine ⟨t,rays,built,got,four_rays got,_,ma,_,mb,pid,oid,diff,c,back,out,walk,prev,rfl,mem,rfl,
    j,limit,o,run,strict,prior,split,cmp,?_⟩
  simp [donorRayBefore,cmp,strict]

end PartnerDecidingSphere
assert_kernel_only PartnerDecidingSphere.bounded_decision
assert_kernel_only PartnerDecidingSphere.donor_decides
