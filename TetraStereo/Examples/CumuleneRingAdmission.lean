import TetraStereo.Examples.CumuleneRingPendant
import TetraStereo.Examples.CumuleneRingAxis

/-! Structural and valence admission of the ring family from its physical incidence rows. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine
set_option autoImplicit false
open private row incident full_row physical_order terminal_row axis_row far_row methyl_row donor_row fork_row
  stem_row alkyl_tip_row branch_row ethyl_row pathRow shared firstH startJunction endJunction
  from TetraStereo.Examples.CumuleneRingRawTrees
open private r start fork carbonCount carbonSpec hydrogenParents TetraStereo.Examples.CumuleneRingFamily.donor
  from TetraStereo.Examples.CumuleneRingFamily
open private head_hydrogen from TetraStereo.Examples.CumuleneRingAxis
open private paired_h_row from TetraStereo.Examples.CumuleneRingReturn
open private endH endH_row from TetraStereo.Examples.CumuleneRingPendant
open private supported from TetraStereo.Engine.RingCoreCopies

private abbrev bare (k v : Nat) := start k 4 ≤ v ∧ v < start k 4+k
private def valence (k v : Nat) := if v = fork k then 3 else if bare k v then 2
  else if v < carbonCount k then 4 else 1

private def RowContract (k v : Nat) : Prop :=
  let es := row k v
  (es.map Prod.fst).Nodup ∧ (es.map (fun e => e.2.order)).sum = valence k v ∧
    ((v = fork k ∨ bare k v) → es.length = valence k v ∧ ∀ e ∈ es, e.2 = .single ∧ e.1 < carbonCount k)

local macro "check_row" : tactic => `(tactic|
  (simp (disch := omega) [RowContract,valence,bare,ParsedBondKind.order,pathRow,firstH,startJunction,
    endJunction,shared,TetraStereo.Examples.CumuleneRingFamily.donor,fork,start,r,far,carbonCount] at * <;>
    (try split_ifs at * <;> simp_all) <;> omega))

set_option maxHeartbeats 3000000 in
private theorem row_contract (k v : Nat) (hv : v < (molecule k).atomCount) : RowContract k v := by
  -- Addresses before the arms consist of the axis followed by methyl, donor and charged fork.
  by_cases zero : v=0
  · subst v; unfold RowContract; rw [terminal_row]; check_row
  by_cases mid : v<far k
  · unfold RowContract; rw [axis_row k v (by omega) mid]; check_row
  by_cases endC : v=far k
  · subst v; unfold RowContract; rw [far_row]; check_row
  by_cases h₀ : v < start k 0
  · have cases : v=far k+1 ∨ v=shared k ∨ v=fork k := by
      simp [start,far,shared,TetraStereo.Examples.CumuleneRingFamily.donor,fork] at h₀ mid endC ⊢; omega
    rcases cases with rfl | rfl | rfl <;> unfold RowContract
    · rw [methyl_row]; check_row
    · rw [donor_row]; check_row
    · rw [fork_row]; check_row
  by_cases arms : v < start k 4
  · have choose : ∃ i < 4, ∃ j < k+3, v=start k i+j := by
      have step (i : Nat) : start k (i+1) = start k i+(k+3) := by simp [start,r,Nat.succ_mul]; omega
      by_cases h : v < start k 1
      · exact ⟨0,by decide,v-start k 0,by have hstep : start k 1 = _ := step 0; omega,by omega⟩
      by_cases g : v < start k 2
      · exact ⟨1,by decide,v-start k 1,by have hstep : start k 2 = _ := step 1; omega,by omega⟩
      by_cases f : v < start k 3
      · exact ⟨2,by decide,v-start k 2,by have hstep : start k 3 = _ := step 2; omega,by omega⟩
      · exact ⟨3,by decide,v-start k 3,by have hstep : start k 4 = _ := step 3; omega,by omega⟩
    obtain ⟨i,hi,j,hj,eq⟩ := choose
    by_cases tip : i=3 ∧ j=k+2
    · have id : v=start k 4-1 := by rw [eq,tip.1,tip.2]; simp [start,r]; omega
      rw [id]; unfold RowContract; rw [alkyl_tip_row]; check_row
    · rw [eq]; unfold RowContract; rw [stem_row k i j hi hj (by tauto)]
      interval_cases i <;> by_cases first : j=0 <;> by_cases last : j=k+2 <;> check_row
  by_cases small : v < start k 4+k
  · have eq : v=start k 4+(v-start k 4) := by omega
    have hr := branch_row k (v-start k 4) (by omega)
    dsimp only at hr
    rw [← eq] at hr
    clear eq
    unfold RowContract; rw [hr]; by_cases z : v-start k 4=0 <;> check_row
  by_cases c : v < carbonCount k
  · have choice : v=start k 4+k ∨ v=start k 4+k+1 := by simp [carbonCount] at c; omega
    rcases choice with rfl | rfl
    · unfold RowContract; rw [(ethyl_row k).1]; by_cases z : k=0 <;> check_row
    · unfold RowContract; rw [(ethyl_row k).2]; check_row
  by_cases head : v < carbonCount k+5
  · have eq : v=carbonCount k+(v-carbonCount k) := by omega
    have hr := head_hydrogen k (v-carbonCount k) (by omega)
    rw [← eq] at hr
    clear eq
    unfold RowContract; rw [hr]; check_row
  by_cases paired : v < endH k
  · let q := v-(carbonCount k+5)
    let u := start k 0+q/2
    have hi : u < start k 4 := by dsimp [u,q]; simp [endH,start,carbonCount,r] at *; omega
    have hr := paired_h_row k u (q%2) (by simp [u]) hi (by omega)
    have eq : firstH k u+q%2=v := by simp [firstH,u,q]; omega
    rw [eq] at hr
    unfold RowContract; rw [hr]; check_row
  · have eq : endH k+(v-endH k)=v := by omega
    have hi : v-endH k < 6 := by rw [atom_count] at hv; simp [endH,carbonCount,start,r]; omega
    have hr := endH_row k (v-endH k) hi
    rw [eq] at hr
    unfold RowContract; rw [hr]; check_row

private def otherEnd (v : Nat) (b : RawBond) := (incident v b).map Prod.fst

private theorem neighbors (k v : Nat) : (molecule k).writtenNeighbors v = (row k v).map Prod.fst := by
  rw [← full_row,List.map_filterMap]
  change List.filterMap _ _ = _
  congr 1
  funext b
  by_cases hs : b.source=v <;> by_cases ht : b.target=v <;> simp [incident,hs,ht]

private theorem endpoints (u v : Nat) (b : RawBond) : otherEnd u b = some v ↔
    (b.source=u ∧ b.target=v) ∨ (b.source=v ∧ b.target=u) := by
  by_cases hs : b.source=u <;> by_cases ht : b.target=u <;> simp_all [otherEnd,incident]

private theorem membership (k u v : Nat) : v ∈ (molecule k).writtenNeighbors u ↔
    ∃ b ∈ (molecule k).bonds, (b.source=u ∧ b.target=v) ∨ (b.source=v ∧ b.target=u) := by
  rw [neighbors,← full_row,List.map_filterMap,List.mem_filterMap]
  exact exists_congr fun b => and_congr_right fun _ => endpoints u v b

private theorem unique_keys (bs : List RawBond) (rows : ∀ v, (bs.filterMap (otherEnd v)).Nodup) :
    (bs.map RawBond.edgeKey).Nodup := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · rintro h
      obtain ⟨c,hc,key⟩ := List.mem_map.mp h
      have same := congrArg Prod.fst key
      have top := congrArg Prod.snd key
      simp only [RawBond.edgeKey] at same top
      have dup : otherEnd b.source c = some b.target := by
        apply (endpoints _ _ _).mpr
        by_cases h : c.source ≤ c.target <;> by_cases g : b.source ≤ b.target <;>
          simp [min_def,max_def,h,g] at same top <;> omega
      have hit : otherEnd b.source b = some b.target := (endpoints _ _ _).mpr (.inl ⟨rfl,rfl⟩)
      have distinct := rows b.source
      rw [List.filterMap_cons_some hit,List.nodup_cons] at distinct
      exact distinct.1 (List.mem_filterMap.mpr ⟨c,hc,dup⟩)
    · apply ih
      intro v
      exact ((List.sublist_cons_self b bs).filterMap (otherEnd v)).nodup (rows v)

private theorem edge_unique (k : Nat) : (molecule k).BondRecordsUnique := by
  apply unique_keys
  intro v
  by_cases inside : v < (molecule k).atomCount
  · have eq : (molecule k).bonds.filterMap (otherEnd v) = (row k v).map Prod.fst := by
      rw [← full_row,List.map_filterMap]; rfl
    rw [eq]; exact (row_contract _ _ inside).1
  · have no : (molecule k).bonds.filterMap (otherEnd v) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro b hb
      have h := (wellFormed k b hb)
      simp only [RawMolecule.BondEndpointsOK] at h
      simp [otherEnd,incident,show b.source ≠ v by omega,show b.target ≠ v by omega]
    simp [no]

/-- Both the unordered edge table and the written-neighbour table pass the production checks. -/
theorem structural_admission (k : Nat) : (molecule k).StereochemicalAdmissible := by
  refine ⟨⟨wellFormed k,edge_unique k⟩,?_⟩
  unfold RawMolecule.WrittenNeighborExact RawMolecule.writtenNeighborExact?
  apply List.all_eq_true.mpr
  intro u hu
  have inside := List.mem_range.mp hu
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  refine ⟨⟨by rw [neighbors]; exact (row_contract _ _ inside).1,?_⟩,?_⟩
  · intro v hv
    obtain ⟨b,hb,edge⟩ := (membership _ _ _).mp hv
    have h := wellFormed k b hb
    simp only [RawMolecule.BondEndpointsOK] at h
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · intro v _
    rw [membership,RingHydrogenCertificate.bondOrder_pos_iff]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    obtain ⟨b,hb,edge⟩ := h
    have ne := (wellFormed k b hb).2.2
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem order_sum (k v : Nat) (inside : v < (molecule k).atomCount) :
    (molecule k).incidentBondOrderSum v = valence k v := by
  rw [← (row_contract k v inside).2.1,← full_row]
  unfold RawMolecule.incidentBondOrderSum
  generalize (molecule k).bonds = bs
  suffices ∀ z, bs.foldl (fun n (b : RawBond) => if b.source == v || b.target == v then n+b.kind.order else n) z =
      z + (((bs.filterMap (incident v)).map (fun e => e.2.order)).sum) by simpa using this 0
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro z
    simp only [Bool.or_eq_true,beq_iff_eq] at ih
    by_cases hs : b.source=v <;> by_cases ht : b.target=v <;>
      simp [incident,hs,ht,ih,Nat.add_assoc]

private theorem ray_order (k u v : Nat) (t : ParsedBondKind) (hit : (v,t) ∈ row k u) :
    (molecule k).bondOrder u v = t.order := by
  rw [← full_row,List.mem_filterMap] at hit
  obtain ⟨b,hb,hit⟩ := hit
  have real := physical_order k b hb
  unfold incident at hit
  split at hit
  · simp_all
  · split at hit
    · rw [RawMolecule.bondOrder_symm]; simp_all
    · simp at hit

private theorem exceptional (k v : Nat) (inside : v < (molecule k).atomCount)
    (caseOf : v=fork k ∨ bare k v) :
    ((molecule k).writtenNeighbors v).length = valence k v ∧
    ∀ w ∈ (molecule k).writtenNeighbors v, (molecule k).bondOrder v w = 1 ∧ (molecule k).atomZAt w = 6 := by
  have ⟨len,all⟩ := (row_contract _ _ inside).2.2 caseOf
  rw [neighbors]
  refine ⟨by simpa using len,?_⟩
  rintro w hw
  obtain ⟨⟨w,t⟩,hit,rfl⟩ := List.mem_map.mp hw
  obtain ⟨rfl,carbon⟩ := all _ hit
  have bound : w < (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r] at carbon; omega
  exact ⟨ray_order _ _ _ _ hit,by rw [physical_element _ _ bound,if_pos carbon]⟩

/-- The charged fork and all declared divalent carbons satisfy the specialized executable
valence checks, including the required order and element of every incident partner. -/
theorem auxiliary_supported (k : Nat) : supported (molecule k) true true = true := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true,RawMolecule.stereochemicalAdmissible?_eq_true_iff]
  refine ⟨⟨structural_admission k,?_⟩,?_⟩
  · intro b hb
    rw [(edge_spec k b hb).2]
    split <;> rfl
  simp only [List.forall_mem_iff_getElem,List.getElem_zipIdx,List.length_zipIdx,Nat.zero_add]
  intro v inside
  have size : v < (molecule k).atomCount := inside
  have sum := order_sum k v size
  by_cases carbon : v < carbonCount k
  · have read : (molecule k).atoms[v] = carbonSpec k v := by
      change ((_ ++ _) : List AtomSpec)[v] = _
      rw [List.getElem_append_left (by simpa using carbon)]
      simp
    rw [read]
    by_cases charged : v = fork k
    · subst v
      have ⟨len,all⟩ := exceptional _ _ size (Or.inl rfl)
      simp [valence] at len
      simpa [carbonSpec,AtomSpec.aliphatic,AtomSpec.explicitHydrogens,len] using all
    · by_cases low : bare k v
      · have ⟨len,all⟩ := exceptional _ _ size (Or.inr low)
        have ⟨lo,hi⟩ := low
        simp [valence,charged,bare,lo,hi] at len sum
        simpa [carbonSpec,charged,lo,hi,AtomSpec.aliphatic,AtomSpec.explicitHydrogens,len,sum] using all
      · have h : ¬ (start k 4 ≤ v ∧ v < start k 4+k) := low
        simp [carbonSpec,charged,h,AtomSpec.aliphatic,AtomSpec.explicitHydrogens,sum,valence,carbon]
  · have h : ¬bare k v := by unfold bare; simp [carbonCount] at carbon; omega
    have different : v ≠ fork k := by simp [carbonCount,start,r,fork] at carbon ⊢; omega
    have read : (molecule k).atoms[v] = .aliphatic .H := by
      change ((_ ++ _) : List AtomSpec)[v] = _
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt carbon)]
      simp
    simp [read,AtomSpec.aliphatic,AtomSpec.explicitHydrogens,sum,valence,carbon,h,different]

end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.auxiliary_supported
