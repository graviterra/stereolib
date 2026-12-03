import TetraStereo.Examples.CumuleneRingAdmission

/-! Perception of the maximal cumulene from the physical bond table. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine
set_option autoImplicit false

/-- Local double-neighbour certificate for a consecutively numbered axis.
Other components may occur provided they have no degree-one double-bond vertex. -/
structure AxisRows (m : RawMolecule) (p : Nat) : Prop where
  extended : 2 ≤ p
  inRange : p < m.atomCount
  first : m.doubleBondNeighbors 0 = [1]
  last : m.doubleBondNeighbors p = [p-1]
  middle : ∀ v, 0 < v → v < p → m.doubleBondNeighbors v = [v-1,v+1]
  outside : ∀ v, p < v → v < m.atomCount → (m.doubleBondNeighbors v).length ≠ 1

namespace AxisRows
variable {m : RawMolecule} {p : Nat} (rows : AxisRows m p)
include rows

private theorem forward (n v fuel : Nat) (pos : 0 < v) (dist : v+n=p) (enough : n ≤ fuel) :
    m.walkCumulatedChain fuel (v-1) v = List.range' v (n+1) := by
  induction n generalizing v fuel with
  | zero =>
    have eq : v=p := by omega
    subst v
    cases fuel <;> simp [RawMolecule.walkCumulatedChain,rows.last,List.range'_succ]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [RawMolecule.walkCumulatedChain,rows.middle v pos (by omega)]
      have distinct : v+1 ≠ v-1 := by omega
      have step := ih (v+1) fuel (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at step
      simp [distinct,step,List.range'_succ]

private theorem backward (v fuel : Nat) (small : v < p) (enough : v ≤ fuel) :
    m.walkCumulatedChain fuel (v+1) v = (List.range (v+1)).reverse := by
  induction v generalizing fuel with
  | zero =>
    cases fuel <;> simp [RawMolecule.walkCumulatedChain,rows.first,List.range_succ]
  | succ v ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [RawMolecule.walkCumulatedChain,rows.middle (v+1) (by omega) small]
      have different : v ≠ v+1+1 := by omega
      simp [different,List.range_succ (n := v+1),ih fuel (by omega) (by omega)]

/-- Exact output of the production scanner, including suppression of the reverse walk. -/
theorem scan : m.extendedDoubleBondChains = [List.range (p+1)] := by
  let visit := fun endpoint : Nat =>
    match m.doubleBondNeighbors endpoint with
    | [next] =>
      let chain := endpoint :: m.walkCumulatedChain (m.atomCount+1) endpoint next
      match chain.getLast? with
      | some other =>
        if 2 < chain.length && endpoint < other && (m.doubleBondNeighbors other).length == 1
        then some chain else none
      | none => none
    | _ => none
  change (List.range m.atomCount).filterMap visit = _
  have hp := rows.extended
  have hm := rows.inRange
  have front : 0 :: m.walkCumulatedChain (m.atomCount+1) 0 1 = List.range (p+1) := by
    rw [rows.forward (p-1) 1 _ (by omega) (by omega) (by omega)]
    simp [List.range_eq_range',List.range'_succ (s := 0) (n := p),show p-1+1=p by omega]
  have rear : p :: m.walkCumulatedChain (m.atomCount+1) p (p-1) = (List.range (p+1)).reverse := by
    have step := rows.backward (p-1) (m.atomCount+1) (by omega) (by omega)
    rw [show p-1+1=p by omega] at step
    rw [step,List.range_succ,List.reverse_append]; rfl
  have atZero : visit 0 = some (List.range (p+1)) := by
    have len := congrArg List.length front
    simp only [List.length_cons,List.length_range] at len
    simp [visit,rows.first,front,List.getLast?_range,rows.last,show 0<p by omega,show 2 ≤ (m.walkCumulatedChain (m.atomCount+1) 0 1).length by omega]
  have elsewhere (v : Nat) (pos : 0<v) (bound : v<m.atomCount) : visit v = none := by
    rcases lt_trichotomy v p with less | rfl | more
    · simp [visit,rows.middle v pos less]
    · simp [visit,rows.last,rear,List.getLast?_reverse,List.head?_range]
    · have h := rows.outside v more bound
      unfold visit
      split
      · rename_i next eq
        simp [eq] at h
      · rfl
  obtain ⟨n,hn⟩ : ∃ n, m.atomCount=n+1 := ⟨m.atomCount-1,by omega⟩
  rw [hn,List.range_succ_eq_map,List.filterMap_cons,atZero]
  change _ :: _ = _ :: []
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  simp only [List.mem_map,List.mem_range,forall_exists_index,and_imp]
  rintro _ v hv rfl
  apply elsewhere <;> omega
end AxisRows

open private full_row row incident terminal_row axis_row far_row from TetraStereo.Examples.CumuleneRingRawTrees
open private run r start fork carbonCount carbonSpec edges run_edges carbonBonds bonds hydrogenParents from TetraStereo.Examples.CumuleneRingFamily

private def doubleOnly (e : Nat × ParsedBondKind) : Option Nat :=
  if e.2 = .double then some e.1 else none

private theorem double_row (k v : Nat) :
    (molecule k).doubleBondNeighbors v = ((row k v).filterMap doubleOnly).eraseDups := by
  rw [← full_row,List.filterMap_filterMap]
  unfold RawMolecule.doubleBondNeighbors
  congr 2
  funext b
  by_cases hs : b.source=v <;> by_cases ht : b.target=v <;> by_cases hd : b.kind=.double <;>
    simp [incident,doubleOnly,hs,ht,hd]

/-- The raw molecular graph supplies the entire certificate at every subdivision order. -/
theorem axis_rows (k : Nat) : AxisRows (molecule k) (far k) := by
  constructor
  · simp [far]
  · rw [atom_count]; unfold far; omega
  · rw [double_row,terminal_row]; rfl
  · rw [double_row,far_row]; rfl
  · intro v pos bound
    rw [double_row,axis_row _ _ pos bound]
    simp [doubleOnly,List.eraseDups_cons,show v+1 ≠ v-1 by omega]
  · intro v outside _
    have empty : (molecule k).doubleBondNeighbors v = [] := by
      unfold RawMolecule.doubleBondNeighbors
      conv_rhs => change ([] : List Nat).eraseDups
      congr 1
      apply List.filterMap_eq_nil_iff.mpr
      intro b hb
      have kind := (RawTrees.edge_spec k b hb).2
      by_cases hs : b.source=v <;> by_cases ht : b.target=v <;>
        simp_all [show ¬v≤far k by omega]
    simp [empty]

/-- Every order has one perceived maximal axis, in the orientation used by the switch model. -/
theorem perceived_axis (k : Nat) : (molecule k).extendedDoubleBondChains = [axisVertices k] := by
  simpa [axisVertices,run,far] using (axis_rows k).scan

open private supported chainFor? from TetraStereo.Engine.RingCoreCopies
open private cumulenePlan? CumulenePlan interiorProblem? fixedInterior? permits donorAxisReading?
  from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem carbon_axis (k : Nat) :
    (axisVertices k).all (fun v => (molecule k).atomZAt v == 6) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  have h : v < k+3 := by simpa [axisVertices,run] using hv
  rw [physical_element _ _ (by rw [atom_count]; omega),if_pos (by simp [carbonCount,start,r]; omega)]
  rfl

private theorem strict_guard (k : Nat) : supported (molecule k) false false = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [supported,Bool.and_eq_true,List.all_eq_true] at h
  have inside : fork k < carbonCount k := by simp [fork,carbonCount,start,r]; omega
  have bound : fork k < (molecule k).atoms.length := by change _ < (molecule k).atomCount; rw [atom_count]; unfold fork; omega
  have read : (molecule k).atoms[fork k] = carbonSpec k (fork k) := by
    change ((_ ++ _) : List AtomSpec)[fork k] = _
    rw [List.getElem_append_left (by simpa using inside)]
    simp
  have forkTest := (List.forall_mem_zipIdx'.mp h.2) _ bound
  simp [read,carbonSpec,AtomSpec.aliphatic] at forkTest

private theorem chain_result (k i j : Nat) (c d : Bool) :
    chainFor? (molecule k) i j c d =
      if supported (molecule k) c d && (min i j == 0 && max i j == far k)
      then some (axisVertices k) else none := by
  have axis : axisVertices k = List.range (k+3) := by simp [axisVertices,run]
  have shape : (axisVertices k).head? = some 0 ∧ (axisVertices k).getLast? = some (far k) := by
    simp [axis,List.head?_range,List.getLast?_range,far]
  have distinct : (axisVertices k).Nodup := by rw [axis]; exact List.nodup_range
  have carbon := List.all_eq_true.mp (carbon_axis k)
  by_cases hs : supported (molecule k) c d <;>
    by_cases hp : min i j = 0 <;> by_cases hq : max i j = far k <;>
    simp [chainFor?,hs,perceived_axis,shape.1,shape.2,beq_iff_eq,
      eq_comm (a := (0:Nat)) (b := min i j),eq_comm (a := far k) (b := max i j),hp,hq,distinct]
  unfold guard
  rw [if_pos (by simpa using carbon)]
  rfl

/-- Exact output of the auxiliary axis reader for every pair of proposed terminals. -/
theorem auxiliary_chain (k i j : Nat) :
    RingCoreCopies.auxiliaryChain? (molecule k) i j =
      if min i j = 0 ∧ max i j = far k then some (axisVertices k) else none := by
  simp [RingCoreCopies.auxiliaryChain?,chain_result,RawTrees.auxiliary_supported]

/-- The charged fork rules out the purely constitutional fast path for every query. -/
theorem strict_reading (k i j : Nat) (g : SpatialConfiguration) :
    RingCoreCopies.cumuleneFromRaw? (molecule k) g i j = none := by
  by_cases size : g.positions.length = (molecule k).atomCount <;>
    simp [RingCoreCopies.cumuleneFromRaw?,RingCoreCopies.chain?,RingCoreCopies.chainWith?,chain_result,
      strict_guard,size]

private theorem hydrocarbon (k : Nat) : (molecule k).atoms.all (fun a => a.element == .C || a.element == .H) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  simp [molecule] at ha
  rcases ha with ⟨i,_,rfl⟩ | ⟨_,rfl⟩
  · unfold carbonSpec
    split <;> (try split) <;> rfl
  · rfl

private theorem core_bonds (k : Nat) : (molecule k).bonds.all (fun b => b.kind == .single ||
    RingCoreCopies.joins ((axisVertices k).zip (axisVertices k).tail) b.source b.target) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  by_cases single : b.kind = .single
  · simp [single]
  simp [molecule,carbonBonds,bonds] at hb
  rcases hb with main | others
  · obtain ⟨u,v,he,rfl⟩ := main
    have hit : RingCoreCopies.joins ((axisVertices k).zip (axisVertices k).tail) u v := by
      exact List.any_eq_true.mpr ⟨(u,v),he,by simp⟩
    simp [hit]
  · exfalso
    apply single
    grind

/-- Ordered physical bonds of the axis returned by perception. -/
def axisBonds (k : Nat) := (axisVertices k).zip (axisVertices k).tail

private theorem scaffold_split (k : Nat) :
    axisBonds k = (0,1) :: (interior k ++ [(k+1,k+2)]) := by
  change edges (run 0 (k+3)) = _
  rw [run_edges 0 (k+2),(physical_switches k).1,List.range_succ (n := k+1)]
  simp [List.range_succ_eq_map (n := k),List.map_map,Function.comp_def]

/-- At every order, the public counterfactual reader rejects exactly the malformed
inputs at its admission stage. Valid queries reach the two-terminal donor ranker. -/
theorem public_choice (k i j : Nat) (g : SpatialConfiguration) (s : RingCoreCopies.Edges) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) g i j s =
      if g.positions.length = (molecule k).atomCount ∧
          min i j = 0 ∧ max i j = far k ∧ s.Sublist (interior k)
      then donorAxisReading? (molecule k) g (axisVertices k) (axisBonds k) ((0,1)::s++[(k+1,k+2)])
      else none := by
  let ok := g.positions.length = (molecule k).atomCount ∧ min i j = 0 ∧ max i j = far k
  have plan : cumulenePlan? (molecule k) g i j = if ok then
      some (CumulenePlan.copies (axisBonds k) (donorAxisReading? (molecule k) g (axisVertices k) (axisBonds k)))
      else none := by
    by_cases sz : g.positions.length = (molecule k).atomCount
    · by_cases rest : min i j = 0 ∧ max i j = far k
      · obtain ⟨lo,hi⟩ := rest
        simp [cumulenePlan?,strict_reading,auxiliary_chain,hydrocarbon,sz,lo,hi,ok,axisBonds]
        unfold guard
        rw [if_pos (by simpa using core_bonds k)]
        rfl
      · have fail : ¬ ((i=0 ∨ j=0) ∧ max i j = far k) := by simpa only [Nat.min_eq_zero_iff] using rest
        simp [cumulenePlan?,strict_reading,auxiliary_chain,hydrocarbon,sz,fail,ok]
    · simp [cumulenePlan?,strict_reading,sz,ok]
  by_cases good : ok
  · have ⟨sz,lo,hi⟩ := good
    by_cases sub : s.Sublist (interior k) <;>
      simp [RingAlkeneAuxiliary.cumuleneInteriorChoice?,interiorProblem?,fixedInterior?,plan,good,
        scaffold_split,permits,sub,sz,lo,hi]
  · have fail : ¬ (g.positions.length = (molecule k).atomCount ∧ min i j = 0 ∧
        max i j = far k ∧ s.Sublist (interior k)) := fun ⟨sz,lo,hi,_⟩ => good ⟨sz,lo,hi⟩
    rw [if_neg fail]
    simp [RingAlkeneAuxiliary.cumuleneInteriorChoice?,interiorProblem?,plan,good]

/-- The caller may specify the physical terminals in either order. -/
theorem public_choice_reverse (k i j : Nat) (g : SpatialConfiguration) (s : RingCoreCopies.Edges) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) g i j s =
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) g j i s := by
  rw [public_choice,public_choice,min_comm i j,max_comm i j]

/-- On the generated geometry the only free input at the physical terminals is
an ordered sublist of interior bonds. Both physical terminal bonds count once. -/
theorem molecular_choice (k : Nat) (s : RingCoreCopies.Edges) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      if s.Sublist (interior k) then donorAxisReading? (molecule k) (geometry k (molecule k))
          (axisVertices k) (axisBonds k) ((0,1)::s++[(k+1,k+2)])
      else none := by
  rw [public_choice]
  have size : (geometry k (molecule k)).positions.length = (molecule k).atomCount := by simp [geometry]
  simp [size]

open private planWithCore? donorAxisFromTree? EndPlan.selection from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem terminal_frame (k : Nat) :
    cumulatedChainTerminalFrame? (axisVertices k) = some (0,1,far k,k+1) := by
  have axis : axisVertices k = List.range (k+3) := by simp [axisVertices,run]
  have front : List.range (k+3) = 0 :: 1 :: List.range' 2 (k+1) := by
    rw [List.range_eq_range']; rfl
  have rear : (List.range (k+3)).reverse = far k :: (k+1) :: (List.range (k+1)).reverse := by
    rw [List.range_succ (n := k+2),List.range_succ (n := k+1)]
    simp [far]
  unfold cumulatedChainTerminalFrame?
  rw [axis,rear,front]

/-- Exact remaining calculation on a valid mask. The two raw endpoint rankings feed
the production planar or axial geometry with the physical atom indices. -/
theorem molecular_end_ranks (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s = (do
      let project := RingCoreCopies.project (RingCoreCopies.joins (axisBonds k))
        (RingCoreCopies.joins ((0,1)::s++[(k+1,k+2)]))
      let rank := planWithCore? (molecule k) (fun _ _ _ => some none) project
      let near := EndPlan.selection (← rank 0 1)
      let other := EndPlan.selection (← rank (far k) (k+1))
      RingAlkeneAuxiliary.descriptorOfCumuleneEnds? (fun v => (geometry k (molecule k)).positions[v]?)
        (k % 2 == 1) 0 (far k) near other) := by
  rw [molecular_choice,if_pos valid]
  have parity : ((axisVertices k).length % 2 == 0) = (k % 2 == 1) := by
    simp [axisVertices,run]; omega
  simp [donorAxisReading?,donorAxisFromTree?,terminal_frame,parity]

/-- The standard public descriptor reaches the same reading with all interior copies retained. -/
theorem standard_choice (k : Nat) :
    RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? (molecule k) (geometry k (molecule k)) 0 (far k) =
      donorAxisReading? (molecule k) (geometry k (molecule k)) (axisVertices k) (axisBonds k)
        [(0,1),(k+1,k+2)] := by
  have empty (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
      RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? m g i j =
        RingAlkeneAuxiliary.cumuleneInteriorChoice? m g i j [] := by
    unfold RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? RingAlkeneAuxiliary.cumuleneInteriorChoice?
    cases interiorProblem? m g i j with
    | none => rfl
    | some data => rcases data with ⟨es,read⟩; simp [permits]
  rw [empty,molecular_choice]
  simp

end TetraStereo.Examples.CumuleneRingFamily

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.perceived_axis

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_choice

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.molecular_choice

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.molecular_end_ranks
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.standard_choice
