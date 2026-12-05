import TetraStereo.Engine.RingDonorPropagation
import TetraStereo.Engine.RingRawForkExchange
import Lean.Data.Json

/-! A binary tree of methines with an oxiran-2-yl ligand on every tip.
The two branches on each methine are constitutionally identical. -/
namespace NestedRingDemand
open TetraStereo.OneCenter TetraStereo.Engine
open RingAuxiliaryClosureChoice (Metric)
open RingDonorDepth (Step)
open CertifiedLocalizedCIPInput (descriptorOfPriorityOrderedPoints? descriptorOfOrientedVolume?)

private abbrev Bonds := List (Nat × Nat)

private def limbSize (level : Nat) := 8 * 2^level - 2

private def limb : Nat → Nat → Nat → List Element × Bonds
  | 0,b,parent =>
    ([.C,.O,.C,.H,.H,.H],[(parent,b),(b,b+1),(b+1,b+2),(b+2,b),(b,b+3),(b+2,b+4),(b+2,b+5)])
  | n+1,b,parent =>
    let left := limb n (b+2) b
    let right := limb n (b+2+limbSize n) b
    ([.C,.H] ++ left.1 ++ right.1,[(parent,b),(b,b+1)] ++ left.2 ++ right.2)

/-- Level zero has two oxiranes, level one four, and so forth. -/
def molecule (level : Nat) : RawMolecule :=
  let left := limb level 3 0
  let right := limb level (3+limbSize level) 0
  { atoms := (([.C,.F,.H] : List Element) ++ left.1 ++ right.1).map AtomSpec.aliphatic
    bonds := ([(0,1),(0,2)] ++ left.2 ++ right.2).map fun (a,b) => ⟨a,b,.single⟩ }

private theorem limb_length (level b parent : Nat) :
    (limb level b parent).1.length + 2 = 8 * 2^level := by
  induction level generalizing b parent with
  | zero => rfl
  | succ n ih =>
    simp only [limb,List.length_append,List.length_cons,List.length_nil,pow_succ]
    have left := ih (b+2) b
    have right := ih (b+2+limbSize n) b
    omega

theorem written_size (level : Nat) :
    (molecule level).atomCount + 1 = 8 * 2^(level+1) := by
  simp only [molecule,RawMolecule.atomCount,List.length_map,List.length_append,
    List.length_cons,List.length_nil,pow_succ]
  have left := limb_length level 3 0
  have right := limb_length level (3+limbSize level) 0
  omega

assert_kernel_only written_size

private def chain (level : Nat) : List Step :=
  (List.range level).map fun i => ⟨[],5+2*i⟩

private def curvePoint (t : ℚ) : CartesianPoint3 := ⟨t,t*t/4,t*t*t/64⟩

private def editIndex (tip : Nat) (flip : Bool) (i : Nat) : Nat :=
  if flip && i == tip+1 then tip+3 else if flip && i == tip+3 then tip+1 else i

private def geometry (m : RawMolecule) (tip : Nat) (flip : Bool) : SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i =>
    let j := editIndex tip flip i
    curvePoint ((j : ℚ) - (m.atomCount / 2 : Nat))⟩

set_option maxRecDepth 131072 in
/-- A closed molecular certificate attains the bound already at the first
requested ligand. The numbers count all occurrences in the fixed digraph. -/
theorem two_oxiranes :
    RingDonorDepth.counts? (molecule 0) 0 [] .auxiliary .withheld 3 [] = some (27,12) := by
  decide +kernel

assert_kernel_only two_oxiranes

private def tips : Nat → Nat → Nat → List (Nat × Nat)
  | 0,b,p => [(b,p)]
  | n+1,b,_ => tips n (b+2) b ++ tips n (b+2+limbSize n) b

/-- The addresses certify that every terminal frame is in range and that the
next oxirane starts at least six atoms after the leftmost one. -/
private theorem tip_layout (n b p u q : Nat) (hp : p < b)
    (h : (u,q) ∈ tips n b p) :
    q < u ∧ u+3 < b+limbSize n ∧ (q = p ∨ q % 2 = b % 2) ∧
    (u = b+2*n ∨ b+2*n+6 ≤ u) := by
  have powpos (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)
  have evenSize (k : Nat) : limbSize k % 2 = 0 := by
    have := powpos k
    unfold limbSize
    omega
  have span (k : Nat) : 6 ≤ limbSize k := by
    have := powpos k
    unfold limbSize
    omega
  have succSize (k : Nat) : limbSize (k+1) = 2+2*limbSize k := by
    have := powpos k
    simp only [limbSize,pow_succ]
    omega
  induction n generalizing b p u q with
  | zero =>
    simp [tips] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [limbSize] using hp
  | succ n ih =>
    rw [tips,List.mem_append] at h
    have hs := span n
    have he := evenSize n
    rw [succSize]
    rcases h with hl | hr
    · obtain ⟨hq,hu,hpar,hgap⟩ := ih (b+2) b u q (by omega) hl
      omega
    · obtain ⟨hq,hu,hpar,hgap⟩ := ih (b+2+limbSize n) b u q (by omega) hr
      omega

private def terminalHand (level : Nat) : RS := if level == 0 then .S else .R

/-- For any ordered terminal frame, the scalar triple product factors into
three positive distances from the parent. Exchanging the O and H coordinates
reverses its sign. The common translation can be arbitrary. -/
private theorem terminal_curve (p b : Nat) (hp : p < b) (offset : ℚ) (shallow edited : Bool) :
    let pt := fun (i : Nat) => curvePoint ((i : ℚ)-offset)
    let o := pt (if edited then b+3 else b+1)
    let h := pt (if edited then b+1 else b+3)
    let s : RS := if shallow then .S else .R
    descriptorOfPriorityOrderedPoints?
      (if shallow then [o,pt p,pt (b+2),h] else [o,pt (b+2),pt p,h]) =
      some (if edited then s.swap else s) := by
  have hpb : (p : ℚ) < b := by exact_mod_cast hp
  let magnitude := ((b : ℚ)+1-p)*((b : ℚ)+2-p)*((b : ℚ)+3-p)/128
  have pos : 0 < magnitude := by
    dsimp [magnitude]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
  cases shallow <;> cases edited <;>
    simp only [Bool.false_eq_true, ↓reduceIte, descriptorOfPriorityOrderedPoints?,
      descriptorOfOrientedVolume?, RS.swap]
  case false.false | true.true =>
    rw [show CartesianPoint3.orientedVolume _ _ _ _ = -magnitude by
            dsimp [curvePoint,CartesianPoint3.orientedVolume,magnitude]; push_cast; ring,
          if_pos (neg_neg_of_pos pos)]
  case false.true | true.false =>
    rw [show CartesianPoint3.orientedVolume _ _ _ _ = magnitude by
            dsimp [curvePoint,CartesianPoint3.orientedVolume,magnitude]; push_cast; ring,
          if_neg (not_lt_of_ge pos.le), if_pos pos]

private def terminals (n : Nat) := tips n 3 0 ++ tips n (3+limbSize n) 0

/-- Each binary branch doubles the number of terminal frames. -/
theorem terminal_count (n : Nat) : (terminals n).length = 2^(n+1) := by
  have limbCount (k b p : Nat) : (tips k b p).length = 2^k := by
    induction k generalizing b p with
    | zero => rfl
    | succ k ih => simp [tips,ih,pow_succ,Nat.mul_two]
  simp [terminals,limbCount,pow_succ,Nat.mul_two]

assert_kernel_only terminal_count

private theorem earlier_absent (n b p target : Nat) (hp : p < b) (ht : target < b+2*n) :
    (tips n b p).countP (fun z => z.1 == target) = 0 := by
  apply List.countP_eq_zero.mpr
  intro ⟨u,q⟩ mem
  have gap := (tip_layout n b p u q hp mem).2.2.2
  simpa using (show u ≠ target by omega)

private theorem leftmost_once (n b p : Nat) (hp : p < b) :
    (tips n b p).countP (fun z => z.1 == b+2*n) = 1 := by
  induction n generalizing b p with
  | zero => simp [tips]
  | succ n ih =>
    rw [tips,List.countP_append]
    have size : 0 < limbSize n := by
      have : 0 < 2^n := Nat.pow_pos (by decide)
      unfold limbSize
      omega
    rw [earlier_absent n (b+2+limbSize n) b _ (by omega) (by omega),Nat.add_zero]
    rw [show b+2*(n+1) = (b+2)+2*n by omega]
    exact ih (b+2) b (by omega)

/-- The chosen address occurs exactly once in the generated terminal list. -/
theorem edited_terminal_once (n : Nat) :
    (terminals n).countP (fun z => z.1 == 3+2*n) = 1 := by
  unfold terminals
  rw [List.countP_append,leftmost_once n 3 0 (by decide)]
  have size : 0 < limbSize n := by
    have : 0 < 2^n := Nat.pow_pos (by decide)
    unfold limbSize
    omega
  rw [earlier_absent n (3+limbSize n) 0 _ (by omega) (by omega)]

assert_kernel_only edited_terminal_once

private theorem terminal_layout {n b p : Nat} (mem : (b,p) ∈ terminals n) :
    p < b ∧ b+3 < (molecule n).atomCount ∧ (p = 0 ∨ p % 2 = 1) ∧
      (b = 3+2*n ∨ 3+2*n+6 ≤ b) := by
  have size := written_size n
  rw [pow_succ] at size
  have powpos : 0 < 2^n := Nat.pow_pos (by decide)
  have hs : 6 ≤ limbSize n := by unfold limbSize; omega
  have he : limbSize n % 2 = 0 := by unfold limbSize; omega
  rcases List.mem_append.mp mem with hl | hr
  · have h := tip_layout n 3 0 b p (by decide) hl
    unfold limbSize at *
    omega
  · have h := tip_layout n (3+limbSize n) 0 b p (by omega) hr
    unfold limbSize at *
    omega

private theorem geometry_at (m : RawMolecule) (t : Nat) (f : Bool) (i : Nat) (hi : i < m.atomCount) :
    (geometry m t f).positions[i]? = some (curvePoint ((editIndex t f i : ℚ) - (m.atomCount/2 : Nat))) := by
  simp [geometry,List.getElem?_range hi]

/-- Changing the two entries in the coordinate table preserves every ordered
read whose frame omits them, including reads with missing coordinates. -/
private theorem unchanged_read (m : RawMolecule) (t : Nat) (order : List Nat)
    (ho : t+1 ∉ order) (hh : t+3 ∉ order) :
    LocalizedGenericMarkedRecalculation.readback? (fun i => (geometry m t true).positions[i]?) order =
    LocalizedGenericMarkedRecalculation.readback? (fun i => (geometry m t false).positions[i]?) order := by
  unfold LocalizedGenericMarkedRecalculation.readback?
  congr 1
  apply RingFrameTransport.mapM_congr_mem
  intro i hi
  have a : i ≠ t+1 := fun eq => ho (eq ▸ hi)
  have c : i ≠ t+3 := fun eq => hh (eq ▸ hi)
  by_cases bound : i < m.atomCount
  · rw [geometry_at _ _ _ _ bound,geometry_at _ _ _ _ bound]
    simp [editIndex,a,c]
  · have missing : (List.range m.atomCount)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt bound)
    simp [geometry,missing]

/-- Every ordering of the four carriers of an enclosing site on the selected
branch has identical coordinate readback before and after the terminal edit.
Site zero is the CHF center, and site i+1 is its i-th left-branch methine. -/
private def enclosingCarriers (n : Nat) : Nat → List Nat
  | 0 => [1,2,3,3+limbSize n]
  | i+1 =>
    let b := 3+2*i
    [if i == 0 then 0 else b-2, b+1, b+2, b+2+limbSize (n-(i+1))]

theorem enclosing_frame_readback (n site : Nat) (inPath : site ≤ n) (order : List Nat)
    (members : ∀ i ∈ order, i ∈ enclosingCarriers n site) :
    LocalizedGenericMarkedRecalculation.readback?
      (fun i => (geometry (molecule n) (3+2*n) true).positions[i]?) order =
    LocalizedGenericMarkedRecalculation.readback?
      (fun i => (geometry (molecule n) (3+2*n) false).positions[i]?) order := by
  have evenSize (k : Nat) : limbSize k % 2 = 0 := by
    have : 0 < 2^k := Nat.pow_pos (by decide)
    unfold limbSize
    omega
  apply unchanged_read <;> intro h <;> have hm := members _ h <;>
    cases site with
    | zero =>
      simp [enclosingCarriers] at hm
      have := evenSize n
      omega
    | succ i =>
      simp only [enclosingCarriers,List.mem_cons,List.not_mem_nil,or_false] at hm
      have := evenSize (n-(i+1))
      split at hm <;> omega

assert_kernel_only enclosing_frame_readback

private def tipOrder (level b p : Nat) :=
  if level == 0 then [b+1,p,b+2,b+3] else [b+1,b+2,p,b+3]

/-- On the actual atom-indexed coordinate table, exactly the selected terminal
frame changes hand. This covers both branch layouts at every finite depth. -/
theorem terminal_readback {n b p : Nat} (mem : (b,p) ∈ terminals n) (flip : Bool) :
    LocalizedGenericMarkedRecalculation.readback?
      (fun i => (geometry (molecule n) (3+2*n) flip).positions[i]?) (tipOrder n b p) =
      some (if flip && b == 3+2*n then (terminalHand n).swap else terminalHand n) := by
  obtain ⟨hp,hbound,hpar,hgap⟩ := terminal_layout mem
  let t := 3+2*n
  let edited := flip && b == t
  have parent : editIndex t flip p = p := by
    have a : p ≠ t+1 := by dsimp [t]; omega
    have c : p ≠ t+3 := by dsimp [t]; omega
    simp [editIndex,a,c]
  have middle : editIndex t flip (b+2) = b+2 := by
    have a : b+1 ≠ t := by dsimp [t]; omega
    have c : b ≠ t+1 := by dsimp [t]; omega
    simp [editIndex,a,c]
  have ends : editIndex t flip (b+1) = (if edited then b+3 else b+1) ∧
      editIndex t flip (b+3) = (if edited then b+1 else b+3) := by
    rcases hgap with eq | gap
    · change b = t at eq
      subst b
      cases flip <;> simp [editIndex,edited]
    · have h₀ : b ≠ t := by dsimp [t]; omega
      have h₁ : b ≠ t+2 := by dsimp [t]; omega
      have h₂ : b+2 ≠ t := by dsimp [t]; omega
      simp [editIndex,edited,h₀,h₁,h₂]
  have result := terminal_curve p b hp ((molecule n).atomCount/2 : Nat) (n == 0) edited
  change LocalizedGenericMarkedRecalculation.readback? (fun i => (geometry (molecule n) t flip).positions[i]?)
    (tipOrder n b p) = some (if edited then _ else _)
  cases hn : (n == 0) <;>
    simpa [LocalizedGenericMarkedRecalculation.readback?,tipOrder,hn,List.mapM_cons,
      geometry_at _ _ _ _ (show p < (molecule n).atomCount by omega),
      geometry_at _ _ _ _ (show b+1 < (molecule n).atomCount by omega),
      geometry_at _ _ _ _ (show b+2 < (molecule n).atomCount by omega),
      geometry_at _ _ _ _ hbound,parent,middle,ends.1,ends.2,terminalHand] using result

assert_kernel_only terminal_readback

private def tipHands (level : Nat) (g : SpatialConfiguration) : Option (List (Nat × RS)) := do
  let read := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
  let allTips := terminals level
  allTips.mapM fun (b,p) => do
    let order := tipOrder level b p
    return (b,← read order)

/-- Exact result of the molecular replay's terminal collection, for any depth. -/
theorem tipHands_all_depths (n : Nat) (flip : Bool) :
    tipHands n (geometry (molecule n) (3+2*n) flip) =
      some ((terminals n).map fun z =>
        (z.1, if flip && z.1 == 3+2*n then (terminalHand n).swap else terminalHand n)) := by
  unfold tipHands
  generalize ht : terminals n = xs
  have per : ∀ z ∈ xs, (z.1,z.2) ∈ terminals n := by simp [ht]
  clear ht
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.mapM_cons,List.map_cons]
    obtain ⟨b,p⟩ := z
    rw [terminal_readback (per _ List.mem_cons_self) flip]
    rw [ih (fun a h => per a (List.mem_cons_of_mem _ h))]
    rfl

assert_kernel_only tipHands_all_depths

section Projection
open RingDonorPropagation
open RingAlkeneDonors (Hands)
open LocalizedGenericMarkedRecalculation (Geometry readback?)

private def twinFrame (parentFirst : Bool) (parent hydrogen a b : Nat) (distinct : a ≠ b) : RingDonorPropagation.Frame :=
  let fork : Fork := {
    high := ⟨parent,if parentFirst then 3 else 1,none⟩
    low := ⟨hydrogen,0,none⟩
    left := ⟨a,2,some 0⟩
    right := ⟨b,2,some 1⟩
    singletons := by cases parentFirst <;> dsimp <;> decide
    equalRank := rfl
    apartHigh := by cases parentFirst <;> dsimp <;> decide
    apartLow := by change 2 ≠ 0; decide
    different := distinct }
  ⟨fork,fork.rays,.refl _,rfl,rfl⟩

private theorem size_positive (n : Nat) : 0 < limbSize n := by
  have : 0 < 2^n := Nat.pow_pos (by decide)
  unfold limbSize
  omega

private def forkAt (choice : Nat → Bool) (n b p : Nat) : RingDonorPropagation.Frame :=
  twinFrame (choice b) p (b+1) (b+2) (b+2+limbSize n) (by have := size_positive n; omega)

private def rootFrame (n : Nat) : RingDonorPropagation.Frame :=
  twinFrame true 1 2 3 (3+limbSize n) (by have := size_positive n; omega)

private def limbCore (outer : Nat) (choice : Nat → Bool) : (n b p : Nat) → Binary n
  | 0,b,p => .tip (tipOrder outer b p)
  | n+1,b,p => .fork (forkAt choice n b p)
    (limbCore outer choice n (b+2) b) (limbCore outer choice n (b+2+limbSize n) b)

private def binaryCore (n : Nat) (choice : Nat → Bool) : Binary (n+1) :=
  .fork (rootFrame n) (limbCore n choice n 3 0) (limbCore n choice n (3+limbSize n) 0)

private def physicalRead (n : Nat) (flip : Bool) := readback?
  (fun i => (geometry (molecule n) (3+2*n) flip).positions[i]?)

private theorem uniformLimb {outer n b p} {choice : Nat → Bool} {r h}
    (hands : ∀ z ∈ tips n b p, r (tipOrder outer z.1 z.2) = some h) :
    (limbCore outer choice n b p).Uniform r h := by
  induction n generalizing b p with
  | zero => exact hands (b,p) (by simp [tips])
  | succ n ih =>
    exact ⟨ih (fun z hz => hands z (List.mem_append_left _ hz)),
      ih (fun z hz => hands z (List.mem_append_right _ hz))⟩

private theorem curve_volume (a b c d : ℚ) : CartesianPoint3.orientedVolume
    (curvePoint a) (curvePoint b) (curvePoint c) (curvePoint d) =
    (a-d)*(b-d)*(c-d)*(b-a)*(c-a)*(c-b)/256 := by
  dsimp [curvePoint,CartesianPoint3.orientedVolume]
  ring

private theorem edit_injective (tip : Nat) (flip : Bool) : Function.Injective (editIndex tip flip) := by
  have invol (i : Nat) : editIndex tip flip (editIndex tip flip i) = i := by
    by_cases a : i = tip+1
    · subst i; cases flip <;> simp [editIndex]
    by_cases b : i = tip+3
    · subst i; cases flip <;> simp [editIndex]
    simp [editIndex,a,b]
  exact (show Function.Involutive (editIndex tip flip) from invol).injective

private theorem frame_has_hand (n : Nat) (flip : Bool) (a b c d : Nat)
    (nd : [a,b,c,d].Nodup) (bound : ∀ i ∈ [a,b,c,d], i < (molecule n).atomCount) :
    ∃ h, physicalRead n flip [a,b,c,d] = some h := by
  let t (i : Nat) : ℚ := (editIndex (3+2*n) flip i : ℚ) - ((molecule n).atomCount/2 : Nat)
  have inj : Function.Injective t := by
    intro i j eq
    apply edit_injective (3+2*n) flip
    exact_mod_cast (sub_left_inj.mp eq : (editIndex (3+2*n) flip i : ℚ) = editIndex (3+2*n) flip j)
  have va : (t a-t d)*(t b-t d)*(t c-t d)*(t b-t a)*(t c-t a)*(t c-t b)/256 ≠ 0 := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    simp only [ne_eq,div_eq_zero_iff,mul_eq_zero,sub_eq_zero,inj.eq_iff]
    rcases nd with ⟨⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd,_⟩
    norm_num [had,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  have get (i : Nat) (hi : i ∈ [a,b,c,d]) :
      (geometry (molecule n) (3+2*n) flip).positions[i]? = some (curvePoint (t i)) :=
    geometry_at _ _ _ _ (bound i hi)
  simp [physicalRead,readback?,List.mapM_cons,get a (by simp),get b (by simp),
    get c (by simp),get d (by simp),descriptorOfPriorityOrderedPoints?,curve_volume,descriptorOfOrientedVolume?]
  rcases lt_or_gt_of_ne va with neg | pos
  · simp [neg]
  · simp [not_lt_of_ge pos.le]; linarith

private def Good (read : Hands) (f : RingDonorPropagation.Frame) :=
  ∃ u, read (f.fork.order true) = some u ∧ read (f.fork.order false) = some u.swap

private theorem goodFrame (n : Nat) (parentFirst : Bool) (p h a b : Nat) (ab : a ≠ b)
    (nd : [p,a,b,h].Nodup) (bound : ∀ i ∈ [p,a,b,h], i < (molecule n).atomCount) :
    Good (physicalRead n true) (twinFrame parentFirst p h a b ab) := by
  have sw12 := LocalizedMarkedTerminalGaugeSwap.readback_swap12
    (fun i => (geometry (molecule n) (3+2*n) true).positions[i]?) a b p h
  have sw23 := LocalizedMarkedTerminalGaugeSwap.readback_swap23
    (fun i => (geometry (molecule n) (3+2*n) true).positions[i]?) p a b h
  cases parentFirst
  · change ∃ u, physicalRead n true [a,b,p,h] = some u ∧ physicalRead n true [b,a,p,h] = some u.swap
    have perm : [a,b,p,h].Perm [p,a,b,h] := by grind
    obtain ⟨u,hu⟩ := frame_has_hand n true a b p h (perm.nodup_iff.mpr nd)
      (fun i hi => bound i (perm.mem_iff.mp hi))
    exact ⟨u,hu,sw12.trans (congrArg (Option.map RS.swap) hu)⟩
  · change ∃ u, physicalRead n true [p,a,b,h] = some u ∧ physicalRead n true [p,b,a,h] = some u.swap
    obtain ⟨u,hu⟩ := frame_has_hand n true p a b h nd bound
    exact ⟨u,hu,sw23.trans (congrArg (Option.map RS.swap) hu)⟩

private theorem good_bottom {read : Hands} {f : RingDonorPropagation.Frame} (good : Good read f) (sel : Bool) :
    ∃ u, read (f.fork.order sel) = some u ∧ read (f.fork.order (!sel)) = some u.swap := by
  obtain ⟨u,hu,hv⟩ := good
  cases sel
  · exact ⟨u.swap,hv,by cases u <;> exact hu⟩
  · exact ⟨u,hu,hv⟩

private theorem succ_span (n : Nat) : limbSize (n+1) = 2+2*limbSize n := by
  have : 0 < 2^n := Nat.pow_pos (by decide)
  simp only [limbSize,pow_succ]
  omega

private theorem invertedLimb (outer n b p : Nat) (choice : Nat → Bool) (hp : p < b)
    (endBound : b+limbSize n ≤ (molecule outer).atomCount)
    (first : b+2*n = 3+2*outer)
    (inside : ∀ z ∈ tips n b p, z ∈ terminals outer) :
    (limbCore outer choice n b p).OneInverted (physicalRead outer true) (terminalHand outer) := by
  induction n generalizing b p with
  | zero =>
    have hit := terminal_readback (inside (b,p) (by simp [tips])) true
    change b+2*0 = 3+2*outer at first
    simpa [physicalRead,show b = 3+2*outer by omega] using hit
  | succ n ih =>
    rw [succ_span] at endBound
    have span := size_positive n
    have l := ih (b+2) b (by omega) (by omega) (by omega)
      (fun z hz => inside z (List.mem_append_left _ hz))
    have right : (limbCore outer choice n (b+2+limbSize n) b).Uniform
        (physicalRead outer true) (terminalHand outer) := by
      apply uniformLimb
      intro ⟨u,q⟩ mem
      have gap := (tip_layout n (b+2+limbSize n) b u q (by omega) mem).2.2.2
      have diff : u ≠ 3+2*outer := by omega
      simpa [physicalRead,diff] using terminal_readback (inside _ (List.mem_append_right _ mem)) true
    have good : Good (physicalRead outer true) (forkAt choice n b p) := by
      apply goodFrame
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true]
        omega
      · intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        omega
    refine ⟨l,right,?_⟩
    split
    · exact good_bottom good _
    · obtain ⟨u,hu,_⟩ := good; exact ⟨u,hu⟩

private theorem core_inputs (n : Nat) (choice : Nat → Bool) :
    (binaryCore n choice).Uniform (physicalRead n false) (terminalHand n) ∧
    (binaryCore n choice).OneInverted (physicalRead n true) (terminalHand n) := by
  have size := written_size n
  rw [pow_succ] at size
  have span := size_positive n
  have total : 3+2*limbSize n = (molecule n).atomCount := by
    have : 0 < 2^n := Nat.pow_pos (by decide)
    unfold limbSize
    omega
  have plain {b p : Nat} (inside : ∀ z ∈ tips n b p, z ∈ terminals n) :
      (limbCore n choice n b p).Uniform (physicalRead n false) (terminalHand n) := by
    apply uniformLimb
    intro ⟨u,q⟩ mem
    simpa [physicalRead] using terminal_readback (inside _ mem) false
  have left := invertedLimb n n 3 0 choice (by decide) (by omega) rfl
    (fun z hz => List.mem_append_left _ hz)
  have right : (limbCore n choice n (3+limbSize n) 0).Uniform (physicalRead n true) (terminalHand n) := by
    apply uniformLimb
    intro ⟨u,q⟩ mem
    have gap := (tip_layout n (3+limbSize n) 0 u q (by omega) mem).2.2.2
    have diff : u ≠ 3+2*n := by omega
    simpa [physicalRead,diff] using terminal_readback
      (show (u,q) ∈ terminals n from List.mem_append_right _ mem) true
  have good : Good (physicalRead n true) (rootFrame n) := by
    apply goodFrame
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true]
      omega
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
  refine ⟨⟨plain (fun _ hz => List.mem_append_left _ hz),plain (fun _ hz => List.mem_append_right _ hz)⟩,
    left,right,?_⟩
  split
  · exact good_bottom good _
  · obtain ⟨u,hu,_⟩ := good; exact ⟨u,hu⟩

open private RingAlkeneDonors.profile? from TetraStereo.Engine.RingAlkeneDonors

/-- On the actual coordinate table of every generated molecule, its binary
donor-core projection changes from unassigned to lowercase at depth one and
uppercase above it. Each individual methine may independently put its parent
above or below its twins. Extraction of this projection from the complete
raw occurrence digraph is a separate chemical obligation. -/
theorem molecular_core_inversion (n : Nat) (choice : Nat → Bool) (ranks : EdgeRanks) :
    let core := (binaryCore n choice).tree ranks
    ∃ x y, RingAlkeneDonors.profile? (physicalRead n false) (n+2) 0 0 core = some x ∧
      RingAlkeneDonors.profile? (physicalRead n true) (n+2) 0 0 core = some y ∧
      x.unit.value = 0 ∧ y.unit.value = (if n = 0 then 1 else 2) := by
  obtain ⟨plain,edit⟩ := core_inputs n choice
  have hx := uniform_profile ranks _ plain 0 0
  obtain ⟨y,hy,cls⟩ := binary_inversion ranks _ edit 0 0
  exact ⟨_,y,hx,hy,rfl,by simpa using cls⟩

assert_kernel_only molecular_core_inversion

/-- Moving a singleton across both members of the pair is an even
permutation, whichever twin wins. This holds also for a degenerate frame. -/
theorem parent_placement_invariant (g : Geometry) (p h a b : Nat) (ab : a ≠ b) (sel : Bool) :
    readback? g ((twinFrame true p h a b ab).fork.order sel) =
    readback? g ((twinFrame false p h a b ab).fork.order sel) := by
  have cycle (x y : Nat) : readback? g [x,y,p,h] = readback? g [p,x,y,h] := by
    rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23 g x p y h,
      LocalizedMarkedTerminalGaugeSwap.readback_swap12 g p x y h]
    cases readback? g [p,x,y,h] with
    | none => rfl
    | some k => cases k <;> rfl
  cases sel <;> exact (cycle _ _).symm

private theorem root_hand (n : Nat) :
    physicalRead n true ((rootFrame n).fork.order true) = some .R := by
  let b := 3+limbSize n
  have span := size_positive n
  have cnt := written_size n
  rw [pow_succ] at cnt
  have bound : b < (molecule n).atomCount := by dsimp [b,limbSize]; omega
  have three : 3 < b := by dsimp [b]; omega
  change physicalRead n true [1,3,b,2] = some .R
  change readback? (fun i => (geometry (molecule n) (3+2*n) true).positions[i]?) [1,3,b,2] = _
  rw [enclosing_frame_readback n 0 (by omega) [1,3,b,2] (by
    intro i hi; simpa [enclosingCarriers,b,or_left_comm,or_comm,or_assoc] using hi)]
  let t (i : Nat) : ℚ := (i : ℚ)-((molecule n).atomCount / 2 : Nat)
  have get (i : Nat) (hi : i < (molecule n).atomCount) :
      (geometry (molecule n) (3+2*n) false).positions[i]? = some (curvePoint (t i)) := by
    rw [geometry_at _ _ _ _ hi]; rfl
  have hb : (3:ℚ) < b := by exact_mod_cast three
  have vol : CartesianPoint3.orientedVolume (curvePoint (t 1)) (curvePoint (t 3))
      (curvePoint (t b)) (curvePoint (t 2)) = -(((b:ℚ)-1)*(b-2)*(b-3)/128) := by
    rw [curve_volume]; dsimp [t]; ring
  have positive : 0 < ((b:ℚ)-1)*(b-2)*(b-3)/128 := by
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
  simp [readback?,List.mapM_cons,get 1 (by omega),get 2 (by omega),
    get 3 (by omega),get b bound,descriptorOfPriorityOrderedPoints?,vol,descriptorOfOrientedVolume?,
    neg_neg_of_pos positive]

/-- Exact labels at the CHF root on the edited coordinates and on reflection.
This compares the compiled child profiles in the order selected by the engine. -/
theorem molecular_core_labels (n : Nat) (choice : Nat → Bool) (ranks : EdgeRanks) :
    forkLabels? (rootFrame n) (limbCore n choice n 3 0) (limbCore n choice n (3+limbSize n) 0)
      ranks (physicalRead n true) = some (some (if n = 0 then
        (.pseudoasymmetric .r,.pseudoasymmetric .r) else (.chiral .R,.chiral .S))) := by
  obtain ⟨_,edit⟩ := core_inputs n choice
  obtain ⟨left,right,geom⟩ := edit
  apply fork_labels_exact _ _ _ _ _ (terminalHand n) left right .R
  · cases n with
    | zero => exact root_hand 0
    | succ n => exact root_hand (n+1)
  · rintro rfl
    obtain ⟨u,hu,hv⟩ := geom
    change physicalRead 0 true ((rootFrame 0).fork.order true) = some u at hu
    rw [root_hand] at hu
    cases hu
    exact hv

assert_kernel_only molecular_core_labels
assert_kernel_only parent_placement_invariant

end Projection

section RawSymmetry
open TetraStereo.UniversalProof.NativePhysicalChildTransport
open RawMolecule

/-- Exchange two consecutive equal-size blocks of physical atom identifiers. -/
private def swapBlocks (s w i : Nat) :=
  if i < s then i else if i < s+w then i+w else if i < s+2*w then i-w else i

private theorem swap_invol (s w : Nat) : Function.Involutive (swapBlocks s w) := by
  intro i
  unfold swapBlocks
  split_ifs <;> omega

private def exchange (s w : Nat) : Nat ≃ Nat :=
  ⟨swapBlocks s w,swapBlocks s w,swap_invol s w,swap_invol s w⟩

private theorem outside {s w i} (h : i < s ∨ s+2*w ≤ i) : exchange s w i = i := by
  change swapBlocks s w i = _
  unfold swapBlocks
  split_ifs <;> omega

private structure Part where
  vertices : List (Element × Nat)
  edges : Bonds

private def join (a b : Part) : Part := ⟨a.vertices ++ b.vertices,a.edges ++ b.edges⟩

private def limbPart (n b p : Nat) : Part :=
  ⟨(limb n b p).1.zipIdx b,(limb n b p).2⟩

private def forkHead (b p : Nat) : Part := ⟨[(.C,b),(.H,b+1)],[(p,b),(b,b+1)]⟩
private def rootHead : Part := ⟨[(.C,0),(.F,1),(.H,2)],[(0,1),(0,2)]⟩

private theorem exactSize (n b p : Nat) : (limb n b p).1.length = limbSize n := by
  have := limb_length n b p
  unfold limbSize
  omega

private theorem limbPart_succ (n b p : Nat) : limbPart (n+1) b p =
    join (forkHead b p) (join (limbPart n (b+2) b) (limbPart n (b+2+limbSize n) b)) := by
  simp [limbPart,limb,join,forkHead,List.zipIdx_append,exactSize,List.zipIdx_cons,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private def mappedAtom (σ : Nat ≃ Nat) (a : Element × Nat) := (a.1,σ a.2)
private def mappedEdge (σ : Nat ≃ Nat) (e : Nat × Nat) := (σ e.1,σ e.2)

private structure Sends (σ : Nat ≃ Nat) (a b : Part) : Prop where
  atoms : (a.vertices.map (mappedAtom σ)).Perm b.vertices
  bonds : (a.edges.map (mappedEdge σ)).Perm b.edges

private theorem Sends.combine {σ a b c d} (left : Sends σ a b) (right : Sends σ c d) :
    Sends σ (join a c) (join b d) := by
  exact ⟨by simpa [join,List.map_append] using left.atoms.append right.atoms,
    by simpa [join,List.map_append] using left.bonds.append right.bonds⟩

private theorem Sends.exchange {σ a b} (left : Sends σ a b) (right : Sends σ b a) :
    Sends σ (join a b) (join a b) := by
  have swapped := left.combine right
  exact ⟨swapped.atoms.trans List.perm_append_comm,swapped.bonds.trans List.perm_append_comm⟩

private theorem headMoves {σ b p c q} (hp : σ p = q) (h₀ : σ b = c) (h₁ : σ (b+1) = c+1) :
    Sends σ (forkHead b p) (forkHead c q) := by
  constructor <;> simp [forkHead,mappedAtom,mappedEdge,hp,h₀,h₁]

/-- An entire oxirane-ended limb translates atom for atom, including the
closing edge and the bond back to its physical parent. -/
private theorem moves_limb (σ : Nat ≃ Nat) (n b p c q : Nat) (hp : σ p = q)
    (block : ∀ i < limbSize n, σ (b+i) = c+i) :
    Sends σ (limbPart n b p) (limbPart n c q) := by
  induction n generalizing b p c q with
  | zero =>
    have move (i : Nat) (hi : i < 6) := block i (show i < limbSize 0 from hi)
    have base : σ b = c := by simpa using move 0 (by decide)
    constructor <;> simp [limbPart,limb,mappedAtom,mappedEdge,List.zipIdx_cons,base,hp,
      move 1 (by decide),move 2 (by decide),move 3 (by decide),move 4 (by decide),move 5 (by decide)]
  | succ n ih =>
    rw [limbPart_succ,limbPart_succ]
    rw [succ_span] at block
    have w := size_positive n
    have base : σ b = c := by simpa using block 0 (by omega)
    apply (headMoves hp base (block 1 (by omega))).combine
    apply Sends.combine
    · apply ih _ _ _ _ base
      intro i hi
      simpa only [Nat.add_assoc] using block (2+i) (by omega)
    · apply ih _ _ _ _ base
      intro i hi
      simpa only [Nat.add_assoc] using block (2+limbSize n+i) (by omega)

private theorem fixed_limb (s w n b p : Nat) (parent : exchange s w p = p)
    (disjoint : b+limbSize n ≤ s ∨ s+2*w ≤ b) :
    Sends (exchange s w) (limbPart n b p) (limbPart n b p) :=
  moves_limb _ _ _ _ _ _ parent (fun i hi => outside (by omega))

private theorem twin_blocks (n s p : Nat) (hp : p < s) :
    let w := limbSize n
    Sends (exchange s w) (join (limbPart n s p) (limbPart n (s+w) p))
      (join (limbPart n s p) (limbPart n (s+w) p)) := by
  dsimp only
  apply Sends.exchange
  · apply moves_limb _ _ _ _ _ _ (outside (Or.inl hp))
    intro i hi
    change swapBlocks _ _ _ = _
    unfold swapBlocks
    split_ifs <;> omega
  · apply moves_limb _ _ _ _ _ _ (outside (Or.inl hp))
    intro i hi
    change swapBlocks _ _ _ = _
    unfold swapBlocks
    split_ifs <;> omega

/-- Position and width of any child-pair within a nonterminal limb. -/
inductive LimbFork : Nat → Nat → Nat → Nat → Prop where
  | here (n b : Nat) : LimbFork (n+1) b (b+2) (limbSize n)
  | left {n b s w} : LimbFork n (b+2) s w → LimbFork (n+1) b s w
  | right {n b s w} : LimbFork n (b+2+limbSize n) s w → LimbFork (n+1) b s w

private theorem LimbFork.bounds {n b s w} (f : LimbFork n b s w) :
    b+2 ≤ s ∧ 0 < w ∧ s+2*w ≤ b+limbSize n := by
  induction f with
  | here n b => rw [succ_span]; have := size_positive n; omega
  | left _ ih => rw [succ_span]; omega
  | right _ ih => rw [succ_span]; omega

private theorem LimbFork.preserves {n b s w} (f : LimbFork n b s w) (p : Nat) (hp : p < b) :
    Sends (exchange s w) (limbPart n b p) (limbPart n b p) := by
  have bounds := f.bounds
  induction f generalizing p with
  | here n b =>
    rw [limbPart_succ]
    exact (headMoves (outside (by omega)) (outside (by omega)) (outside (by omega))).combine
      (twin_blocks n (b+2) b (by omega))
  | @left n b s w f ih =>
    rw [limbPart_succ]
    have sub := f.bounds
    exact (headMoves (outside (by omega)) (outside (by omega)) (outside (by omega))).combine
      ((ih b (by omega) sub).combine (fixed_limb _ _ _ _ _ (outside (by omega)) (by omega)))
  | @right n b s w f ih =>
    rw [limbPart_succ]
    have sub := f.bounds
    exact (headMoves (outside (by omega)) (outside (by omega)) (outside (by omega))).combine
      ((fixed_limb _ _ _ _ _ (outside (by omega)) (by omega)).combine (ih b (by omega) sub))

/-- Every binary fork in the written molecule, including the central CHF. -/
inductive MolecularFork (n : Nat) : Nat → Nat → Prop where
  | root : MolecularFork n 3 (limbSize n)
  | left {s w} : LimbFork n 3 s w → MolecularFork n s w
  | right {s w} : LimbFork n (3+limbSize n) s w → MolecularFork n s w

private def whole (n : Nat) := join rootHead (join (limbPart n 3 0) (limbPart n (3+limbSize n) 0))

private theorem whole_moves {n s w} (f : MolecularFork n s w) : Sends (exchange s w) (whole n) (whole n) := by
  have three : 3 ≤ s := by
    cases f with
    | root => omega
    | left sub => have := sub.bounds; omega
    | right sub => have := sub.bounds; omega
  have fixed (i : Nat) (h : i < 3) : exchange s w i = i := outside (by omega)
  have first : Sends (exchange s w) rootHead rootHead := by
    constructor <;> simp [rootHead,mappedAtom,mappedEdge,fixed 0 (by decide),fixed 1 (by decide),fixed 2 (by decide)]
  apply first.combine
  cases f with
  | root => exact twin_blocks n 3 0 (by decide)
  | left sub =>
    have bounds := sub.bounds
    exact (sub.preserves 0 (by omega)).combine (fixed_limb _ _ _ _ _ (outside (by omega)) (by omega))
  | right sub =>
    have bounds := sub.bounds
    exact (fixed_limb _ _ _ _ _ (outside (by omega)) (by omega)).combine (sub.preserves 0 (by omega))

private def elements (n : Nat) := [.C,.F,.H] ++ (limb n 3 0).1 ++ (limb n (3+limbSize n) 0).1

private theorem whole_atoms (n : Nat) : (whole n).vertices = (elements n).zipIdx := by
  simp [whole,join,rootHead,limbPart,elements,List.zipIdx_append,List.zipIdx_cons,exactSize]

private theorem get_stable {σ : Nat ≃ Nat} {xs : List Element}
    (perm : (xs.zipIdx.map (mappedAtom σ)).Perm xs.zipIdx) (i : Nat) :
    xs[σ i]? = xs[i]? := by
  have forward (j : Nat) (e : Element) (h : xs[j]? = some e) : xs[σ j]? = some e := by
    apply List.mk_mem_zipIdx_iff_getElem?.mp
    apply perm.mem_iff.mp
    exact List.mem_map.mpr ⟨(e,j),List.mk_mem_zipIdx_iff_getElem?.mpr h,rfl⟩
  cases h : xs[i]? with
  | some e => exact forward i e h
  | none =>
    cases h' : xs[σ i]? with
    | none => rfl
    | some e =>
      have mem := perm.mem_iff.mpr (List.mk_mem_zipIdx_iff_getElem?.mpr h')
      obtain ⟨⟨z,j⟩,hj,eq⟩ := List.mem_map.mp mem
      change (z,σ j) = (e,σ i) at eq
      have eqj := σ.injective (congrArg Prod.snd eq)
      subst j
      have bad := List.mk_mem_zipIdx_iff_getElem?.mp hj
      simp [h] at bad

/-- An inhabited automorphism of the actual atom and bond records, for every
fork of every member of the written molecular family. -/
theorem molecular_exchange {n s w} (f : MolecularFork n s w) : RawAutomorphism (molecule n) (exchange s w) := by
  have data := whole_moves f
  have atoms := data.atoms
  rw [whole_atoms] at atoms
  constructor
  · intro i
    change listGet? ((elements n).map AtomSpec.aliphatic) _ = listGet? ((elements n).map AtomSpec.aliphatic) _
    simp only [RingHydrogenCompletion.listGet?_eq_getElem?,List.getElem?_map,get_stable atoms]
  · let bond := fun (e : Nat × Nat) => (⟨e.1,e.2,.single⟩ : RawBond)
    have same : (molecule n).bonds = (whole n).edges.map bond := by
      simp [whole,rootHead,join,limbPart,molecule,bond]
    rw [same,List.map_map]
    simpa only [List.map_map,Function.comp_def,mapBond,mappedEdge,bond] using data.bonds.map bond

/-- Includes both real children and closure duplicates, with their actual
histories and duplicate provenance, at every possible parent node. -/
theorem exchange_children {n s w} (f : MolecularFork n s w) (p : CanonicalBranchNode) :
    (((molecule n).canonicalChildren p).map (mapNode (exchange s w))).Perm
      ((molecule n).canonicalChildren (mapNode (exchange s w) p)) :=
  canonicalChildren_perm (molecular_exchange f) p

assert_kernel_only molecular_exchange
assert_kernel_only exchange_children

private theorem no_mancude (n : Nat) : (molecule n).localizedMancudeEdges = [] := by
  have single {b : RawBond} (h : b ∈ (molecule n).bonds) : b.kind = .single := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  have doubles (a : Nat) : (molecule n).incidentDoubleBondCount a = 0 := by
    unfold incidentDoubleBondCount
    rw [List.filter_eq_nil_iff.mpr (fun b hb => by simp [single hb,ParsedBondKind.order])]
    rfl
  have inert (a : Nat) : (molecule n).localizedMancudeVertex a = false := by
    have atom : (molecule n).atomAt? a = ((elements n)[a]?).map AtomSpec.aliphatic := by
      change listGet? ((elements n).map AtomSpec.aliphatic) _ = _
      simp [RingHydrogenCompletion.listGet?_eq_getElem?]
    cases h : (elements n)[a]? <;> simp [localizedMancudeVertex,doubles,atom,h,AtomSpec.aliphatic]
  have empty : (molecule n).localizedMancudeCandidateEdges = [] := by
    simp [localizedMancudeCandidateEdges,inert]
  simp [localizedMancudeEdges,empty]

private theorem limb_bounded (n b p : Nat) (hp : p < b) {u v} (edge : (u,v) ∈ (limbPart n b p).edges) :
    u < b+limbSize n ∧ v < b+limbSize n := by
  induction n generalizing b p u v with
  | zero =>
    simp [limbPart,limb] at edge
    change u < b+6 ∧ v < b+6
    omega
  | succ n ih =>
    rw [limbPart_succ] at edge
    rw [succ_span]
    have := size_positive n
    rcases List.mem_append.mp edge with h | h
    · simp [forkHead] at h
      omega
    · rcases List.mem_append.mp h with l | r
      · have := ih (b+2) b (by omega) l; omega
      · have := ih (b+2+limbSize n) b (by omega) r; omega

private theorem molecule_well (n : Nat) : LocalizedGenericMarkedRecalculation.WellFormedBonds (molecule n) := by
  have total := written_size n
  rw [pow_succ] at total
  have : 0 < 2^n := Nat.pow_pos (by decide)
  have bound : 3+2*limbSize n = (molecule n).atomCount := by unfold limbSize; omega
  intro bond mem
  obtain ⟨⟨u,v⟩,edge,rfl⟩ := List.mem_map.mp mem
  change u < (molecule n).atomCount ∧ v < (molecule n).atomCount
  have e : (u,v) ∈ (whole n).edges := by simpa [molecule,whole,join,limbPart,rootHead] using edge
  rcases List.mem_append.mp e with root | subs
  · simp [rootHead] at root
    omega
  · rcases List.mem_append.mp subs with l | r
    · have := limb_bounded n 3 0 (by decide) l; omega
    · have := limb_bounded n (3+limbSize n) 0 (by omega) r; omega

theorem molecular_occurrence_tree (n : Nat) :
    ∃ view, RingCoreCopies.occurrenceTree? (molecule n) ((molecule n).atomCount+2)
      (canonicalCenterRoot 0) = some view := by
  apply RingRawForkExchange.root_tree_total (molecule_well n)
  have := written_size n
  have : 0 < 2^(n+1) := Nat.pow_pos (by decide)
  omega

assert_kernel_only molecular_occurrence_tree

open RingRawForkExchange (rawRanks? walk)
open private child_seed expand RingEndocyclicCoreCut.child from TetraStereo.Engine.RingEndocyclicCoreCut

private theorem entry_bond (n b p : Nat) : (p,b) ∈ (limbPart n b p).edges := by
  cases n <;> simp [limbPart,limb]

private theorem LimbFork.bond {n b s w} (f : LimbFork n b s w) (p : Nat) : (s-2,s) ∈ (limbPart n b p).edges := by
  induction f generalizing p with
  | here n b =>
    rw [limbPart_succ]
    exact List.mem_append_right _ (List.mem_append_left _ (by simpa using entry_bond n (b+2) b))
  | left _ ih => rw [limbPart_succ]; exact List.mem_append_right _ (List.mem_append_left _ (ih _))
  | right _ ih => rw [limbPart_succ]; exact List.mem_append_right _ (List.mem_append_right _ (ih _))

private def hub (s : Nat) := if s = 3 then 0 else s-2

private theorem MolecularFork.bond {n s w} (f : MolecularFork n s w) :
    0 < (molecule n).bondOrder (hub s) s := by
  have data : (hub s,s) ∈ (whole n).edges ∧ hub s < s := by
    cases f with
    | root => exact ⟨List.mem_append_right _ (List.mem_append_left _ (entry_bond _ _ _)),by decide⟩
    | left f =>
      have := f.bounds
      rw [hub,if_neg (by omega)]
      exact ⟨List.mem_append_right _ (List.mem_append_left _ (f.bond _)),by omega⟩
    | right f =>
      have := f.bounds
      rw [hub,if_neg (by omega)]
      exact ⟨List.mem_append_right _ (List.mem_append_right _ (f.bond _)),by omega⟩
  let bond : RawBond := ⟨hub s,s,.single⟩
  have mem : bond ∈ (molecule n).bonds := by
    apply List.mem_map.mpr
    exact ⟨(hub s,s),by simpa [whole,join,rootHead,limbPart] using data.1,rfl⟩
  exact (RawMolecule.bondOrder_pos_iff_exists_bond _ data.2.ne).mpr ⟨bond,mem,by simp [bond,RawBond.connects]⟩

private theorem walk_below (s : Nat) (path : List Nat) (p : CanonicalBranchNode)
    (atom : p.atom < s) (parent : p.parent < s) (hist : ∀ i ∈ p.history, i < s)
    (real : p.provenance = .realAtom) (small : ∀ i ∈ path, i < s) :
    (walk p path).atom = path.getLast?.getD p.atom ∧ (walk p path).parent < s ∧
    (∀ i ∈ (walk p path).history, i < s) ∧ (walk p path).provenance = .realAtom := by
  induction path generalizing p with
  | nil => exact ⟨rfl,parent,hist,real⟩
  | cons a xs ih =>
    have ha := small a List.mem_cons_self
    have sub := ih (⟨a,p.atom,a::p.history,.realAtom⟩ : CanonicalBranchNode) ha atom
      (by simpa using And.intro ha hist) rfl (fun i h => small i (List.mem_cons_of_mem _ h))
    refine ⟨sub.1.trans ?_,sub.2⟩
    cases xs <;> rfl

/-- At the CHF root or any interior fork reached before entering its twin
blocks, the earlier-rule tie follows from the actual generated bonds and the
successful production traversal. The path records physical atoms after root 0. -/
theorem molecular_fork_ranks {n s w} (f : MolecularFork n s w) (path : List Nat) (metric : Metric)
    (atHub : path.getLast?.getD 0 = hub s) (before : ∀ i ∈ path, i < s)
    (enough : path.length < (molecule n).atomCount+2) {rs}
    (ranked : rawRanks? (molecule n) 0 path metric = some rs) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.atom = s ∧ b.atom = s+w ∧ a.priority = b.priority := by
  have bounds : 0 < s ∧ 0 < w ∧ hub s < s := by
    cases f with
    | root => exact ⟨by decide,size_positive _,by decide⟩
    | left f => have := f.bounds; unfold hub; split <;> omega
    | right f => have := f.bounds; unfold hub; split <;> omega
  let p := walk (canonicalCenterRoot 0) path
  obtain ⟨here,prev,history,real⟩ := walk_below s path (canonicalCenterRoot 0) bounds.1 bounds.1
    (by simpa [canonicalCenterRoot] using bounds.1) rfl before
  change p.atom = path.getLast?.getD 0 at here
  change p.provenance = .realAtom at real
  rw [atHub] at here
  have fixed : mapNode (exchange s w) p = p := by
    have hm : p.history.map (exchange s w) = p.history := by
      apply (List.map_congr_left (fun i hi => outside (Or.inl (history i hi)))).trans (List.map_id _)
    change p.parent < s at prev
    simp [mapNode,hm,outside (Or.inl (show p.atom < s by omega)),outside (Or.inl prev)]
  have edge : 0 < (molecule n).bondOrder p.atom s := here ▸ f.bond
  have actual : 0 < (molecule n).canonicalBondOrder p s := by
    unfold canonicalBondOrder
    split <;> first | exact edge | split <;> first | decide | exact edge
  have notAtom : s ≠ p.atom := by omega
  have seed := child_seed (molecule n) p s 0 notAtom (show s ≠ p.parent by change p.parent < s at prev; omega) edge actual
  let q : CanonicalBranchNode := ⟨s,p.atom,s::p.history,.realAtom⟩
  have child : q ∈ (molecule n).canonicalChildren p := by
    rw [expand _ _ (by simp [CanonicalBranchNode.forcedLeaf,real])]
    apply List.mem_map.mpr
    have fresh : s ∉ p.history := fun h => (Nat.lt_irrefl s) (history s h)
    exact ⟨(s,0),seed,by simp [q,RingEndocyclicCoreCut.child,fresh]⟩
  have eq : exchange s w s = s+w := by change swapBlocks s w s = _; simp [swapBlocks,show s < s+w by omega]
  simpa only [q,eq] using RingRawForkExchange.path_ranks (molecular_exchange f) (no_mancude n) enough fixed child ranked

/-- At the central CHF, successful production of the rank table is the only
premise. Its two complete molecular arms have equal constitutional rank. -/
theorem molecular_root_ranks (n : Nat) (metric : Metric) {rs}
    (table : rawRanks? (molecule n) 0 [] metric = some rs) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.atom = 3 ∧ b.atom = 3+limbSize n ∧ a.priority = b.priority :=
  molecular_fork_ranks (.root : MolecularFork n 3 (limbSize n)) [] metric rfl (by simp)
    (by simp) table

set_option maxRecDepth 131072 in
/-- A closed kernel witness that both raw rank-table premises are inhabited
on the two-oxirane molecule. -/
theorem two_oxirane_rank_tables :
    (rawRanks? (molecule 0) 0 [] .construction).isSome = true ∧
    (rawRanks? (molecule 0) 0 [] .auxiliary).isSome = true := by
  decide +kernel

assert_kernel_only two_oxirane_rank_tables
assert_kernel_only molecular_root_ranks
assert_kernel_only molecular_fork_ranks

end RawSymmetry

private structure RankSite where
  path : List Nat
  parent : Nat
  hydrogen : Nat
  left : Nat
  right : Nat
  terminal : Bool

private def limbSites : (n b p : Nat) → List Nat → List RankSite
  | 0,b,p,path => [⟨path++[b],p,b+3,b+1,b+2,true⟩]
  | n+1,b,p,path =>
    let route := path++[b]
    let l := b+2
    let r := l+limbSize n
    ⟨route,p,b+1,l,r,false⟩ :: (limbSites n l b route ++ limbSites n r b route)

private def rankReplay (level : Nat) : IO Unit := do
  let m := molecule level
  let left := 3
  let right := 3+limbSize level
  let sites := ⟨[],1,2,left,right,false⟩ :: (limbSites level left 0 [] ++ limbSites level right 0 [])
  for metric in [Metric.construction,.auxiliary] do
    let mut upper := 0
    let mut lower := 0
    let mut tipsChecked := 0
    for site in sites do
      let some rays := RingRawForkExchange.rawRanks? m 0 site.path metric
        | throw (IO.userError s!"raw rank table unavailable at {site.path} under {repr metric}")
      let rank := fun a => (rays.find? fun x => x.atom == a).map RingAlkeneDonors.Ray.priority
      let some p := rank site.parent | throw (IO.userError "missing incoming carrier")
      let some h := rank site.hydrogen | throw (IO.userError "missing hydrogen")
      let some a := rank site.left | throw (IO.userError "missing first arm")
      let some b := rank site.right | throw (IO.userError "missing second arm")
      unless rays.length == 4 do throw (IO.userError s!"wrong arity at {site.path}")
      if site.terminal then
        unless (if level == 0 then [a,p,b,h] else [a,b,p,h]) == [3,2,1,0] do
          throw (IO.userError s!"terminal carrier order failed at {site.path}: {a},{p},{b},{h}")
        tipsChecked := tipsChecked+1
      else
        unless a == b && h < min p a && p != a && (!site.path.isEmpty || p > a) do
          throw (IO.userError s!"fork carrier classes failed at {site.path}: {p},{h},{a},{b}")
        if p > a then upper := upper+1 else lower := lower+1
    unless tipsChecked == 2^(level+1) && upper+lower+1 == tipsChecked do
      throw (IO.userError "rank replay did not span the complete tree")
    IO.println s!"depth {level+1}, {repr metric}: {tipsChecked} strict terminal orders, {upper+lower} fork ties, parent above {upper}, below {lower}"

private def letter : Option CertifiedLocalizedCIPInput.LocalizedAuxiliaryLabel → String
  | none => ""
  | some (.chiral .R) => "R"
  | some (.chiral .S) => "S"
  | some (.pseudoasymmetric .r) => "r"
  | some (.pseudoasymmetric .s) => "s"

private def exportModel (d : Nat) (flip mirror : Bool) (m : RawMolecule) (g : SpatialConfiguration)
    (sites : List Nat) (labels : List String) : IO Unit := do
  let xyz := g.positions.map fun p => [(64*p.x).num,(64*p.y).num,(64*(if mirror then -p.z else p.z)).num]
  let atoms := m.atoms.map fun x => match x.element with
    | .C => "C" | .H => "H" | .F => "F" | .O => "O" | _ => "?"
  IO.println (Lean.Json.mkObj [("key",Lean.toJson s!"{d}-{flip.toNat}{mirror.toNat}"),
    ("atoms",Lean.toJson atoms),("bonds",Lean.toJson (m.bonds.map fun e => [e.source,e.target])),
    ("points64",Lean.toJson xyz),("sites",Lean.toJson sites),("expected",Lean.toJson labels)]).compress

private def replay (level : Nat) (exportModels : Bool) : IO Unit := do
  let m := molecule level
  let tip := 3+2*level
  let d := level+1
  let expected := 14*2^d-1
  unless m.atomCount == 8*2^d-1 do throw (IO.userError "unexpected written graph size")
  let plain := geometry m tip false
  let flipped := geometry m tip true
  let route := (List.range level).map fun i => 3+2*i
  let some before := tipHands level plain | throw (IO.userError "degenerate terminal frame")
  let some after := tipHands level flipped | throw (IO.userError "degenerate inverted frame")
  let some (_,h) := before.head? | throw (IO.userError "empty tip list")
  unless before.length == 2^d && before.all (fun t => t.2 == h) &&
      after == before.map (fun (b,k) => (b,if b == tip then k.swap else k)) do
    throw (IO.userError "terminal inversion changed other tips")
  for metric in [Metric.construction,.auxiliary] do
    let count := RingDonorDepth.counts? m 0 [] metric .withheld
    unless count 3 (chain level) == some (expected,12) do
      throw (IO.userError s!"wrong occurrence budget at depth {d} with {repr metric}")
    unless (count 2 []).isNone && (count 3 (chain level ++ [⟨[],tip+1⟩])).isNone do
      throw (IO.userError "accepted an unrequested ligand")
    let mut labels : List (Option RingNestedActivePair.Labels) := []
    for i in List.range d do
      let path := route.take i
      let old := RingRecursiveDonors.fromRaw? m plain 0 path metric .withheld
      let new := RingRecursiveDonors.fromRaw? m flipped 0 path metric .withheld
      unless old == some none do throw (IO.userError s!"baseline assigned at {path}: {repr old}")
      let some (some label) := new | throw (IO.userError s!"no donor response at {path}: {repr new}")
      labels := labels ++ [some label]
      let correct := match label with
        | (.pseudoasymmetric a,.pseudoasymmetric b) => i+1 == d && a == b
        | (.chiral a,.chiral b) => i+1 < d && a.swap == b
        | _ => false
      unless correct do throw (IO.userError s!"unexpected donor response at {path}: {repr label}")
    if exportModels && metric == .auxiliary then
      for flip in [false,true] do
        let tipsNow := if flip then after else before
        for mirror in [false,true] do
          let arms := tipsNow.map fun (_,k) => letter (some (.chiral (if mirror then k.swap else k)))
          let forks := if flip then labels.map (fun l => letter (l.map (if mirror then Prod.snd else Prod.fst))) else List.replicate d ""
          exportModel d flip mirror m (if flip then flipped else plain)
            ([0] ++ route ++ tipsNow.map Prod.fst) (forks ++ arms)
  unless exportModels do IO.println s!"{d} requests, {2^d} oxiranes, {m.atomCount} atoms, {expected} occurrences, final ligand 12; one terminal inversion changes all {d} queried centers"

end NestedRingDemand

def main (args : List String) : IO Unit := do
  let limit := ((args.filter (fun a => a != "--export" && a != "--ranks")).head?.bind String.toNat?).getD 4
  for level in List.range limit do
    if args.contains "--ranks" then NestedRingDemand.rankReplay level
    else NestedRingDemand.replay level (args.contains "--export")
