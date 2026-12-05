import TetraStereo.Engine.RingSharedArmRefusal

/-! Detect indistinguishable saturated substituents at a double-bond end.
A rooted tree traversal proposes a correspondence. A separate finite graph check
validates every atom and bond and the effect at every other focus. -/
namespace TetraStereo.Engine.RingAlkenePendantExchange
open OneCenter
set_option autoImplicit false

private structure Arm where
  atoms : List Nat
  shape : List Nat

/-- Canonicalize the rooted saturated tree from its leaves inward. Each
atom contributes its nuclear charge, mass and number of children. A return
to the active path rejects a cyclic arm. The resulting correspondence still
has to pass the independent whole-graph exchange and detachment checks. -/
private def arm? (m : RawMolecule) : Nat → List Nat → Nat → Nat → Option Arm
  | 0,_,_,_ => none
  | fuel+1,seen,parent,v => do
    let ns := (m.writtenNeighbors v).erase parent
    guard (!seen.contains v && m.bondOrder parent v == 1 && ns.all (fun w => m.bondOrder v w == 1))
    let children ← ns.mapM (arm? m fuel (v::seen) v)
    let sorted := children.mergeSort (fun a b => List.compareLex compare a.shape b.shape != .gt)
    return ⟨v :: sorted.flatMap Arm.atoms,
      m.atomZAt v :: m.atomMassAt v :: ns.length :: sorted.flatMap Arm.shape⟩

/-- Every external attachment of this arm is the one bond from its first
atom to the alkene endpoint. A ring path returning to a shared bridgehead
cannot serve as a pendant. -/
def Detached (m : RawMolecule) (p root : Nat) (arm : List Nat) : Prop :=
  root ∈ arm ∧ ∀ v ∈ arm, ∀ w ∈ m.writtenNeighbors v, w ∈ arm ∨ (v = root ∧ w = p)

instance {m p root arm} : Decidable (Detached m p root arm) := by unfold Detached; infer_instance

/-- The double-bond endpoints stay in place. The support contains only
saturated atoms whose local frames are independently certified inactive.
At every other remote focus each incident ligand is fixed individually. -/
structure Certificate (m : RawMolecule) (p q : Nat) where
  left : Nat
  right : Nat
  exterior : (m.writtenNeighbors p).erase q = [left,right]
  distinct : left ≠ right
  doubleBond : m.bondOrder p q = 2
  support : List Nat
  pendants : ∃ xs ys, xs ++ ys = support ∧ (xs ++ ys).Nodup ∧
    Detached m p left xs ∧ Detached m p right ys
  proximal : p ∉ support
  distal : q ∉ support
  inactive : ∀ v ∈ support, RingSharedArmRefusal.Inactive m v ∧
    ((m.writtenNeighbors v).all fun w => m.bondOrder v w == 1) = true
  exchange : Equiv.Perm (RingTerminalPair.Atom m)
  symmetry : RingSilentPair.Symmetry m p left right (m.writtenNeighbors p) support exchange
  left_image : ∃ a b : RingTerminalPair.Atom m, a.val = left ∧ b.val = right ∧ exchange a = b ∧ exchange b = a

/-- A constitutional exchange can also relate stereogenic substituents.
The two disjoint supports are retained for checking their donor populations. -/
structure Matched (m : RawMolecule) (p q : Nat) where
  left : Nat
  right : Nat
  xs : List Nat
  ys : List Nat
  exterior : (m.writtenNeighbors p).erase q = [left,right]
  distinct : left ≠ right
  doubleBond : m.bondOrder p q = 2
  disjoint : (xs ++ ys).Nodup
  leftDetached : Detached m p left xs
  rightDetached : Detached m p right ys
  proximal : p ∉ xs ++ ys
  distal : q ∉ xs ++ ys
  exchange : Equiv.Perm (RingTerminalPair.Atom m)
  symmetry : RingSilentPair.Symmetry m p left right (m.writtenNeighbors p) (xs ++ ys) exchange
  left_image : ∃ a b : RingTerminalPair.Atom m, a.val = left ∧ b.val = right ∧ exchange a = b ∧ exchange b = a

/-- Swap corresponding atoms of the two proposed pendant trees.
Even a proposed correspondence with the wrong chemistry must pass all
certificate fields before the reader can use it. -/
def match? (m : RawMolecule) (p q : Nat) : Option (Matched m p q) := do
  match h : (m.writtenNeighbors p).erase q with
  | [a,b] => do
    guard (m.atomZAt a == m.atomZAt b && (m.writtenNeighbors a).length == (m.writtenNeighbors b).length)
    let left ← arm? m (m.atomCount+1) [p] p a
    let right ← arm? m (m.atomCount+1) [p] p b
    guard (left.shape == right.shape)
    let xs := left.atoms
    let ys := right.atoms
    let support := xs ++ ys
    guard (xs.length == ys.length)
    let detached : Prop := support.Nodup ∧ Detached m p a xs ∧ Detached m p b ys
    if proof : detached then
      let e := RingSharedArmRefusal.permutation m (xs.zip ys)
      if edges : a ≠ b ∧ m.bondOrder p q = 2 ∧ p ∉ support ∧ q ∉ support then
        if ha : a < m.atomCount ∧ b < m.atomCount then
          let l : RingTerminalPair.Atom m := ⟨a,ha.1⟩
          let r : RingTerminalPair.Atom m := ⟨b,ha.2⟩
          if swap : e l = r ∧ e r = l then
            if sym : RingSilentPair.Symmetry m p a b (m.writtenNeighbors p) support e then
              return ⟨a,b,xs,ys,h,edges.1,edges.2.1,proof.1,proof.2.1,proof.2.2,
                edges.2.2.1,edges.2.2.2,e,sym,l,r,rfl,rfl,swap⟩
    none
  | _ => none

def check? (m : RawMolecule) (p q : Nat) : Option (Certificate m p q) := do
  let c ← match? m p q
  if quiet : ∀ v ∈ c.xs ++ c.ys, RingSharedArmRefusal.Inactive m v ∧
      ((m.writtenNeighbors v).all fun w => m.bondOrder v w == 1) = true then
    return ⟨c.left,c.right,c.exterior,c.distinct,c.doubleBond,c.xs ++ c.ys,
      ⟨c.xs,c.ys,rfl,c.disjoint,c.leftDetached,c.rightDetached⟩,c.proximal,c.distal,
      quiet,c.exchange,c.symmetry,c.left_image⟩
  none

/-- Unequal nuclear charges decide immediately. Equal charges can use Rule 2
here only when both rays end at real, singly bonded terminal atoms and both
masses are known. No mass can preempt a deeper Rule 1 comparison. -/
def rayBefore (m : RawMolecule) (v a b : Nat) : Bool :=
  m.atomZAt a > m.atomZAt b || (m.atomZAt a == m.atomZAt b &&
    m.writtenNeighbors a == [v] && m.writtenNeighbors b == [v] &&
    m.bondOrder v a == 1 && m.bondOrder v b == 1 &&
    (do return (← m.atomMassAt? a) > (← m.atomMassAt? b) : Option Bool).getD false)

theorem equal_terminal_rays (m : RawMolecule) (v a b x y : Nat)
    (z : m.atomZAt a = m.atomZAt b)
    (ha : m.writtenNeighbors a = [v]) (hb : m.writtenNeighbors b = [v])
    (ba : m.bondOrder v a = 1) (bb : m.bondOrder v b = 1)
    (ma : m.atomMassAt? a = some x) (mb : m.atomMassAt? b = some y) :
    rayBefore m v a b = decide (y < x) := by
  simp [rayBefore,z,ha,hb,ba,bb,ma,mb]

/-- On the graph used to find corresponding donors, identify a written
nuclide with the ordinary spelling only when both have the same known
production mass. The original raw record is retained by the caller. -/
private def massSpelling (a : AtomSpec) : AtomSpec :=
  if a.isotope?.isSome && (RawMolecule.rule2MassPico? a.element none).isSome &&
      RawMolecule.rule2MassPico? a.element a.isotope? == RawMolecule.rule2MassPico? a.element none then
    {a with isotope? := none} else a

def commonMassSpellings (m : RawMolecule) : RawMolecule :=
  {m with atoms := m.atoms.map massSpelling}

private theorem spelling_element (a : AtomSpec) : (massSpelling a).element = a.element := by
  unfold massSpelling
  split <;> rfl

private theorem spelling_mass (a : AtomSpec) :
    RawMolecule.rule2MassPico? (massSpelling a).element (massSpelling a).isotope? =
      RawMolecule.rule2MassPico? a.element a.isotope? := by
  unfold massSpelling
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact h.2.symm
  · rfl

/-- Atom order, bonds, written neighbors, nuclear charge and exact Rule 2
mass at every original index are preserved, including a failed mass lookup. -/
theorem commonMassSpellings_data (m : RawMolecule) (a b : Nat) :
    (commonMassSpellings m).atomCount = m.atomCount ∧
    (commonMassSpellings m).writtenNeighbors a = m.writtenNeighbors a ∧
    (commonMassSpellings m).bondOrder a b = m.bondOrder a b ∧
    (commonMassSpellings m).atomZAt a = m.atomZAt a ∧
    (commonMassSpellings m).atomMassAt? a = m.atomMassAt? a := by
  refine ⟨by simp [commonMassSpellings,RawMolecule.atomCount],rfl,rfl,?_⟩
  have lookup : (commonMassSpellings m).atomAt? a = (m.atomAt? a).map massSpelling :=
    RawMolecule.listGet?_map _ _ _
  cases h : m.atomAt? a with
  | none => simp [RawMolecule.atomZAt,RawMolecule.atomMassAt?,lookup,h]
  | some x =>
    simp [RawMolecule.atomZAt,RawMolecule.atomMassAt?,lookup,h,spelling_element]
    simpa only [spelling_element] using spelling_mass x

theorem commonMassSpellings_ray (m : RawMolecule) (v a b : Nat) :
    rayBefore (commonMassSpellings m) v a b = rayBefore m v a b := by
  have x := commonMassSpellings_data m a v
  have y := commonMassSpellings_data m b v
  simp only [rayBefore,x.2.2.2.1,y.2.2.2.1,x.2.2.2.2,y.2.2.2.2]
  rfl

structure Frame (m : RawMolecule) (v : Nat) where
  order : List Nat
  carbon : m.atomZAt v = 6
  four : (m.writtenNeighbors v).length = 4
  saturated : RingSilentPair.Neighbors m v (m.writtenNeighbors v)
  perm : order.Perm (m.writtenNeighbors v)
  strict : order.Pairwise (fun a b => rayBefore m v a b = true)

/-- The domain has four rays, hence at most 24 candidate orders. A successful
frame records the strict comparison for each of the six physical pairs. -/
def frame? (m : RawMolecule) (v : Nat) : Option (Frame m v) := do
  let ns := m.writtenNeighbors v
  if domain : m.atomZAt v = 6 ∧ ns.length = 4 ∧ RingSilentPair.Neighbors m v ns then
    let test := fun (row : List Nat) => decide (row.Pairwise (fun a b => rayBefore m v a b = true))
    let ⟨order,found⟩ ← (ns.permutations'.find? test).attach
    return ⟨order,domain.1,domain.2.1,domain.2.2,List.mem_permutations'.mp
      (List.mem_of_find?_eq_some found),of_decide_eq_true (List.find?_some (p := test) found)⟩
  none

theorem frame_iff (m : RawMolecule) (v : Nat) :
    (frame? m v).isSome = true ↔ Nonempty (Frame m v) := by
  constructor
  · intro h
    exact ⟨(frame? m v).get h⟩
  · rintro ⟨f⟩
    let test := fun (row : List Nat) => decide (row.Pairwise (fun a b => rayBefore m v a b = true))
    have ok : test f.order = true := decide_eq_true f.strict
    have mem := List.mem_permutations'.mpr f.perm
    have domain := And.intro f.carbon (And.intro f.four f.saturated)
    cases found : (m.writtenNeighbors v).permutations'.find? test with
    | none => exact False.elim (by simpa [ok] using (List.find?_eq_none.mp found f.order mem))
    | some row =>
      have att {α : Type} {o : Option α} {a : α} (h : o = some a) :
          o.attach = some ⟨a,h⟩ := by subst o; rfl
      dsimp [test] at found
      simp [frame?,domain,att found]

private def priorityKey (m : RawMolecule) (a : Nat) : Nat ×ₗ Nat :=
  toLex (m.atomZAt a,m.atomMassAt a)

private theorem key_decreases {m : RawMolecule} {v a b : Nat} (h : rayBefore m v a b) :
    priorityKey m b < priorityKey m a := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  by_cases z : m.atomZAt a = m.atomZAt b
  · right
    refine ⟨z.symm,?_⟩
    cases ma : m.atomMassAt? a <;> cases mb : m.atomMassAt? b <;>
      simp [rayBefore,z,ma,mb] at h
    simpa [RawMolecule.atomMassAt,ma,mb] using h.2
  · left
    simpa [rayBefore,z] using h

/-- A strict physical ordering is unique, independently of which
permutation the reader tries first. -/
theorem Frame.unique {m : RawMolecule} {v : Nat} (f g : Frame m v) : f.order = g.order :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba =>
    False.elim ((lt_asymm (key_decreases ab)) (key_decreases ba)))
    f.strict g.strict (f.perm.trans g.perm.symm)

/-- Exactly six unordered comparisons determine admission for a saturated
four-coordinate carbon. When any two physical rays cannot be distinguished
by this rule, no permutation can manufacture a donor hand. -/
theorem frame_iff_distinguished (m : RawMolecule) (v : Nat) (carbon : m.atomZAt v = 6)
    (four : (m.writtenNeighbors v).length = 4)
    (sat : RingSilentPair.Neighbors m v (m.writtenNeighbors v)) :
    (frame? m v).isSome = true ↔ ∀ a ∈ m.writtenNeighbors v, ∀ b ∈ m.writtenNeighbors v,
      a ≠ b → rayBefore m v a b = true ∨ rayBefore m v b a = true := by
  rw [frame_iff]
  constructor
  · rintro ⟨f⟩ a ha b hb ne
    obtain ⟨i,hi⟩ := List.get_of_mem (f.perm.mem_iff.mpr ha)
    obtain ⟨j,hj⟩ := List.get_of_mem (f.perm.mem_iff.mpr hb)
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (hi ▸ hj ▸ f.strict.rel_get_of_lt h)
    · exact False.elim (ne (hi.symm.trans (h ▸ hj)))
    · exact Or.inr (hi ▸ hj ▸ f.strict.rel_get_of_lt h)
  · intro distinguish
    let ge := fun a b => decide (priorityKey m b ≤ priorityKey m a)
    have sorted := List.pairwise_mergeSort (le := ge)
      (fun a b c ab bc => decide_eq_true (le_trans (of_decide_eq_true bc) (of_decide_eq_true ab)))
      (fun a b => by simp [ge,le_total]) (m.writtenNeighbors v)
    have perm := List.mergeSort_perm (m.writtenNeighbors v) ge
    refine ⟨⟨_,carbon,four,sat,perm,?_⟩⟩
    apply List.Pairwise.imp_of_mem (p := sorted.and (perm.nodup_iff.mpr sat.1))
    intro a b ha hb h
    rcases distinguish a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) h.2 with win | lose
    · exact win
    · exact False.elim ((not_lt_of_ge (of_decide_eq_true h.1)) (key_decreases lose))

/-- All sites in the arm other than this tetrahedron have an independent
certificate of inactivity. The support can contain arbitrarily many atoms. -/
structure Donor (m : RawMolecule) (arm : List Nat) where
  site : RingTerminalPair.Atom m
  member : site.val ∈ arm
  frame : Frame m site
  others : ∀ a ∈ arm, a ≠ site.val → RingSharedArmRefusal.Inactive m a
  single : ∀ a ∈ arm, ((m.writtenNeighbors a).all fun w => m.bondOrder a w == 1) = true

private def donor? (m : RawMolecule) (arm : List Nat) : Option (Donor m arm) := do
  let ⟨v,found⟩ ← (arm.find? (fun a => !decide (RingSharedArmRefusal.Inactive m a))).attach
  if h : v < m.atomCount ∧ (∀ a ∈ arm, a ≠ v → RingSharedArmRefusal.Inactive m a) ∧
      ∀ a ∈ arm, ((m.writtenNeighbors a).all fun w => m.bondOrder a w == 1) = true then
    return ⟨⟨v,h.1⟩,List.mem_of_find?_eq_some found,← frame? m v,h.2.1,h.2.2⟩
  none

structure DonorPair (m : RawMolecule) (p q : Nat) where
  arms : Matched m p q
  first : Donor m arms.xs
  second : Donor m arms.ys
  corresponding : arms.exchange first.site = second.site
  orderedImage : first.frame.order.map (fun a => if h : a < m.atomCount then
    (arms.exchange ⟨a,h⟩).val else a) = second.frame.order

def donorPair? (m : RawMolecule) (p q : Nat) : Option (DonorPair m p q) := do
  let arms ← match? m p q
  let x ← donor? m arms.xs
  let y ← donor? m arms.ys
  if h : arms.exchange x.site = y.site ∧ x.frame.order.map (fun a =>
      if ha : a < m.atomCount then (arms.exchange ⟨a,ha⟩).val else a) = y.frame.order then
    return ⟨arms,x,y,h.1,h.2⟩
  none

theorem Certificate.automorphism {m : RawMolecule} {p q : Nat} (c : Certificate m p q) :
    c.exchange ∈ m.toMoleculeGraph.Aut := by
  have atoms := c.symmetry.1
  exact ⟨fun v => congrArg (fun s : AtomSpec => s.element.atomicNumber) (atoms v).1,
    fun v => (atoms v).2,fun v => congrArg AtomSpec.charge (atoms v).1,c.symmetry.2.1⟩

theorem Certificate.remote_frame {m : RawMolecule} {p q : Nat} (c : Certificate m p q)
    (k : RingTerminalPair.Atom m) (away : k.val ≠ p) :
    (RingSharedArmRefusal.Inactive m k ∧ ((m.writtenNeighbors k).all fun w => m.bondOrder k w == 1) = true) ∨
      (c.exchange k = k ∧ ∀ v, m.toMoleculeGraph.Adj k v → c.exchange v = v) := by
  by_cases inside : k.val ∈ c.support
  · exact Or.inl (c.inactive k inside)
  · exact Or.inr ⟨c.symmetry.2.2.1 k inside,fun v => c.symmetry.2.2.2.2 k v away inside⟩

/-- A root on any other double bond is outside both saturated pendants.
The exchange fixes the root and each of its incident ligands individually. -/
theorem Certificate.fixes_double_frame {m : RawMolecule} {p q : Nat} (c : Certificate m p q)
    (root partner : RingTerminalPair.Atom m) (away : root.val ≠ p) (dbl : m.bondOrder root partner = 2) :
    c.exchange root = root ∧ ∀ v, m.toMoleculeGraph.Adj root v → c.exchange v = v := by
  rcases c.remote_frame root away with quiet | fixed
  · have row := quiet.1.2.1.2.2 partner
    rw [dbl] at row
    split at row <;> contradiction
  · exact fixed

end TetraStereo.Engine.RingAlkenePendantExchange
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.Certificate.automorphism
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.Certificate.remote_frame
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.Certificate.fixes_double_frame
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.frame_iff
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.equal_terminal_rays
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.Frame.unique
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.frame_iff_distinguished
assert_kernel_only TetraStereo.Engine.RingAlkenePendantExchange.commonMassSpellings_ray
