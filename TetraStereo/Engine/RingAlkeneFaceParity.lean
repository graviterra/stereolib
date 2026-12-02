import TetraStereo.Engine.RingAlkeneConfiguration

/-! Restrict the priority order of the three real ligands of a trigonal face
to its two exterior ligands. This is a proposed compatibility condition for
Rule 1a on the same molecular constitution. -/
set_option autoImplicit false

namespace TetraStereo.Engine.RingAlkeneFaceParity
open OneCenter RingAlkeneConfiguration
open RingEndocyclicClosure (descriptor armKey? rule1a)

inductive AxisRank where
  | first | middle | last
  deriving DecidableEq, Repr

structure Order where
  axis : AxisRank
  ringSenior : Bool
  deriving DecidableEq, Repr

/-- Put the three real ligand positions into decreasing priority. -/
def Order.arrange {α : Type} (o : Order) (partner ring other : α) : α × α × α :=
  let (hi,lo) := if o.ringSenior then (ring,other) else (other,ring)
  match o.axis with
  | .first => (partner,hi,lo)
  | .middle => (hi,partner,lo)
  | .last => (hi,lo,partner)

/-- Accept exactly the six strict linear orders. Ties or an inconsistent
comparison triple do not define a face in this Rule 1a evaluator. -/
def orderOf : Ordering → Ordering → Ordering → Option Order
  | .gt,.gt,.gt => some ⟨.first,true⟩
  | .gt,.gt,.lt => some ⟨.first,false⟩
  | .lt,.gt,.gt => some ⟨.middle,true⟩
  | .gt,.lt,.lt => some ⟨.middle,false⟩
  | .lt,.lt,.gt => some ⟨.last,true⟩
  | .lt,.lt,.lt => some ⟨.last,false⟩
  | _,_,_ => none

def faceOrder? (m : RawMolecule) (center partner ring other : Nat) : Option Order := do
  let p ← armKey? m [center] partner
  let r ← armKey? m [center] ring
  let o ← armKey? m [center] other
  orderOf (rule1a p r) (rule1a p o) (rule1a r o)

theorem restrict_order {pr po ro : Ordering} {o : Order} (ok : orderOf pr po ro = some o) :
    ro = (if o.ringSenior then .gt else .lt) := by
  cases pr <;> cases po <;> cases ro <;> simp [orderOf] at ok <;> subst o <;> rfl

/-- An accepted three-way molecular ranking restricts to the direct Rule
1a comparison of the two exterior arms in the endpoint-rooted digraph. -/
theorem faceOrder_restrict {m : RawMolecule} {c p a b : Nat} {o : Order}
    (got : faceOrder? m c p a b = some o) :
    ∃ x y, armKey? m [c] a = some x ∧ armKey? m [c] b = some y ∧
      rule1a x y = (if o.ringSenior then .gt else .lt) := by
  simp only [faceOrder?,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,x,hx,y,hy,ok⟩ := got
  exact ⟨x,y,hx,hy,restrict_order ok⟩

/-- The relative bond descriptor cannot identify both absolute priorities. -/
theorem reverse_both (cis l r : Bool) : descriptor cis (!l) (!r) = descriptor cis l r := by
  cases cis <;> cases l <;> cases r <;> rfl

/-- Signed doubled area of the projected ligand triangle. The view vector
points towards the observer. Negative area is clockwise (Re). -/
def area (v : RationalVector3) (a b c : CartesianPoint3) : ℚ :=
  v.dot ((a.displacement b).cross (a.displacement c))

private theorem area_cycle (v : RationalVector3) (a b c : CartesianPoint3) :
    area v b c a = area v a b c := by
  simp only [area,CartesianPoint3.displacement,RationalVector3.dot,RationalVector3.cross]
  ring

private theorem area_swap (v : RationalVector3) (a b c : CartesianPoint3) :
    area v a c b = -area v a b c := by
  simp only [area,CartesianPoint3.displacement,RationalVector3.dot,RationalVector3.cross]
  ring

private def rankedArea (v : RationalVector3) (o : Order) (p a b : CartesianPoint3) : ℚ :=
  let (x,y,z) := o.arrange p a b
  area v x y z

/-- Inserting the axis partner between the exterior ligands reverses
the face sense. Moving it from first to last is an even permutation. -/
theorem ranked_area (v : RationalVector3) (o : Order) (p a b : CartesianPoint3) :
    rankedArea v o p a b =
      if (o.axis == .middle) == o.ringSenior then -(area v p a b) else area v p a b := by
  rcases o with ⟨rank,senior⟩
  cases rank <;> cases senior <;> simp +decide [rankedArea,Order.arrange] <;>
    first | rfl | exact area_cycle .. | exact area_swap .. |
      (simp only [area,CartesianPoint3.displacement,RationalVector3.dot,RationalVector3.cross]; ring)

inductive Hand where
  | re | si
  deriving Repr, DecidableEq

private def hand? (a : ℚ) : Option Hand :=
  if a < 0 then some .re else if 0 < a then some .si else none

/-- The projected center must lie strictly inside the three ligand rays.
This makes the observed priority cycle a genuine face orientation. -/
def surrounds (v : RationalVector3) (center p a b : CartesianPoint3) : Prop :=
  let x := area v center p a
  let y := area v center a b
  let z := area v center b p
  (0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0)

instance (v : RationalVector3) (c p a b : CartesianPoint3) : Decidable (surrounds v c p a b) := by
  unfold surrounds
  infer_instance

private theorem area_sum (v : RationalVector3) (c p a b : CartesianPoint3) :
    area v p a b = area v c p a + area v c a b + area v c b p := by
  simp only [area,CartesianPoint3.displacement,RationalVector3.dot,RationalVector3.cross]
  ring

private theorem side_sign (v : RationalVector3) (c p a b : CartesianPoint3)
    (inside : surrounds v c p a b) :
    (0 < area v p a b ↔ 0 < area v c p a) ∧ area v p a b ≠ 0 := by
  rw [area_sum v c p a b]
  rcases inside with ⟨h,i,j⟩ | ⟨h,i,j⟩
  · have t := add_pos (add_pos h i) j
    exact ⟨iff_of_true t h, ne_of_gt t⟩
  · have t := add_neg (add_neg h i) j
    exact ⟨iff_of_false (not_lt_of_gt t) (not_lt_of_gt h), ne_of_lt t⟩

/-- Recover which side the ring ligand occupies after correcting for the
position of the axis partner in the face order. -/
private def corrected (h : Hand) (axis : AxisRank) := (h == .re) != (axis == .middle)

def fromFaces (left right : Hand) (leftAxis rightAxis : AxisRank) : AlkeneEZ :=
  if corrected left leftAxis != corrected right rightAxis then .Z else .E

private theorem corrected_hand (v : RationalVector3) (o : Order) (c p a b : CartesianPoint3)
    (inside : surrounds v c p a b) (h : Hand) (face : hand? (rankedArea v o p a b) = some h) :
    corrected h o.axis = (decide (0 < area v c p a) != o.ringSenior) := by
  obtain ⟨sign,nz⟩ := side_sign v c p a b inside
  rw [ranked_area] at face
  rcases o with ⟨rank,senior⟩
  by_cases pos : 0 < area v p a b
  · have hc := sign.mp pos
    cases rank <;> cases senior <;> cases h <;> simp_all [corrected,hand?,not_lt_of_ge pos.le]
  · have neg : area v p a b < 0 := lt_of_le_of_ne (le_of_not_gt pos) nz
    have hc := mt sign.mpr pos
    rw [decide_eq_false hc]
    cases rank <;> cases senior <;> cases h <;> simp_all +decide [hand?,not_lt_of_ge neg.le]

/-- Exact projected E/Z for every common view with two interior projected
centers. Compare the two ring rays against the SAME axis p→q for cis/trans.
The q-centered wedge naturally uses the reversed axis q→p. -/
theorem face_bond_parity (v : RationalVector3) (p q a b x y : CartesianPoint3)
    (l r : Order) (lh rh : Hand)
    (li : surrounds v p q a b) (ri : surrounds v q p x y)
    (lf : hand? (rankedArea v l q a b) = some lh) (rf : hand? (rankedArea v r p x y) = some rh) :
    fromFaces lh rh l.axis r.axis =
      descriptor (decide (0 < area v p q a) != decide (0 < area v q p x))
        l.ringSenior r.ringSenior := by
  unfold fromFaces
  rw [corrected_hand _ _ _ _ _ _ li _ lf,corrected_hand _ _ _ _ _ _ ri _ rf]
  cases decide (0 < area v p q a) <;> cases decide (0 < area v q p x) <;>
    cases l.ringSenior <;> cases r.ringSenior <;> rfl

structure Face where
  order : Order
  hand : Hand
  deriving Repr, DecidableEq

structure Report where
  left : Face
  right : Face
  deriving Repr, DecidableEq

def Report.ez (r : Report) := fromFaces r.left.hand r.right.hand r.left.order.axis r.right.order.axis

private def readFace? (m : RawMolecule) (g : SpatialConfiguration) (v : RationalVector3)
    (center axis ring other : Nat) : Option Face := do
  let c ← g.positions[center]?
  let p ← g.positions[axis]?
  let a ← g.positions[ring]?
  let b ← g.positions[other]?
  guard (surrounds v c p a b)
  let o ← faceOrder? m center axis ring other
  return ⟨o,← hand? (rankedArea v o p a b)⟩

/-- Common view fixed by the sorted endpoint indices and the first ring ray,
independently of all ranks. Returns the two measured faces in that view. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option Report := do
  guard (RingAlkeneConfiguration.supported m && g.positions.length == m.atomCount)
  let p := min i j
  let q := max i j
  let f := (← frame? m p q).val
  let cp ← g.positions[p]?
  let cq ← g.positions[q]?
  let a ← g.positions[f.leftRing]?
  let view := (cp.displacement cq).cross (cp.displacement a)
  return ⟨← readFace? m g view p q f.leftRing f.leftOther,
    ← readFace? m g view q p f.rightRing f.rightOther⟩

end TetraStereo.Engine.RingAlkeneFaceParity
assert_kernel_only TetraStereo.Engine.RingAlkeneFaceParity.face_bond_parity
assert_kernel_only TetraStereo.Engine.RingAlkeneFaceParity.restrict_order
assert_kernel_only TetraStereo.Engine.RingAlkeneFaceParity.faceOrder_restrict
