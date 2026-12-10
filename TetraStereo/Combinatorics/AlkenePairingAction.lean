import Std

/-! The local permutation induced by a signed graph automorphism fixing a
marked ordinary alkene as an unordered edge. Molecular recognition and the
cycle-rank bound are separate graph arguments. -/

namespace TetraStereo.Combinatorics.AlkenePairingAction

structure Action where
  swapEnds : Bool
  left : Bool
  right : Bool
  deriving DecidableEq

def Action.flip (a : Action) : Bool := a.left ^^ a.right

def Action.port (a : Action) (side position : Bool) : Bool × Bool :=
  (side ^^ a.swapEnds, position ^^ (if side then a.right else a.left))

def identity : Action := ⟨false, false, false⟩

/-- Apply a first, then b. The two local reversals refer to source ends. -/
def after (a b : Action) : Action :=
  ⟨a.swapEnds ^^ b.swapEnds, a.left ^^ (if a.swapEnds then b.right else b.left),
    a.right ^^ (if a.swapEnds then b.left else b.right)⟩

theorem after_port (a b : Action) (endBit i : Bool) :
    (after a b).port endBit i = b.port (a.port endBit i).1 (a.port endBit i).2 := by
  rcases a with ⟨s,l,r⟩; rcases b with ⟨t,m,n⟩
  cases s <;> cases l <;> cases r <;> cases t <;> cases m <;> cases n <;>
    cases endBit <;> cases i <;> decide

/-- The relation bit of a matched pair changes by the XOR of the local flips,
even when the end atoms exchange and their two images are written in reverse. -/
theorem matched_ports (a : Action) (i relation : Bool) :
    ((a.port false i).2 ^^ (a.port true (i ^^ relation)).2) =
      (relation ^^ a.flip) := by
  rcases a with ⟨s,l,r⟩
  cases s <;> cases l <;> cases r <;> cases i <;> cases relation <;> decide

theorem flip_after (a b : Action) : (after a b).flip = (a.flip ^^ b.flip) := by
  rcases a with ⟨s,l,r⟩; rcases b with ⟨t,m,n⟩
  cases s <;> cases l <;> cases r <;> cases t <;> cases m <;> cases n <;> decide

theorem square_of_odd_end_exchange (a : Action) :
    a.swapEnds = true → a.flip = true → after a a = ⟨false,true,true⟩ := by
  rcases a with ⟨s,l,r⟩
  cases s <;> cases l <;> cases r <;> decide

private theorem forces_quarter (r p : Action) :
    r.swapEnds = true → r.flip = true →
    (p.swapEnds = false → p.flip = false) →
    ((after p r).swapEnds = false → (after p r).flip = false) →
    p.swapEnds = p.flip := by
  rcases p with ⟨s,l,h⟩; rcases r with ⟨t,m,n⟩
  cases s <;> cases l <;> cases h <;> cases t <;> cases m <;> cases n <;> decide

private theorem four_powers (r p : Action) :
    r.swapEnds = true → r.flip = true → p.swapEnds = p.flip →
    p = identity ∨ p = r ∨ p = after r r ∨ p = after (after r r) r := by
  rcases p with ⟨s,l,h⟩; rcases r with ⟨t,m,n⟩
  cases s <;> cases l <;> cases h <;> cases t <;> cases m <;> cases n <;> decide

/-- Giving one endpoint a distinguishing color splits a single pairing orbit
exactly when the port image is the four quarter-turn powers. The hypotheses
say only that P contains the identity and is closed under composition. -/
theorem isotope_split_iff (P : Action → Prop) (one : P identity)
    (mul : ∀ a b, P a → P b → P (after a b)) :
    ((∃ r, P r ∧ r.flip = true) ∧
      (∀ p, P p → p.swapEnds = false → p.flip = false)) ↔
    (∀ p, P p ↔ p.swapEnds = p.flip) := by
  constructor
  · rintro ⟨⟨r, hr, odd⟩, fixedEnds⟩
    have sr : r.swapEnds = true := by
      cases h : r.swapEnds with
      | false => have bad := fixedEnds r hr h; simp_all
      | true => rfl
    intro p
    constructor
    · intro hp
      exact forces_quarter r p sr odd (fixedEnds p hp) (fixedEnds _ (mul p r hp hr))
    · intro h
      rcases four_powers r p sr odd h with h | h | h | h
      · exact h ▸ one
      · exact h ▸ hr
      · exact h ▸ mul r r hr hr
      · exact h ▸ mul _ r (mul r r hr hr) hr
  · intro membership
    constructor
    · exact ⟨⟨true,true,false⟩, (membership _).2 rfl, rfl⟩
    · intro p hp h
      exact ((membership p).1 hp).symm.trans h

/-- In the isotope-switch class, choosing a labelled hub and choosing a
pairing gives four records. Their joint equivalence is exactly equality of
the XOR, so assigning the isotope before or after the pairing gives the
same two classes. Hub and slot indices are relative to a fixed frame. -/
theorem same_isotopomer_iff (P : Action → Prop)
    (image : ∀ p, P p ↔ p.swapEnds = p.flip) (hub geom hub' geom' : Bool) :
    (∃ p, P p ∧ (hub ^^ p.swapEnds) = hub' ∧ (geom ^^ p.flip) = geom') ↔
    (hub ^^ geom) = (hub' ^^ geom') := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    rw [(image p).1 hp]
    cases hub <;> cases geom <;> cases p.flip <;> decide
  · intro eq
    let change := hub ^^ hub'
    refine ⟨⟨change, change, false⟩, (image _).2 ?_, ?_, ?_⟩ <;>
      cases hub <;> cases geom <;> cases hub' <;> cases geom' <;>
      first | rfl | cases eq

end TetraStereo.Combinatorics.AlkenePairingAction
