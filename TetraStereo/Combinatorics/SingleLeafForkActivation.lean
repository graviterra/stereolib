import Init

namespace TetraStereo.Combinatorics.SingleLeafForkActivation

/-- Daughter slots are oriented by the fixed local fork frame. -/
inductive Tree where
  | leaf (hand : Bool)
  | fork (left right : Tree)
  deriving DecidableEq

def uniform : Nat → Bool → Tree
  | 0, b => .leaf b
  | h + 1, b => .fork (uniform h b) (uniform h b)

/-- Invert the terminal hand selected by the address (false goes left). -/
def oneFlip : List Bool → Bool → Tree
  | [], b => .leaf (!b)
  | false :: p, b => .fork (oneFlip p b) (uniform p.length b)
  | true :: p, b => .fork (uniform p.length b) (oneFlip p b)

/-- An existing fork is active exactly when its two daughter trees differ. -/
def ActiveAt : Tree → List Bool → Prop
  | .leaf _, _ => False
  | .fork l r, [] => l ≠ r
  | .fork l _, false :: q => ActiveAt l q
  | .fork _ r, true :: q => ActiveAt r q

/-- The first address ends strictly before the second on the same path. -/
def StrictAncestor : List Bool → List Bool → Prop
  | _, [] => False
  | [], _ :: _ => True
  | a :: q, b :: p => a = b ∧ StrictAncestor q p

theorem oneFlip_ne_uniform (p : List Bool) (b : Bool) :
    oneFlip p b ≠ uniform p.length b := by
  induction p with
  | nil => cases b <;> simp [oneFlip, uniform]
  | cons d p ih => cases d <;> simp [oneFlip, uniform, ih]

theorem uniform_inactive (h : Nat) (b : Bool) (q : List Bool) :
    ¬ ActiveAt (uniform h b) q := by
  induction h generalizing q with
  | zero => simp [uniform, ActiveAt]
  | succ h ih =>
    cases q with
    | nil => simp [uniform, ActiveAt]
    | cons d q => cases d <;> exact ih q

theorem oneFlip_active_iff_strictAncestor (p q : List Bool) (b : Bool) :
    ActiveAt (oneFlip p b) q ↔ StrictAncestor q p := by
  induction p generalizing q with
  | nil => simp [oneFlip, ActiveAt, StrictAncestor]
  | cons d p ih =>
    cases q with
    | nil =>
      cases d <;> simp [oneFlip, ActiveAt, StrictAncestor, oneFlip_ne_uniform,
        Ne.symm (oneFlip_ne_uniform p b)]
    | cons e q =>
      cases d <;> cases e <;>
        simp [oneFlip, ActiveAt, StrictAncestor, uniform_inactive, ih]

end TetraStereo.Combinatorics.SingleLeafForkActivation
