import TetraStereo.Engine.RingMancudeConstitution

namespace AlkeneCircuitParity

/-- True means the same-side matching takes path 0 to path 1 at this alkene. -/
def parity : List Bool → Bool
  | [] => false
  | a :: as => xor a (parity as)

/-- Choose the ordering of each pair of carbon paths. At a double bond the
    incoming and outgoing choices are shared with its two neighbors. -/
def Relabel : Bool → List Bool → List Bool → Bool → Prop
  | s, [], [], t => s = t
  | s, a :: as, b :: bs, t =>
    ∃ u : Bool, xor (xor s a) u = b ∧ Relabel u as bs t
  | _, _, _, _ => False

theorem relabel_iff (xs ys : List Bool) (s t : Bool) :
    Relabel s xs ys t ↔ xs.length = ys.length ∧ xor (xor s (parity xs)) t = parity ys := by
  induction xs generalizing ys s t with
  | nil =>
    cases ys <;> cases s <;> cases t <;> simp [Relabel, parity]
  | cons a as ih =>
    cases ys with
    | nil => simp [Relabel]
    | cons b bs =>
      simp only [Relabel, Bool.exists_bool, ih, List.length_cons, Nat.succ.injEq, parity]
      cases s <;> cases t <;> cases a <;> cases b <;>
        cases parity as <;> cases parity bs <;> simp

/-- A closed sequence of path exchanges relates precisely the frame lists of equal parity. -/
theorem closed_iff (xs ys : List Bool) :
    (∃ s, Relabel s xs ys s) ↔ xs.length = ys.length ∧ parity xs = parity ys := by
  simp only [Bool.exists_bool, relabel_iff]
  cases parity xs <;> cases parity ys <;> simp

def follow (side : Bool) : List Bool → Bool
  | [] => side
  | bit :: bits => follow (xor side bit) bits

theorem return_side (xs : List Bool) (s : Bool) : follow s xs = xor s (parity xs) := by
  induction xs generalizing s with
  | nil => simp [follow, parity]
  | cons a as ih => simp [follow, parity, ih]

/-- Forget any one alkene. Every assignment to all remaining frames extends to both classes. -/
theorem missing_frame (before after : List Bool) :
    parity (before ++ false :: after) ≠ parity (before ++ true :: after) := by
  induction before with
  | nil => simp [parity]
  | cons a as ih => cases a <;> simpa [parity] using ih

assert_kernel_only relabel_iff
assert_kernel_only closed_iff
assert_kernel_only return_side
assert_kernel_only missing_frame

/-- Senior chain indices just before and after a C=C give its E bit.
    The same chain pair can have a different senior chain at the next C=C. -/
theorem corrected_step (incoming frame outgoing nextIncoming : Bool) :
    xor (xor (xor incoming frame) outgoing) (xor outgoing nextIncoming) =
      xor (xor incoming frame) nextIncoming := by
  cases incoming <;> cases frame <;> cases outgoing <;> cases nextIncoming <;> decide

def corrected (observations : List (Bool × Bool)) : List Bool :=
  observations.map fun (isE, changesOnPath) => xor isE changesOnPath

theorem corrected_parity (obs : List (Bool × Bool)) :
    parity (corrected obs) = xor (parity (obs.map Prod.fst)) (parity (obs.map Prod.snd)) := by
  induction obs with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨e,d⟩
    change xor (xor e d) (parity (corrected rest)) = _
    rw [ih]
    simp only [List.map_cons, parity]
    cases e <;> cases d <;> cases parity (rest.map Prod.fst) <;>
      cases parity (rest.map Prod.snd) <;> decide

theorem isotope_readout (frames : List Bool) (obs : List (Bool × Bool))
    (closed : ∃ s, Relabel s frames (corrected obs) s) :
    parity frames = xor (parity (obs.map Prod.fst)) (parity (obs.map Prod.snd)) :=
  ((closed_iff ..).mp closed).2.trans (corrected_parity obs)

assert_kernel_only corrected_step
assert_kernel_only corrected_parity
assert_kernel_only isotope_readout

/-- Local E/Z observations threaded by actual senior-chain indices. At each
    junction `outgoing` is the senior index on the outgoing path pair and `next`
    is its senior index at the next junction. Closing the thread identifies the
    final incoming index with the initial one. -/
def IndexedReadout : Bool → List Bool → List (Bool × Bool) → Bool → Prop
  | s, [], [], t => s = t
  | s, frame :: frames, observation :: observations, t =>
    ∃ outgoing next : Bool,
      observation = (xor (xor s frame) outgoing, xor outgoing next) ∧
      IndexedReadout next frames observations t
  | _, _, _, _ => False

/-- The local index equations construct the path exchange; no global parity
    equality or closed exchange is an input. -/
theorem indexed_readout_relabel (frames : List Bool) (obs : List (Bool × Bool))
    (s t : Bool) (h : IndexedReadout s frames obs t) :
    Relabel s frames (corrected obs) t := by
  induction frames generalizing obs s t with
  | nil =>
    cases obs with
    | nil => exact h
    | cons _ _ => exact False.elim h
  | cons frame frames ih =>
    cases obs with
    | nil => exact False.elim h
    | cons observation observations =>
      obtain ⟨outgoing, next, rfl, rest⟩ := h
      change ∃ u : Bool,
        xor (xor s frame) u =
          xor (xor (xor s frame) outgoing) (xor outgoing next) ∧ _
      exact ⟨next, (corrected_step s frame outgoing next).symm,
        ih observations next t rest⟩

theorem closed_indexed_isotope_readout (frames : List Bool)
    (obs : List (Bool × Bool)) (s : Bool)
    (h : IndexedReadout s frames obs s) :
    parity frames = xor (parity (obs.map Prod.fst)) (parity (obs.map Prod.snd)) :=
  isotope_readout frames obs ⟨s, indexed_readout_relabel frames obs s s h⟩

assert_kernel_only indexed_readout_relabel
assert_kernel_only closed_indexed_isotope_readout

open TetraStereo.OneCenter TetraStereo.Engine

/-- The three 1,4-cyclohexylidene units of McMurry's C18 triene.
    The carbon numbering matches the three consecutive pairs of internal paths below. -/
private def triene (marks : List Nat) : RawMolecule :=
  let path (p i q : Nat) : List RawBond :=
    [⟨p,i,.single⟩, ⟨i,i+1,.single⟩, ⟨i+1,q,.single⟩]
  let axes : List RawBond := [⟨0,1,.double⟩,⟨2,3,.double⟩,⟨4,5,.double⟩]
  let rings := path 1 6 2 ++ path 1 8 2 ++ path 3 10 4 ++ path 3 12 4 ++
    path 5 14 0 ++ path 5 16 0
  let atoms := (List.range 18).map fun i =>
    if marks.contains i then ({element := .C, isotope? := some 13} : AtomSpec) else .aliphatic .C
  ({atoms, bonds := axes ++ rings} : RawMolecule).withExplicitHydrogens

private def checkEnds (marks : List Nat) (wanted : List Ordering) : IO Unit := do
  let some x := RingMancudeConstitution.prepare? (triene marks) | throw (IO.userError "triene")
  let arms : List (Nat × Nat) := [(15,17),(6,8),(7,9),(10,12),(11,13),(14,16)]
  for (((a,b), order), endId) in (arms.zip wanted).zipIdx do
    let partner := if endId % 2 == 0 then endId + 1 else endId - 1
    for hist in [[endId], [partner,endId]] do
      unless x.rank? hist a b == some order do throw (IO.userError s!"priority at {endId}: {marks}")

#eval show IO Unit from do
  checkEnds [] (List.replicate 6 .eq)
  checkEnds [6,12,15] [.gt,.gt,.gt,.lt,.lt,.gt]

end AlkeneCircuitParity
