import Init

/-!
Counting tetrahedral configurations on the three-cycle diether graph.
The graph analysis and molecular coordinate witnesses are checked separately.
The four bits are CIP descriptors, in order along the two inter-ring bridges.
Any automorphism either fixes their positions or reads the four in reverse.
The signed three-ring number is unchanged by that choice of end.
-/
namespace SaturatedDietherCount

def rev (x : Fin 16) : Nat :=
  8 * (x.val % 2) + 4 * ((x.val / 2) % 2) +
  2 * ((x.val / 4) % 2) + x.val / 8

def localClass (x : Fin 16) : Nat := min x.val (rev x)

theorem sameLocalClass : ∀ x y : Fin 16,
    localClass x = localClass y ↔ x = y ∨ x.val = rev y := by decide

def localClasses := ((List.finRange 16).map localClass).eraseDups

theorem tenClasses : localClasses.length = 10 := by decide

/-- Distinct invariant values (e.g. −1, 0, +1) can be indexed by Fin 3. -/
def keys := ((List.finRange 3).flatMap (fun s =>
  (List.finRange 16).map (fun x => (s, localClass x)))).eraseDups

theorem thirtyDistinguished : keys.length = 30 := by decide

/-- Reflection exchanges R and S at each carbon, whereas the triple-link
number stays fixed. Eight local classes necessarily differ from their mirror.
The other two classes alone do not establish achirality. -/
def flip (x : Fin 16) : Fin 16 := ⟨15-x.val, by omega⟩

def locallyChiral := (((List.finRange 16).filter
    (fun x => localClass x != localClass (flip x))).map localClass).eraseDups

theorem eightLocallyChiral : locallyChiral.length = 8 := by decide

theorem twentyFourSeparatedFromMirror : ((List.finRange 3).flatMap
    (fun s => locallyChiral.map (fun h => (s,h)))).eraseDups.length = 24 := by decide

/-- If the entire molecule may additionally be reflected, take the minimum
over the ordinary local class and its complement. -/
def upToMirror (x : Fin 16) := min (localClass x) (localClass (flip x))

theorem eighteenUpToMirror : ((List.finRange 3).flatMap (fun s =>
    (List.finRange 16).map (fun x => (s, upToMirror x)))).eraseDups.length = 18 := by decide

/-- This implication only needs the two stated invariant properties of the
chemical equivalence in question. The converse need not hold. -/
theorem separatingWitnesses {G : Type} (equiv : G → G → Prop)
    (sign : G → Fin 3) (hand : G → Fin 16)
    (invariant : ∀ a b, equiv a b → sign a = sign b)
    (action : ∀ a b, equiv a b → hand a = hand b ∨ (hand a).val = rev (hand b))
    (a b : G) (different : (sign a, localClass (hand a)) ≠ (sign b, localClass (hand b))) :
    ¬ equiv a b := by
  intro h
  exact different (Prod.ext (invariant a b h) ((sameLocalClass _ _).mpr (action a b h)))

end SaturatedDietherCount
