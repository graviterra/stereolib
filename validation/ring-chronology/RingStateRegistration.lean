import Mathlib.Algebra.Group.Action.Basic

/-! Fix a constitution, a local stereo record and an unnumbered embedding.
A registration g places the local record on the embedded graph. The same atom
map must preserve the embedding and take the placed record to its mate. -/
namespace RingStateRegistration

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

def equivalent (e : X) (l : Y) (g h : G) : Prop :=
  ∃ b : G, b • e = e ∧ b • (g • l) = h • l

theorem doubleCoset (e : X) (l : Y) (g h : G) :
    equivalent e l g h ↔
    ∃ b a : G, b • e = e ∧ a • l = l ∧ h = b * g * a := by
  constructor
  · rintro ⟨b, hb, hl⟩
    refine ⟨b, (b*g)⁻¹*h, hb, ?_, ?_⟩
    · rw [mul_smul, ← hl, ← mul_smul b g l, inv_smul_smul]
    · simp [← mul_assoc]
  · rintro ⟨b, a, hb, ha, rfl⟩
    exact ⟨b, hb, by simp [mul_smul, ha]⟩

/-- For a single cycle the only remaining choice is orientation. Reversing
either the decorated graph or the spatial knot identifies the registrations. -/
def cycleEquiv (graphReverses knotReverses x y : Bool) : Prop :=
  x = y ∨ graphReverses = true ∨ knotReverses = true

theorem twoClasses_iff (g k : Bool) :
    ¬cycleEquiv g k false true ↔ g = false ∧ k = false := by
  cases g <;> cases k <;> simp [cycleEquiv]

/-! Finite census after the spatial symmetry groups have been determined.
State 0 is the unlink, 1 the properly asymmetric positive branch, 2 the
original negative hand, and 3 its reflected bare graph. -/

def rev (w : Fin 16) : Fin 16 :=
  ⟨8*(w.val%2) + 4*((w.val/2)%2) + 2*((w.val/4)%2) + w.val/8, by omega⟩

def comp (w : Fin 16) : Fin 16 := ⟨15-w.val, by omega⟩

def stateKey (s : Fin 4) (w : Fin 16) := (s, if s=1 then w else if w.val < (rev w).val then w else rev w)

def mirrorKey (s : Fin 4) (w : Fin 16) :=
  stateKey (if s=2 then 3 else if s=3 then 2 else s)
           (if s=1 then rev (comp w) else comp w)

def rows (states : List (Fin 4)) := (states.flatMap (fun s =>
  (List.finRange 16).map (fun w => stateKey s w))).eraseDups

theorem originalCount : (rows [0,1,2]).length = 36 := by decide
theorem withMirrorsCount : (rows [0,1,2,3]).length = 46 := by decide
theorem sixSelfMirror : ((rows [0,1,2,3]).filter
   (fun (s,w) => stateKey s w == mirrorKey s w)).length = 6 := by decide
theorem mirrorInvolution : ∀ s w, let (t,u) := mirrorKey s w
    mirrorKey t u = stateKey s w := by decide

end RingStateRegistration
