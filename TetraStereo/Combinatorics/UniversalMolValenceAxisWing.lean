import TetraStereo.Combinatorics.UniversalMolValenceAxisGeometry

/-!
# Recognizing an optional second carrier on the expanded graph

Keep the old two-arm case verbatim. For the one-arm case this policy
requires an uncharged nonaromatic N, a real single-bond arm, and no
tetrahedral mark on the N. Bounds and incidence are read on the
hydrogen-expanded graph. No assertion about charged species is used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
open HexagonStrip OneCenter Universal.Twist MolDirection
open MolQuery (PointMap Rows)

structure Wing (n : ℕ) where
  root : Fin n
  fst : Fin n
  snd : Option (Fin n)
  up : Option Bool

variable {n : ℕ}

def both (e : End n) : Wing n := ⟨e.root,e.fst,some e.snd,e.up⟩

variable (m : RawMolecule)

def Eligible (a : ℕ) : Prop :=
  ∃ z, m.atoms[a]? = some z ∧ z.element = .N ∧ z.charge = 0 ∧ z.aromatic = false ∧
    z.tetrahedral? = none

def eligible (a : ℕ) : Bool :=
  (m.atoms[a]?).any fun z =>
    z.element == .N && z.charge == 0 && !z.aromatic && z.tetrahedral?.isNone

theorem eligible_iff (a : ℕ) : eligible m a = true ↔ Eligible m a := by
  cases h : m.atoms[a]? <;> simp [eligible,Eligible,h,and_assoc]

def Single (a : ℕ) (xs : List Arm) (w : Wing m.atomCount) : Prop :=
  ∃ x : Arm, xs = [x] ∧ Eligible m a ∧ w.root.val = a ∧ w.fst.val = x.id ∧
    x.id ≠ a ∧ x.single = true ∧ w.snd = none ∧ w.up = x.mark

def single? (a : ℕ) : List Arm → Option (Wing m.atomCount)
  | [x] =>
    if h : eligible m a ∧ a < m.atomCount ∧ x.id < m.atomCount ∧ x.id ≠ a ∧ x.single then
      some ⟨⟨a,h.2.1⟩,⟨x.id,h.2.2.1⟩,none,x.mark⟩
    else none
  | _ => none

theorem single_iff (a : ℕ) (xs : List Arm) (w : Wing m.atomCount) :
    single? m a xs = some w ↔ Single m a xs w := by
  constructor
  · unfold single?
    split
    · next x =>
      split
      · next h =>
        intro e
        cases e
        exact ⟨x,rfl,(eligible_iff ..).mp h.1,rfl,rfl,h.2.2.2.1,h.2.2.2.2,rfl,rfl⟩
      · simp
    · simp
  rcases w with ⟨⟨a',ha⟩,⟨i,hi⟩,s,t⟩
  rintro ⟨x,rfl,q,rfl,rfl,ne,k,rfl,rfl⟩
  simp [single?,ha,hi,ne,k,(eligible_iff ..).mpr q]

def IsWing (a : ℕ) (xs : List Arm) (w : Wing m.atomCount) : Prop :=
  (∃ e : End m.atomCount, e.Valid a xs ∧ both e = w) ∨ Single m a xs w

def wing? (a : ℕ) (xs : List Arm) : Option (Wing m.atomCount) :=
  match end? m.atomCount a xs with
  | some e => some (both e)
  | none => single? m a xs

theorem wing_iff (a : ℕ) (xs : List Arm) (w : Wing m.atomCount) :
    wing? m a xs = some w ↔ IsWing m a xs w := by
  cases h : end? m.atomCount a xs with
  | none => simp [wing?,h,IsWing,← end_iff,single_iff]
  | some e =>
    have bad : ¬ Single m a xs w := by
      obtain ⟨x,y,rfl,_⟩ := (end_iff ..).mp h
      simp [Single]
    simp [wing?,h,IsWing,← end_iff,bad]

theorem wing_old {a : ℕ} {xs : List Arm} {e : End m.atomCount} (h : e.Valid a xs) :
    wing? m a xs = some (both e) := (wing_iff ..).mpr (.inl ⟨e,h,rfl⟩)

assert_kernel_only eligible_iff
assert_kernel_only single_iff
assert_kernel_only wing_iff
assert_kernel_only wing_old

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
