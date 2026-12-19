import TetraStereo.Combinatorics.UniversalMolValenceFrameCone
import TetraStereo.OneCenter.SmilesTetrahedral

/-!
# Written parity with physical and virtual positions

Use the hydrogen-expanded graph. Four written neighbours keep the original
four-point sign. Three written neighbours can instead use one virtual
position on a configured N, O, P, As, S, Se, Sb, Te or Bi, in the order
used by `RawMolecule.ligandsWithLonePair`. This is a structural admission
test, not a determination of valence, charge suitability or stability.

One row per marked site suffices. Only real indices occur in those rows.
All simultaneous observations use the same real atom positions.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
open OneCenter HexagonStrip
open MolFrame (mark sense Agrees frame volume)

variable (m : RawMolecule)

def eligible (i : Fin m.atomCount) : Bool :=
  match m.atomAt? i with
  | some s => RawMolecule.centreElementUsesLonePair s.element
  | none => false

theorem ligand_order {i : Fin m.atomCount} {a b c : ℕ}
    (row : m.writtenNeighbors i.val = [a,b,c]) (ok : eligible m i = true) :
    m.ligandsWithLonePair i =
      if m.hydrogenHasPreceding i then [a,m.atomCount,b,c] else [m.atomCount,a,b,c] := by
  unfold eligible at ok
  cases e : m.atomAt? i with
  | none => simp [e] at ok
  | some s =>
    simp only [e] at ok
    simp [RawMolecule.ligandsWithLonePair,row,e,ok]

def Supported : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t →
    (m.writtenNeighbors i.val).length = 4 ∨
      ((m.writtenNeighbors i.val).length = 3 ∧ eligible m i = true)

def Holds (p : Fin m.atomCount → V) : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t →
    (∃ a b c d : Fin m.atomCount, m.writtenNeighbors i.val = [a.val,b.val,c.val,d.val] ∧
      Agrees t (frame (p a) (p b) (p c) (p d))) ∨
    ∃ a b c : Fin m.atomCount, m.writtenNeighbors i.val = [a.val,b.val,c.val] ∧
      eligible m i = true ∧ Pyramid (m.hydrogenHasPreceding i) t (p i) (p a) (p b) (p c)

variable {m}

def hand {n : ℕ} (incoming : Bool) (i a b c : Fin n) (s : Sense) : Constraint (Fin n) :=
  if incoming then .hand i a b c s else .hand i b a c s

theorem hand_iff {n : ℕ} (p : Fin n → V) (incoming : Bool) (i a b c : Fin n)
    (t : TetrahedralInputParity) :
    (hand incoming i a b c (sense t)).Holds p ↔ Pyramid incoming t (p i) (p a) (p b) (p c) := by
  rw [pyramid_iff]
  cases incoming <;> rfl

variable (m)
abbrev Row := Constraint (Fin m.atomCount)

def row? (i : Fin m.atomCount) (s : Sense) : List ℕ → Option (List (Row m))
  | [a,b,c,d] =>
    if h : a < m.atomCount ∧ b < m.atomCount ∧ c < m.atomCount ∧ d < m.atomCount then
      some [.hand ⟨d,h.2.2.2⟩ ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨c,h.2.2.1⟩ s]
    else none
  | [a,b,c] =>
    if h : a < m.atomCount ∧ b < m.atomCount ∧ c < m.atomCount ∧ eligible m i then
      some [hand (m.hydrogenHasPreceding i) i ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨c,h.2.2.1⟩ s]
    else none
  | _ => none

def atSite (i : Fin m.atomCount) : Option (List (Row m)) :=
  match mark m i with
  | none => some []
  | some t => row? m i (sense t) (m.writtenNeighbors i)

def gather : List (Fin m.atomCount) → Option (List (Row m))
  | [] => some []
  | i::is => do
    let r ← atSite m i
    let t ← gather is
    return r ++ t

def compile? := gather m (List.finRange m.atomCount)

variable (P : Row m → Prop)

private def Every (out : Option (List (Row m))) := ∃ cs, out = some cs ∧ ∀ c ∈ cs, P c

private theorem every_gather (is : List (Fin m.atomCount)) :
    Every m P (gather m is) ↔ ∀ i ∈ is, Every m P (atSite m i) := by
  induction is with
  | nil => simp [Every,gather]
  | cons i is ih =>
    rw [List.forall_mem_cons,← ih,gather]
    cases atSite m i <;> cases gather m is <;> simp [Every,or_imp,forall_and]

private theorem every_row (i : Fin m.atomCount) (s : Sense) (l : List ℕ) :
    Every m P (row? m i s l) ↔
      (∃ a b c d : Fin m.atomCount, l = [a.val,b.val,c.val,d.val] ∧ P (.hand d a b c s)) ∨
      ∃ a b c : Fin m.atomCount, l = [a.val,b.val,c.val] ∧ eligible m i = true ∧
        P (hand (m.hydrogenHasPreceding i) i a b c s) := by
  constructor
  · unfold row?
    split
    · next a b c d =>
      split
      · next h =>
        intro good
        refine Or.inl ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,⟨c,h.2.2.1⟩,⟨d,h.2.2.2⟩,rfl,?_⟩
        simpa [Every] using good
      · simp [Every]
    · next a b c =>
      split
      · next h =>
        intro good
        refine Or.inr ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,⟨c,h.2.2.1⟩,rfl,h.2.2.2,?_⟩
        simpa [Every] using good
      · simp [Every]
    · simp [Every]
  rintro (⟨a,b,c,d,rfl,good⟩|⟨a,b,c,rfl,e,good⟩)
  · simpa [Every,row?,a.isLt,b.isLt,c.isLt,d.isLt] using good
  · simpa [Every,row?,a.isLt,b.isLt,c.isLt,e] using good

theorem compile_spec :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, P c) ↔
    ∀ (i : Fin m.atomCount) t, mark m i = some t →
      (∃ a b c d : Fin m.atomCount, m.writtenNeighbors i = [a.val,b.val,c.val,d.val] ∧
        P (.hand d a b c (sense t))) ∨
      ∃ a b c : Fin m.atomCount, m.writtenNeighbors i = [a.val,b.val,c.val] ∧
        eligible m i = true ∧ P (hand (m.hydrogenHasPreceding i) i a b c (sense t)) := by
  change Every m P (gather m _) ↔ _
  rw [every_gather]
  apply forall_congr'
  intro i
  simp only [List.mem_finRange,true_implies,atSite]
  cases mark m i with
  | none => simp [Every]
  | some t => simp [every_row]

theorem compile_iff (p : Fin m.atomCount → V) :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, c.Holds p) ↔ Holds m p := by
  have sign (t : TetrahedralInputParity) (a b c d : V) :
      (sense t).accepts (det (a-d) (b-d) (c-d)) ↔ Agrees t (frame a b c d) := by
    cases t <;> simp [MolFrame.sense,Sense.accepts,Agrees,volume]
  rw [compile_spec]
  simp only [hand_iff]
  simp only [Holds,Constraint.Holds,sign]

theorem supported_iff (exact : m.WrittenNeighborExact) :
    (compile? m).isSome = true ↔ Supported m := by
  have ok : (compile? m).isSome = true ↔ ∃ cs, compile? m = some cs ∧ ∀ _ ∈ cs, True := by
    cases compile? m <;> simp
  rw [ok,compile_spec]
  constructor
  · intro h i t ht
    rcases h i t ht with ⟨a,b,c,d,row,_⟩|⟨a,b,c,row,e,_⟩
    · exact Or.inl (by rw [row]; rfl)
    · exact Or.inr ⟨by rw [row]; rfl,e⟩
  intro h i t ht
  have len := h i t ht
  have bound := (RawMolecule.WrittenNeighborExact.at m exact i).2.1
  generalize m.writtenNeighbors i.val = l at len bound ⊢
  match l with
  | [a,b,c,d] =>
    exact Or.inl ⟨⟨a,bound a (by simp)⟩,⟨b,bound b (by simp)⟩,
      ⟨c,bound c (by simp)⟩,⟨d,bound d (by simp)⟩,rfl,trivial⟩
  | [a,b,c] =>
    exact Or.inr ⟨⟨a,bound a (by simp)⟩,⟨b,bound b (by simp)⟩,
      ⟨c,bound c (by simp)⟩,rfl,by simpa using len,trivial⟩
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp at len

theorem admits_four (h : MolFrame.Supported m) : Supported m :=
  fun i t ht => Or.inl (h i t ht)

theorem conservative (h : MolFrame.Supported m) (p : Fin m.atomCount → V) :
    Holds m p ↔ MolFrame.Holds m p := by
  constructor
  · intro ok i t ht
    rcases ok i t ht with real|⟨a,b,c,row,_⟩
    · exact real
    have len := h i t ht
    simp [row] at len
  exact fun ok i t ht => Or.inl (ok i t ht)

assert_kernel_only ligand_order
assert_kernel_only hand_iff
assert_kernel_only compile_spec
assert_kernel_only compile_iff
assert_kernel_only supported_iff
assert_kernel_only admits_four
assert_kernel_only conservative
end TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
