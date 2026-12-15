import TetraStereo.Combinatorics.UniversalBinaryOnline
import TetraStereo.Combinatorics.UniversalBinaryObserve

/-!
# One exact drawing, determined before its coordinates are queried

The point is canonical relative to the formula, labels, and order.
The margin is a device for selecting a point and has no physical units.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip

open Select
variable {I Q : Type} [DecidableEq I] [DecidableEq Q]

def parameters (cs : List (Constraint I)) (i : Pin I) : ℝ := data cs i

def chosen (atoms : List I) (ks cs : List (Constraint I)) :=
  fiber (select (coordinates atoms) (frame atoms ks)) (parameters cs)

noncomputable def drawing (z : Option (Coord I) → ℝ) : I → V :=
  decode fun i => z (some i)

theorem drawing_iff (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks) (x : Coord I → ℝ) :
    x ∈ fiber (frame atoms ks) (parameters cs) ↔ Realizes cs (decode x) :=
  frame_iff atoms ks cs full cover (Sum.elim x (parameters cs)) (fun _ => rfl)

theorem chosen_realizes (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    {z : Option (Coord I) → ℝ} (hz : z ∈ chosen atoms ks cs) :
    Realizes cs (drawing z) :=
  (drawing_iff atoms ks cs full cover _).mp (selected (covers_coordinates _ full) hz)

theorem one_drawing (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks) :
    (∃ p, Realizes cs p) ↔ ∃! z, z ∈ chosen atoms ks cs := by
  rw [chosen,← select_iff _ (covers_coordinates _ full)]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨encode p,(drawing_iff atoms ks cs full cover _).mpr (by rwa [decode_encode])⟩
  rintro ⟨x,h⟩
  exact ⟨_,(drawing_iff atoms ks cs full cover x).mp h⟩

abbrev ProbeName (I Q : Type) := Aux (Coord I) (Pin I ⊕ Q)

def inspect (atoms : List I) (ks : List (Constraint I)) (g : Formula (Coord I ⊕ Q)) :=
  observe (coordinates atoms) (frame atoms ks) g

def distributor (B : ℕ) (source : Meter (Name I → Fraction)) (q : Q → Fraction) :
    Meter (ProbeName I Q → Fraction) :=
  ⟨Sum.elim (fun _ => Load.literal B 0) (Sum.elim (fun i => source.out (.inr i)) q),
    source.steps⟩

def probeInput (cs : List (Constraint I)) (q : Q → ℚ) : ProbeName I Q → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (data cs) q)

def askRaw (B : ℕ) (ks : List (Constraint I)) (rows : List Load.Indexed)
    (g : Formula (ProbeName I Q)) (q : Q → Fraction) :=
  attach (distributor B (bankIndexedRaw B ks rows) q) g

def ask (atoms : List I) (ks : List (Constraint I)) (B : ℕ) (cs : List (Constraint I))
    (g : Formula (Coord I ⊕ Q)) (q : Q → ℚ) :=
  askRaw B ks (cs.map (Load.indexedRow B ks)) (inspect atoms ks g)
    (fun i => (Fraction.encode (q i)).pad B)

theorem ask_spec (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B : ℕ} (h : InputWidth B cs) (g : Formula (Coord I ⊕ Q)) (q : Q → ℚ)
    (fit : ∀ i, (Fraction.encode (q i)).width ≤ B) :
    ((ask atoms ks B cs g q).out = true ↔
      ∃ z ∈ chosen atoms ks cs, (fun i => z (some i)) ∈ fiber g (fun i => q i)) ∧
    (ask atoms ks B cs g q).steps = total B cs.length ks.length (inspect atoms ks g) := by
  obtain ⟨s,c⟩ := bankIndexed_spec ks cs cover h
  let src := distributor B (bankIndexed B ks cs) (fun i => (Fraction.encode (q i)).pad B)
  have wire : src.out = fun i => (Fraction.encode (probeInput cs q i)).pad B := by
    funext i
    rcases i with i|k|j
    · rfl
    · exact congrFun s (.inr k)
    rfl
  have w (i : ProbeName I Q) : (Fraction.encode (probeInput cs q i)).width ≤ B := by
    rcases i with _|k|j
    · exact one_bit h.1
    · exact pins_width h (.inr k)
    exact fit j
  have a := attach_spec src _ (m:=cs.length) (K:=ks.length) wire c w (inspect atoms ks g)
  exact ⟨a.1.trans (observe_iff _ (covers_coordinates _ full) _ g _ (parameters cs)
    (fun i => q i) (fun _ => rfl) (fun _ => rfl)),a.2⟩

assert_kernel_only one_drawing
assert_kernel_only chosen_realizes
assert_kernel_only ask_spec
end TetraStereo.Combinatorics.Universal.Binary
