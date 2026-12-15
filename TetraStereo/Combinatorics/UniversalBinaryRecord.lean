import TetraStereo.Combinatorics.UniversalBinaryCuts
import TetraStereo.Combinatorics.UniversalChoiceProgram
import TetraStereo.Combinatorics.UniversalChoiceMeter
import TetraStereo.Combinatorics.UniversalJoin

/-!
# A finite algebraic record for the very same point

The Boolean query interface does not depend on extracting this record.
The separate record producer uses the existing arithmetic RAM model.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip

open Select
variable {X P I : Type}

def specialize (p : P → ℚ) (f : Formula (Aux X P)) : Formula (Option X) :=
  (Join.substF (Sum.elim (fun i => .var (.inl i)) (fun j => .rat (p j))) f).rename
    (Sum.elim id (fun _ => none))

theorem specialize_iff (p : P → ℚ) (f : Formula (Aux X P)) (z : Option X → ℝ) :
    (specialize p f).Holds z ↔ z ∈ fiber f (fun i => p i) := by
  rw [specialize,Formula.holds_rename,Join.holds_substF]
  have e : (fun i => Expr.eval (z ∘ Sum.elim id (fun _ : P => none))
        (Sum.elim (fun i => .var (.inl i)) (fun j => .rat (p j)) i)) =
      Sum.elim z (fun i => (p i : ℝ)) := by funext i; cases i <;> rfl
  rw [e]; rfl

variable [DecidableEq I]

def request (atoms : List I) (ks cs : List (Constraint I)) :=
  specialize (data cs) (select (coordinates atoms) (frame atoms ks))

def record (atoms : List I) (ks cs : List (Constraint I)) :=
  Choice.produceM (order (coordinates atoms)) (request atoms ks cs)

theorem record_price (atoms : List I) (ks cs : List (Constraint I)) :
    (record atoms ks cs).steps =
    Choice.produceCost (order (coordinates atoms)) (request atoms ks cs) :=
  Choice.produceM_steps ..

theorem record_iff (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks) :
    (∃ p, Realizes cs p) ↔ ∃ r, (record atoms ks cs).out = some r ∧
      (∃! z, Choice.States r z) ∧
      ∀ z, Choice.States r z → z ∈ chosen atoms ks cs ∧ ∀ i, IsAlgebraic ℚ (z i) := by
  have a : (∃ p, Realizes cs p) ↔ (request atoms ks cs).Sat := by
    constructor
    · intro h
      obtain ⟨z,hz,_⟩ := (one_drawing atoms ks cs full cover).mp h
      exact ⟨z,(specialize_iff ..).mpr hz⟩
    rintro ⟨z,hz⟩
    exact ⟨_,chosen_realizes atoms ks cs full cover ((specialize_iff ..).mp hz)⟩
  rw [a,Choice.extract_exact (order_full _ (covers_coordinates _ full))]
  simp only [record,Choice.produceM_out,Choice.extract,request,specialize_iff]
  rfl

theorem joint_result (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B : ℕ} (h : InputWidth B cs) :
    (answer atoms ks B cs).out = true ↔
      ∃ r z, (record atoms ks cs).out = some r ∧ Choice.States r z ∧
        Realizes cs (drawing z) ∧ (∀ i, IsAlgebraic ℚ (z i)) ∧
        answers atoms ks cs B (drawing z) ∧
        ∀ (Q : Type) [DecidableEq Q] (g : Formula (Coord I ⊕ Q)) (t : Q → ℚ) (C : ℕ),
          B ≤ C → (∀ i, (Fraction.encode (t i)).width ≤ C) →
          ((ask atoms ks C cs g t).out = true ↔
            (fun i => z (some i)) ∈ fiber g (fun i => t i)) ∧
          (ask atoms ks C cs g t).steps = total C cs.length ks.length (inspect atoms ks g) := by
  rw [(answer_spec atoms full ks cs cover h).1]
  constructor
  · intro fe
    obtain ⟨r,out,⟨z,hz,_⟩,hr⟩ := (record_iff atoms ks cs full cover).mp fe
    obtain ⟨pick,alg⟩ := hr z hz
    exact ⟨r,z,out,hz,chosen_realizes atoms ks cs full cover pick,alg,
      fun i t => (below_spec full cover pick (h.mono (le_max_left ..)) i t (le_max_right ..)).1,
      fun _ _ g t _ big fit => fixed_answer full cover pick (h.mono big) g t fit⟩
  rintro ⟨_,_,_,_,yes,_⟩
  exact ⟨_,yes⟩

assert_kernel_only record_price
assert_kernel_only record_iff
assert_kernel_only joint_result
end TetraStereo.Combinatorics.Universal.Binary
