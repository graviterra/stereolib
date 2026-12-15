import TetraStereo.Combinatorics.UniversalBinaryIndexed
import TetraStereo.Combinatorics.UniversalBinaryShape
import TetraStereo.Combinatorics.UniversalBinaryEval

/-!
# Bit-gate accounting from indexed raw rows through real feasibility

Static wiring and constants are free. The public dimensions, atom labels,
and program are known before any bits are supplied. Only the wrapper
constructs canonical inputs from a mathematical list of constraints.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip

variable {α I : Type}

def attach (input : Meter (α → Fraction)) (f : Formula α) : Meter Bool :=
  let answer := check input.out f
  ⟨answer.out,input.steps + answer.steps⟩

def limit (B : ℕ) (f : Formula α) :=
  2000 * ((max B (literals f) + 2) * Work.formulaNodes f)^2

theorem gates_bound (B : ℕ) (f : Formula α) : gates B f ≤ limit B f := by
  let ρ : α → Fraction := fun _ => (⟨[],[],[]⟩ : Fraction).pad B
  have h (i : α) : (ρ i).width ≤ B := (Fraction.pad_width (x:=⟨[],[],[]⟩)
    (B:=B) (Nat.zero_le _)).le
  exact (check_steps ρ f).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (weight_le ρ f B h) _))

def loading (B m K : ℕ) := K * (m * (12*K.size + 2) + loadCost B m)

def total (B m K : ℕ) (f : Formula α) := loading B m K + gates B f

theorem total_bound (B m K : ℕ) (f : Formula α) :
    total B m K f ≤
      K * (m * (12*K.size + 2) + 10000*(m+1)*(B+1)*(B+1)) + limit B f :=
  Nat.add_le_add (Nat.mul_le_mul_left K (Nat.add_le_add_left
    (loadCost_bound B m) _)) (gates_bound B f)

theorem attach_spec (source : Meter (α → Fraction)) (t : α → ℚ) {B m K : ℕ}
    (eq : source.out = fun i => (Fraction.encode (t i)).pad B)
    (price : source.steps = loading B m K)
    (w : ∀ i, (Fraction.encode (t i)).width ≤ B) (f : Formula α) :
    ((attach source f).out = true ↔ f.Holds (fun i => (t i : ℝ))) ∧
    (attach source f).steps = total B m K f := by
  obtain ⟨a,b⟩ := padded_rational t w f
  simp only [attach,eq,a,price,b,total,and_self]

variable [DecidableEq I]

def circuit (B : ℕ) (ks : List (Constraint I)) (f : Formula (Name I))
    (rows : List Load.Indexed) := attach (bankIndexedRaw B ks rows) f

def answer (atoms : List I) (ks : List (Constraint I)) (B : ℕ)
    (cs : List (Constraint I)) :=
  circuit B ks (program atoms ks) (cs.map (Load.indexedRow B ks))

theorem answer_spec (atoms : List I) (full : ∀ i, i ∈ atoms)
    (ks cs : List (Constraint I)) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B : ℕ} (h : InputWidth B cs) :
    ((answer atoms ks B cs).out = true ↔ ∃ p, Realizes cs p) ∧
    (answer atoms ks B cs).steps = total B cs.length ks.length (program atoms ks) := by
  obtain ⟨s,c⟩ := bankIndexed_spec ks cs cover h
  have a := attach_spec (bankIndexed B ks cs) (pins cs) (m:=cs.length) (K:=ks.length)
    s c (pins_width h) (program atoms ks)
  exact ⟨a.1.trans (program_iff atoms ks cs full cover _ (fun _ => rfl)),a.2⟩

theorem all_graphs (atoms : List I) (full : ∀ i, i ∈ atoms)
    (cs : List (Constraint I)) {B : ℕ} (h : InputWidth B cs) :
    ((answer atoms (table atoms) B cs).out = true ↔ ∃ p, Realizes cs p) ∧
    (answer atoms (table atoms) B cs).steps =
      total B cs.length (atoms.length^2 + 2*atoms.length^3 + 5*atoms.length^4)
        (universal atoms) := by
  rw [← table_length]
  exact answer_spec atoms full _ _ (fun c _ => in_table atoms full c) h

assert_kernel_only total_bound
assert_kernel_only answer_spec
assert_kernel_only all_graphs
end TetraStereo.Combinatorics.Universal.Binary
