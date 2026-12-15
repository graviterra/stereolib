import TetraStereo.Combinatorics.UniversalBinaryShapeFraction
import TetraStereo.Combinatorics.UniversalBinaryEvalCore

/-!
# One exact gate count for every assignment of a public bit width

Here the formula, including every rational literal, is fixed. Variable
inputs can be replaced arbitrarily without changing the gate count as
long as their three channel lengths agree. Uniform padding makes this
common count computable before receiving any payload. This concerns the
Boolean circuit semantics alone and gives no timing claim for a host.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime

variable {α : Type}

theorem eval_same (ρ σ : α → Fraction) (h : ∀ i, (ρ i).shape = (σ i).shape)
    (e : Expr α) : (eval ρ e).out.shape = (eval σ e).out.shape ∧
    (eval ρ e).steps = (eval σ e).steps := by
  induction e with
  | var i => exact ⟨h i, rfl⟩
  | rat q => exact ⟨rfl, rfl⟩
  | add a b u v =>
    obtain ⟨s, t⟩ := Fraction.plus_same u.1 v.1
    exact ⟨s, congrArg₂ Nat.add (congrArg₂ Nat.add u.2 v.2) t⟩
  | sub a b u v =>
    obtain ⟨s, t⟩ := Fraction.minus_same u.1 v.1
    exact ⟨s, congrArg₂ Nat.add (congrArg₂ Nat.add u.2 v.2) t⟩
  | mul a b u v =>
    obtain ⟨s, t⟩ := Fraction.times_same u.1 v.1
    exact ⟨s, congrArg₂ Nat.add (congrArg₂ Nat.add u.2 v.2) t⟩

theorem check_same (ρ σ : α → Fraction) (h : ∀ i, (ρ i).shape = (σ i).shape)
    (f : Formula α) : (check ρ f).steps = (check σ f).steps := by
  induction f with
  | top | bot => rfl
  | lt a b | le a b | eq a b =>
    obtain ⟨u, p⟩ := eval_same ρ σ h a
    obtain ⟨v, q⟩ := eval_same ρ σ h b
    simp only [check, feed, p, q, Fraction.lt_same u v,
      Fraction.le_same u v, Fraction.eq_same u v]
  | and _ _ u v | or _ _ u v =>
    simp only [check, Meter.and, Meter.or, Meter.both, u, v]
  | not _ u => simp only [check, Meter.localOp, u]

theorem padded_same (ρ σ : α → Fraction) {B : ℕ}
    (h : ∀ i, (ρ i).width ≤ B) (k : ∀ i, (σ i).width ≤ B) (f : Formula α) :
    (check (fun i => (ρ i).pad B) f).steps =
    (check (fun i => (σ i).pad B) f).steps :=
  check_same _ _ (fun i => (Fraction.pad_shape (h i)).trans
    (Fraction.pad_shape (k i)).symm) f

/-- Only the dimensions of these mock input ports are used. They
represent no number and their Boolean answer is discarded. -/
def gates (B : ℕ) (f : Formula α) : ℕ :=
  (check (fun _ => (⟨[],[],[]⟩ : Fraction).pad B) f).steps

theorem padded_steps (ρ : α → Fraction) {B : ℕ} (h : ∀ i, (ρ i).width ≤ B)
    (f : Formula α) : (check (fun i => (ρ i).pad B) f).steps = gates B f :=
  padded_same ρ (fun _ => ⟨[],[],[]⟩) h (fun _ => Nat.zero_le _) f

theorem padded_out (ρ : α → Fraction) (v : ∀ i, (ρ i).Valid)
    (B : ℕ) (f : Formula α) :
    (check (fun i => (ρ i).pad B) f).out = (check ρ f).out := by
  rw [check_eq ρ v, check_eq _ (fun i => (Fraction.pad_valid _ B).mpr (v i))]
  simp only [Fraction.pad_read]

theorem padded_spec (ρ : α → Fraction) (v : ∀ i, (ρ i).Valid) {B : ℕ}
    (h : ∀ i, (ρ i).width ≤ B) (f : Formula α) :
    ((check (fun i => (ρ i).pad B) f).out = true ↔
      f.Holds (fun i => ((ρ i).read : ℝ))) ∧
    (check (fun i => (ρ i).pad B) f).steps = gates B f :=
  ⟨by rw [padded_out ρ v, check_iff ρ v], padded_steps ρ h f⟩

theorem padded_rational (q : α → ℚ) {B : ℕ}
    (h : ∀ i, (Fraction.encode (q i)).width ≤ B) (f : Formula α) :
    ((check (fun i => (Fraction.encode (q i)).pad B) f).out = true ↔
      f.Holds (fun i => (q i : ℝ))) ∧
    (check (fun i => (Fraction.encode (q i)).pad B) f).steps = gates B f := by
  simpa only [(Fraction.encode_spec _).2] using
    padded_spec (fun i => Fraction.encode (q i)) (fun i => (Fraction.encode_spec _).1) h f

assert_kernel_only eval_same
assert_kernel_only check_same
assert_kernel_only padded_same
assert_kernel_only padded_steps
assert_kernel_only padded_out
assert_kernel_only padded_spec
assert_kernel_only padded_rational

end TetraStereo.Combinatorics.Universal.Binary
