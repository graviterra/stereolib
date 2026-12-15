import TetraStereo.Combinatorics.UniversalGuardTurn
import TetraStereo.Combinatorics.UniversalBinaryOnline

/-! # A fixed bit circuit for a continuum of length queries

Pins 0 and 1 are the endpoints and pin 2 is the reciprocal tilt.
The domain promises below are separate from gate evaluation.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Binary

theorem sides {n : ℕ} {r : ℝ} (hn : 20 ≤ n) (hr : r ∈ interval n) :
    (r^2+2*tilt n*r < 1 ↔ r < exception n) ∧
    (1 < r^2+2*tilt n*r ↔ exception n < r) := by
  have mem : exception n ∈ interval n := ⟨(interior hn).1.le,(interior hn).2.le⟩
  have gt : 0 < r + exception n + 2*tilt n := by
    linarith [(interval_bounds hn hr).1,(interval_bounds hn mem).1,(tilt_bounds hn).1]
  have id : r^2 + 2*tilt n*r - 1 =
      (r-exception n)*(r + exception n + 2*tilt n) := by
    linarith only [(exception_iff hn mem).mpr rfl]
  rw [← sub_neg,← sub_pos (b:=1),id]
  simp [mul_neg_iff,gt,gt.not_gt,sub_neg,sub_pos]

theorem across : ∀ᶠ n : ℕ in atTop, ∀ l h : ℝ, l ≤ h → l ∈ interval n → h ∈ interval n →
    ((∀ r ∈ Set.Icc l h, Design.possible (code n) (fun _ => r) ()) ↔
      h^2 + 2*tilt n*h < 1 ∨ 1 < l^2 + 2*tilt n*l) := by
  filter_upwards [eventually_ge_atTop 20,compiled] with n hn f l h _ hl hh
  have sub (r : ℝ) (hr : r ∈ Set.Icc l h) : r ∈ interval n :=
    ⟨hl.1.trans hr.1,hr.2.trans hh.2⟩
  rw [(sides hn hh).1,(sides hn hl).2]
  constructor
  · intro all
    by_contra! e
    exact (f _ (sub _ ⟨e.2,e.1⟩)).mp (all _ ⟨e.2,e.1⟩) rfl
  intro e r hr
  apply (f _ (sub _ hr)).mpr
  exact e.elim (fun a => (hr.2.trans_lt a).ne) (fun a => (a.trans_le hr.1).ne')

def endpoint (i : Fin 3) : Expr (Fin 3) :=
  Expr.var i * Expr.var i + 2 * Expr.var 2 * Expr.var i

def query : Formula (Fin 3) := .or (.lt (endpoint 1) 1) (.lt 1 (endpoint 0))

def online (q : Fin 3 → ℚ) (B : ℕ) :=
  Binary.check (fun i => (Fraction.encode (q i)).pad B) query

theorem time (q : Fin 3 → ℚ) {B : ℕ} (w : ∀ i, (Fraction.encode (q i)).width ≤ B) :
    (online q B).steps = gates B query ∧ (online q B).steps ≤ limit B query := by
  have e := (padded_rational q w query).2
  exact ⟨e,e.trans_le (gates_bound B query)⟩

theorem online_iff : ∀ᶠ n : ℕ in atTop, ∀ (q : Fin 3 → ℚ) (B : ℕ),
    (∀ i, (Fraction.encode (q i)).width ≤ B) → (q 2 : ℝ) = tilt n →
    (q 0 : ℝ) ≤ q 1 → (q 0 : ℝ) ∈ interval n → (q 1 : ℝ) ∈ interval n →
    ((online q B).out = true ↔ ∀ r ∈ Set.Icc (q 0 : ℝ) (q 1 : ℝ),
      Design.possible (code n) (fun _ => r) ()) := by
  filter_upwards [across] with n f q B w e le hl hh
  rw [online,(padded_rational q w query).1,f _ _ le hl hh]
  simp [query,endpoint,sq,e]

assert_kernel_only sides
assert_kernel_only across
assert_kernel_only time
assert_kernel_only online_iff
end TetraStereo.Combinatorics.Universal.Guard.Bridge
