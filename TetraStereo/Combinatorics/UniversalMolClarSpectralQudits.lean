import TetraStereo.Combinatorics.UniversalMolClarSpectralAttainment

/-! # Families of tensor-product tests in arbitrary local dimensions

The local levels may vary from site to site. The symmetry class
at a site is real symmetric or purely imaginary skew-symmetric,
with Hermiticity in both cases.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k r s : ℕ}

abbrev ArrayOp (G : J → Type*) := Matrix (∀ j, G j) (∀ j, G j) ℂ

def levels (G : J → Type*) (F : Finset J → Prop) (O : ArrayOp G) :=
  ∃ S, F S ∧ ∃ M : ∀ j, Obs (G j), (∀ j, Ranks.Local (j ∈ S) (M j)) ∧
    O = Matrix.of (Ranks.product M)

def prices (G : J → Type*) (t : ℕ) (O : ArrayOp G) :=
  ∃ p : J → ℕ, ∑ j, p j ≤ t ∧ ∃ M : ∀ j, Obs (G j), (∀ j, Ranks.AllowedAt (p j) (M j)) ∧
    O = Matrix.of (Ranks.product M)

section Bridge
variable {G : J → Type*} [∀ j, Fintype (G j)] {i n : ℕ}
  {P : ArrayOp G → Prop} {Q : ∀ {i}, Ens (∀ j, G j) i → Prop}

theorem measures_levels (F : Finset J → Prop) (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n) :
    Measures (levels G F) (density A) (density B) ↔ Ranks.Agrees F A B := by
  constructor
  · intro e S h M m
    rw [read_trace,read_trace]
    exact e _ ⟨S,h,M,m,rfl⟩
  rintro e _ ⟨S,h,M,m,rfl⟩
  rw [← read_trace,← read_trace]
  exact e S h M m

theorem measures_prices (t : ℕ) (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n) :
    Measures (prices G t) (density A) (density B) ↔ Ranks.Affordable t A B := by
  constructor
  · intro e p h M m
    rw [read_trace,read_trace]
    exact e _ ⟨p,h,M,m,rfl⟩
  rintro e _ ⟨p,h,M,m,rfl⟩
  rw [← read_trace,← read_trace]
  exact e p h M m

theorem levels_iff (F : Finset J → Prop)
    (e : ∀ {i} (A : Ens (∀ j, G j) i), P (density A) ↔ Q A) :
    Complete (levels G F) P ↔ Ranks.LevelTests G F Q :=
  determines_iff e (measures_levels F)

theorem prices_iff (t : ℕ) (e : ∀ {i} (A : Ens (∀ j, G j) i), P (density A) ↔ Q A) :
    Complete (prices G t) P ↔ Ranks.PriceTests G t Q :=
  determines_iff e (measures_prices t)
end Bridge

variable (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]

theorem two_budget_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (F : Finset (Fin k) → Prop) :
    Complete (levels G F) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      ∀ S, S.card ≤ Ranks.width k r s → F S :=
  (levels_iff _ (fun A => (budget_iff A r s).symm)).trans (Ranks.two_budget_levels G hk hr hs F)

theorem real_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    Complete (levels G F) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      ∀ S, S.card ≤ Ranks.realWidth k r → F S :=
  (levels_iff _ (fun A => (real_budget_iff A r).symm)).trans (Ranks.exact_real_levels G hk hr F)

theorem complex_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    Complete (levels G F) (fun M => M.rank ≤ r) ↔
      ∀ S, S.card ≤ 1 + Nat.log 2 r → F S :=
  (levels_iff _ (fun A => (rank_iff A r).symm)).trans (Ranks.exact_complex_levels G hk hr F)

theorem two_budget_prices (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    Complete (prices G t) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      Ranks.threshold k r s ≤ t :=
  (prices_iff _ (fun A => (budget_iff A r s).symm)).trans (Ranks.exact_prices G hk hr hs t)

theorem real_prices (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Complete (prices G t) (fun M => M.rank ≤ r ∧ IsReal M) ↔ Ranks.realOrder k r ≤ t :=
  (prices_iff _ (fun A => (real_budget_iff A r).symm)).trans (Ranks.exact_real_prices G hk hr t)

theorem complex_prices (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Complete (prices G t) (fun M => M.rank ≤ r) ↔ 2*k + min k (1 + Nat.log 2 r) ≤ t := by
  have e := two_budget_prices G hk hr (show 1 ≤ 2*r by omega) t
  rw [Ranks.threshold_double k hr] at e
  refine Iff.trans ?_ e
  constructor
  · intro h M N m n d
    exact h M N m n d.1
  intro h M N m n d
  exact h M N m n ⟨d,(rank_realPart_upper m.1).trans (Nat.mul_le_mul_left 2 d)⟩

assert_kernel_only two_budget_levels
assert_kernel_only real_levels
assert_kernel_only complex_levels
assert_kernel_only two_budget_prices
assert_kernel_only real_prices
assert_kernel_only complex_prices
end
end TetraStereo.Clar.Quantum.Spectral
