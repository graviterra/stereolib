import TetraStereo.Combinatorics.UniversalSpinPositiveRows
import TetraStereo.Combinatorics.UniversalSpinShiftWords

/-!
# Compiling ground energies and characters into real formulas

All couplings, the proposed energy, and the proposed character can
depend on the same tuple. The formula checks the symmetry on that tuple.
No spectral data or independently selected eigenvectors are required.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module Module.End LinearMap Equiv Binary Universal Lattice.Network

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {α : Type} [DecidableEq α]

theorem read_iff (T : Module.End ℂ V) (h : T.IsSymmetric) {d : ℕ}
    (hd : finrank ℂ V = d) (m t : ℕ → Expr α) (z : Expr α) (ρ : α → ℝ)
    (hm : ∀ i, ((m i).eval ρ : ℂ) = moments T i)
    (U : Module.End ℂ V) (ht : ∀ i, ((t i).eval ρ : ℂ) = trace ℂ V (U * T ^ i)) :
    (readTest d m t z).Holds ρ ↔ (∃ p, Selects T p) ∧ (z.eval ρ : ℂ) = reading T 0 U := by
  rw [readTest_iff, ← ground_test T _ hm hd]
  have eq := fun {a : Fin d → ℝ} (ha : Fits d (fun i => (m i).eval ρ) a) =>
    trace_test T _ hm h hd U _ ht ha
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨⟨a,ha⟩, by rw [← he, eq ha]⟩
  · rintro ⟨⟨a,ha⟩,he⟩
    exact ⟨a,ha,Complex.ofReal_injective ((eq ha).trans he.symm)⟩

omit [FiniteDimensional ℂ V] in
private theorem restrict_eq (U : Module.End ℂ V) (S W : Submodule ℂ V) (e : S = W)
    (hs : ∀ x ∈ S, U x ∈ S) (hw : ∀ x ∈ W, U x ∈ W) :
    trace ℂ S (U.restrict hs) = trace ℂ W (U.restrict hw) := by
  subst W
  rfl

theorem shift_read (A : Module.End ℂ V) (h : A.IsSymmetric) (b : ℝ)
    (U : Module.End ℂ V) (hu : Commute A U) :
    reading (shift A b) 0 U = reading A (b : ℂ) U := by
  rw [reading_restrict _ _ (shift_symm A b h) _ (shift_commute A b U hu),
      reading_restrict _ _ h _ hu]
  exact restrict_eq _ _ _ (shift_space A b) _ _
end

variable {α I : Type} [Fintype I] [LinearOrder I] [DecidableEq α]
  (J : I → I → Expr α) (E : Expr α) (g : Perm I) (z : Expr α)

/-- Ordered exchange weights at the common parameter tuple. -/
noncomputable def weights (ρ : α → ℝ) : Coupling I := fun i j => (J i j).eval ρ

def ordinary (k : ℕ) := wordMoment J E k 1

omit [DecidableEq α] in
theorem ordinary_eval (ρ : α → ℝ) (i : ℕ) :
    ((ordinary J E i).eval ρ : ℂ) = moments (shift (H (weights J ρ)) (E.eval ρ)) i := by
  rw [ordinary, wordMoment_eval, map_one, one_mul]
  rfl

def groundF : Formula α := test (2 ^ Fintype.card I) (ordinary J E)

theorem ground_iff (ρ : α → ℝ) :
    (groundF J E).Holds ρ ↔ Bottom (H (weights J ρ)) (E.eval ρ : ℂ) := by
  rw [groundF,test_iff,ground_test _ _ (ordinary_eval J E ρ) (Lattice.size_eq (basis I)),
    positive_iff _ (symmetric _)]

def invariantF : Formula α :=
  let xs := Finset.univ.sort (α := I) (· ≤ ·)
  Formula.all xs fun i => Formula.all xs fun j => .eq (J (g i) (g j)) (J i j)

def characterF : Formula α :=
  .and (invariantF J g)
    (readTest (2 ^ Fintype.card I) (ordinary J E) (fun k => wordMoment J E k g) z)

theorem character_iff (ρ : α → ℝ) :
    (characterF J E g z).Holds ρ ↔
      (∀ i j, weights J ρ (g i) (g j) = weights J ρ i j) ∧
      Bottom (H (weights J ρ)) (E.eval ρ : ℂ) ∧
      (z.eval ρ : ℂ) = reading (H (weights J ρ)) (E.eval ρ : ℂ) (action I g) := by
  have ok : (invariantF J g).Holds ρ ↔ ∀ i j, weights J ρ (g i) (g j) = weights J ρ i j := by
    simp [invariantF,weights]
  rw [characterF, Formula.Holds, ok]
  refine and_congr_right fun inv => ?_
  have hu : Commute (H (weights J ρ)) (action I g) :=
    (HalfSpin.exchange_invariant (basis I) (action I) (act I)
      (fun i j => (weights J ρ i j : ℂ)) g (fun i j => congrArg Complex.ofReal (inv i j))).symm
  rw [read_iff _ (shift_symm _ _ (symmetric _)) (Lattice.size_eq (basis I)) _ _ _ _
    (ordinary_eval J E ρ) (action I g) (fun i => wordMoment_eval J E i g ρ),
    positive_iff _ (symmetric _), shift_read _ (symmetric _) _ _ hu]

assert_kernel_only ground_iff
assert_kernel_only character_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
