import TetraStereo.Combinatorics.UniversalRingBoundaryFourier
import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonicCross

/-!
# An exact finite list of frontier tests for cyclic registration

The exponents depend only on frequencies. They can be held fixed across
every channel and every realization. No trial reflection index occurs
in the resulting test.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Scan
open ZMod Harmonic
noncomputable section

variable {n : ℕ} [NeZero n]

structure Powers (n : ℕ) [NeZero n] where
  a : ZMod n → ZMod n → ℕ
  b : ZMod n → ZMod n → ℕ
  matched : ∀ i j, Matched (freq i) (freq j) (a i j) (b i j)
  bounded : ∀ i j, a i j ≤ orderOf (freq i) ∧ b i j ≤ orderOf (freq j)

theorem powers_exist (n : ℕ) [NeZero n] : Nonempty (Powers n) := by
  have fin (i : ZMod n) : IsOfFinOrder (freq i) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos _, freq_pow i⟩
  choose a b h using fun i j : ZMod n => matched_exists (fin i) (fin j)
  exact ⟨a,b,fun i j => (h i j).1,fun i j => (h i j).2⟩

variable {J : Type} (A B : J → ZMod n → ℝ)

def mode (r : J × ZMod n) : ℂ :=
  dft (fun i => pack (A r.1 i) (B r.1 i)) r.2

/-- Each frontier is taken in the two real coordinates of its own
scalar harmonic. The mixed tests enforce the same registration. -/
def Frontiers (P : Powers n) : Prop :=
  (∀ r : J × ZMod n, measure (orderOf (freq r.2)) (mode A B r) ∈
    frontier (Set.range (measure (orderOf (freq r.2))))) ∧
  ∀ r s : J × ZMod n, measure 1 (mixed (P.a r.2 s.2) (P.b r.2 s.2)
      (mode A B r) (mode A B s)) ∈ frontier (Set.range (measure 1))

theorem agree_iff (k : Fin n) :
    (∀ j i, B j ((k.val : ZMod n)-i) = A j i) ↔
      ∀ r : J × ZMod n, Fits (freq r.2) (mode A B r) k.val := by
  simp only [Prod.forall, mode, pack_iff]

theorem frontiers_iff [Fintype J] (P : Powers n) :
    Frontiers A B P ↔ ∃ k : Fin n, ∀ j i, B j ((k.val : ZMod n)-i) = A j i := by
  simp only [agree_iff]
  exact (common_frontiers_iff (NeZero.pos n) (fun r : J × ZMod n => freq r.2)
    (mode A B) (fun r => freq_pow r.2) (fun r s => P.a r.2 s.2)
    (fun r s => P.b r.2 s.2) (fun r s => P.matched r.2 s.2)).symm

assert_kernel_only powers_exist
assert_kernel_only agree_iff
assert_kernel_only frontiers_iff

end
end TetraStereo.Combinatorics.RingBoundary.Scan
