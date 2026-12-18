import TetraStereo.Combinatorics.UniversalMolClarPhysicalFamilies
import TetraStereo.Combinatorics.UniversalMolClarSixKernel

/-! # The 39 certified invisible directions as physical pair tests

The existing coordinates on the Z kernel supply ordinary binary
collisions for the necessary conditions. No assumption of a
one-dimensional kernel is made here.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Matching Patch50 MvPolynomial
open scoped Classical
noncomputable section

abbrev Site := Sites Idx
abbrev Draw := Drawing G.edge
abbrev Test := Fin 39

def P (k : Test) : Draw := ⟨(trade k).p,(trade_legal k).p⟩
def Q (k : Test) : Draw := ⟨(trade k).q,(trade_legal k).q⟩
def R (k : Test) : Draw := ⟨(trade k).r,(trade_legal k).r⟩
def S (k : Test) : Draw := ⟨(trade k).s,(trade_legal k).s⟩

theorem column (k : Test) :
    (trade k).contrast = Columns.column (duo (P k) (Q k)) -
      Columns.column (duo (R k) (S k)) := by
  rw [←Columns.factor _ _ _ rfl,←Columns.factor _ _ _ rfl]
  rfl

theorem equal (k : Test) : collision (P k) (Q k) (R k) (S k) := by
  funext x
  rw [←Columns.corner,←Columns.corner,←sub_eq_zero,←map_sub,←column,trade_zero]

theorem separate (k : Test) : duo (P k) (Q k) ≠ duo (R k) (S k) := by
  intro e
  have n : (trade k).contrast = 0 := by rw [column,e,sub_self]
  have h (i : Test) : (Six.difference (witnesses k) i.val : ℂ) = 0 := by
    have m := trade_row i k
    rw [n] at m
    exact (mul_eq_zero.mp (m.symm.trans (by simp [Six.testRow]))).resolve_left (gain_ne k)
  let a : Fin 39 → ℂ := fun j => if j = k then 1 else 0
  have t (i : Test) : ∑ j, a j * (Six.difference (witnesses j) i.val : ℂ) = 0 := by
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · rw [h,mul_zero]
    exact fun _ _ u => by simp [a,u]
  have m := (Six.inverse_free inverse_ok).solve (by simp) a t k
  simp [a] at m

theorem necessary {i j : Site} (h : i ≠ j) (ok : SufficientPair G.edge i j) (k : Test) :
    joined (P k) (Q k) i j ∧ ¬Cluster (P k) (Q k) (R k) (S k) i j := by
  apply ((equal k).multipartite h).mp
  intro n
  have f := equal k
  have g : collision (R k) (S k) (P k) (Q k) := Eq.symm f
  exact f.not_tables (separate k) (ok _ _ _ _ (drawn_state ..) f.unit (drawn_state ..) g.unit
    f.same (variation_zero.mp n))

assert_kernel_only equal
assert_kernel_only separate
assert_kernel_only necessary
end
end TetraStereo.Clar.Physical.Tile
