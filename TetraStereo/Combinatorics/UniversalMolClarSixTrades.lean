import TetraStereo.Combinatorics.UniversalMolClarSixSharp
import TetraStereo.Combinatorics.UniversalMolClarSixResidual

/-! # Thirty-nine independent physical perturbations with zero Z diagonal

Each certificate gives two normalized, two-column real ensembles.
Their differences agree through order three and are separated by
the signed moments. The occupation of other sites is unrestricted.
-/
namespace TetraStereo.Clar
open Finset Six Packed Quantum
open scoped Classical
noncomputable section

namespace Six
variable {n m : ℕ} {D E : Quad (Slots n)} {k : Collision}
  {g : Patch (Slots n)} {H : Holes (n+1)} {T : Fin m → List (Sites (Slots n))}

theorem described (h : verifyPair g H T k = true) : ∃ D : Quad (Slots n), Describes k D := by
  simp only [verifyPair,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := verify_legal h.1.1
  obtain ⟨hc,hd⟩ := verify_legal h.1.2
  obtain ⟨P,p⟩ := valid ha
  obtain ⟨Q,q⟩ := valid hb
  obtain ⟨R,r⟩ := valid hc
  obtain ⟨S,s⟩ := valid hd
  exact ⟨⟨P.val,Q.val,R.val,S.val⟩,fun i => ⟨congrFun p i,congrFun q i,congrFun r i,congrFun s i⟩⟩

theorem Describes.unique (d : Describes k D) (e : Describes k E) : D = E := by
  cases D
  cases E
  congr 1
  · exact Equiv.ext fun i => (d i).1.trans (e i).1.symm
  · exact Equiv.ext fun i => (d i).2.1.trans (e i).2.1.symm
  · exact Equiv.ext fun i => (d i).2.2.1.trans (e i).2.2.1.symm
  exact Equiv.ext fun i => (d i).2.2.2.trans (e i).2.2.2.symm
end Six

namespace Patch50
def trade (j : Fin 39) : Quad Idx := (described (pairs_ok j)).choose

theorem trade_matches (j : Fin 39) : Describes (witnesses j) (trade j) :=
  (described (pairs_ok j)).choose_spec

theorem trade_legal (j : Fin 39) : (trade j).Legal G.edge :=
  ((trade_matches j).certify two_holes (pairs_ok j)).1

theorem trade_overlap (j : Fin 39) : (trade j).Overlap :=
  ((trade_matches j).certify two_holes (pairs_ok j)).2.1

def gain (j : Fin 39) := (2:ℂ)^(witnesses j).count
def multiplier (j : Fin 39) := ((2:ℂ)⁻¹)^25 * gain j

theorem gain_ne (j : Fin 39) : gain j ≠ 0 := pow_ne_zero _ (by norm_num)

theorem multiplier_ne (j : Fin 39) : multiplier j ≠ 0 :=
  mul_ne_zero (by norm_num) (gain_ne j)

theorem trade_row (i j : Fin 39) :
    testRow bothX (spectators i) (trade j).contrast =
      gain j * (difference (witnesses j) i.val : ℂ) :=
  ((trade_matches j).certify two_holes (pairs_ok j)).2.2 i

theorem trade_delta (i j : Fin 39) :
    spectatorSign (spectators i) * (trade j).delta (extraWord i) =
      multiplier j * (difference (witnesses j) i.val : ℂ) := by
  obtain ⟨nd,a,b,_⟩ := spectator_spec i
  have l := trade_legal j
  have d := row_difference (invariant_of_drawn l.drawn) (invariant_of_drawn l.swap.drawn)
    (trade_overlap j).same cut_sites (by decide) nd a b
  rw [Quad.interference,row_mul,trade_row,←mul_assoc] at d
  exact d.symm

theorem trade_solve (a : Fin 39 → ℂ)
    (h : ∀ i, ∑ j, a j * (trade j).delta (extraWord i) = 0) : ∀ j, a j = 0 := by
  have k (i : Fin 39) : ∑ j, (a j * multiplier j) * (difference (witnesses j) i.val : ℂ) = 0 := by
    simp only [mul_assoc,←trade_delta i,mul_left_comm (a _) (spectatorSign _),←mul_sum,h,mul_zero]
  intro j
  have r := (inverse_free inverse_ok).solve (by simp) (fun k => a k * multiplier k) k j
  exact (mul_eq_zero.mp r).resolve_right (multiplier_ne j)

assert_kernel_only trade_overlap
assert_kernel_only trade_delta
assert_kernel_only trade_solve
end Patch50
end
end TetraStereo.Clar
