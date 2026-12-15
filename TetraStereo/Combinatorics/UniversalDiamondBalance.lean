import TetraStereo.Combinatorics.UniversalDiamondLocal
import TetraStereo.Combinatorics.UniversalDiamondSupport

/-!
# From spatial closure to equality of opposite letters

Project a closed walk onto each ray. Dot products are 1 on that ray
and −1/3 on each of the other three, so closure balances each letter
between the two parities. The carbon and hydrogen screens constrain
equal letters on opposite parities to the diagonal and two adjacent
positions on a seven-cycle.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

open HexagonCage HexagonStrip NoCover
open scoped InnerProductSpace

def evenWord (w : Fin 14 → Fin 4) (i : Fin 7) := label w (2*i.val)
def oddWord (w : Fin 14 → Fin 4) (i : Fin 7) := label w (2*i.val+7)

private theorem projection (f : Axes) (x y : Fin 4) :
    ⟪vec f true x,vec f true y⟫_ℝ =
      (4 * (if y = x then 1 else 0) - 1)/3 := by
  have h : ∀ a b, dot (asP (ray true a)) (asP (ray true b)) =
      (4 * (if b = a then 1 else 0) - 1)/3 := by decide +kernel
  rw [vec,vec,f.act_dot,h]
  split <;> norm_num

private theorem score (f : Axes) (x : Fin 4) (E : Fin 7 → Fin 4) :
    ∑ i, ⟪vec f true x,vec f true (E i)⟫_ℝ = (4 * (fiber E x).card - 7)/3 := by
  simp only [projection,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [fiber,Finset.sum_boole]

variable {p : Fin 14 → V} {f : Axes} {w : Fin 14 → Fin 4}
  {hands : List (Hand (Fin 14))} {H : V → V → Prop}

private theorem telescope (p : Fin 14 → V) :
    (∑ i : Fin 7, (p (node 14 (2*i.val+1)) - p (node 14 (2*i.val)))) +
    (∑ i : Fin 7, (p (node 14 (2*i.val+7+1)) - p (node 14 (2*i.val+7)))) = 0 := by
  norm_num [Fin.sum_univ_succ,node]
  abel

theorem Walk.balance (h : Walk f p w) (x : Fin 4) :
    (fiber (evenWord w) x).card = (fiber (oddWord w) x).card := by
  have even (i : Fin 7) : p (node 14 (2*i.val+1)) - p (node 14 (2*i.val)) =
      vec f true (evenWord w i) := by
    rw [h,show facing (2*i.val) = true by simp [facing]]
    rfl
  have odd (i : Fin 7) : p (node 14 (2*i.val+7+1)) - p (node 14 (2*i.val+7)) =
      -vec f true (oddWord w i) := by
    rw [h,show facing (2*i.val+7) = !true by simp [facing],opposite]
    rfl
  have closed := telescope p
  simp only [even,odd,Finset.sum_neg_distrib] at closed
  have eq := congrArg (fun v => ⟪vec f true x,v⟫_ℝ) (eq_neg_of_add_eq_zero_left closed)
  simp only [neg_neg,inner_sum,score] at eq
  exact_mod_cast (show ((fiber (evenWord w) x).card : ℝ) =
    (fiber (oddWord w) x).card by linarith only [eq])

private theorem skip (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H)
    (k : ℕ) : label w k ≠ label w (k+3) := by
  have t := h.three_apart (shape_of_eight (by decide)) m c (k+13)
  unfold label at *
  rwa [show node 14 (k+13+1) = node 14 k by apply Fin.ext; unfold node; dsimp; omega,
       show node 14 (k+13+4) = node 14 (k+3) by apply Fin.ext; unfold node; dsimp; omega] at t

theorem Walk.support (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H)
    (i j : Fin 7) (e : evenWord w i = oddWord w j) : Support i j := by
  have table : ∀ a b : Fin 7, Support a b ∨
      node 14 (2*a.val+1) = node 14 (2*b.val+7) ∨
      node 14 (2*b.val+7+1) = node 14 (2*a.val) ∨
      node 14 (2*a.val+3) = node 14 (2*b.val+7) ∨
      node 14 (2*b.val+7+3) = node 14 (2*a.val) := by decide +kernel
  have adj := h.adjacent (shape_of_eight (by decide)) m
  have sk := skip h m c
  unfold evenWord oddWord label at e
  rcases table i j with ok|a|a|a|a
  · exact ok
  · exact (adj _ (e.trans (congrArg w a.symm))).elim
  · exact (adj _ (e.symm.trans (congrArg w a.symm))).elim
  · exact (sk _ (e.trans (congrArg w a.symm))).elim
  exact (sk _ (e.symm.trans (congrArg w a.symm))).elim

theorem Walk.opposite_letters (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H) :
    evenWord w = oddWord w :=
  balance_forces_equality h.balance (h.support m c)

/-- A second proof of the half-period, using no enumeration of walks. -/
theorem Walk.balanced_period (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H)
    (k : ℕ) : label w (k+7) = label w k := by
  have table : ∀ i : Fin 14, ∃ j : Fin 7,
      (node 14 (i.val+7) = node 14 (2*j.val) ∧ i = node 14 (2*j.val+7)) ∨
      (node 14 (i.val+7) = node 14 (2*j.val+7) ∧ i = node 14 (2*j.val)) := by decide +kernel
  obtain ⟨j,hj⟩ := table (node 14 k)
  rw [show node 14 ((node 14 k).val+7) = node 14 (k+7) by
    apply Fin.ext; exact Nat.mod_add_mod _ _ _] at hj
  have eq := congrFun (h.opposite_letters m c) j
  unfold label
  rcases hj with ⟨t,u⟩|⟨t,u⟩
  · rw [t,u]; exact eq
  rw [t,u]; exact eq.symm

assert_kernel_only Walk.balanced_period
assert_kernel_only Walk.balance
assert_kernel_only Walk.support
assert_kernel_only Walk.opposite_letters

end TetraStereo.Combinatorics.Universal.Diamond
