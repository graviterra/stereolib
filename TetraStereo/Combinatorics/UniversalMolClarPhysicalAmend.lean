import TetraStereo.Combinatorics.UniversalMolClarPhysicalToggle
import TetraStereo.Combinatorics.UniversalMolClarPhysicalFour

/-! # A single additional probability in the laboratory frame

The stored positive edge event has physical signs + on the right,
- on the left. Each of the four signs is equally good after all
computational data have been recorded.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I]

theorem edge_axes (i j : I) : axes (Stripe.edgeEvent i j) = edgeAxes i j := by
  funext k
  cases k with
  | inl a =>
    by_cases e : a = j <;> norm_num [axes,Stripe.edgeEvent,Stripe.edgePoint,edgeAxes,e]
  | inr a =>
    by_cases e : a = i <;> norm_num [axes,Stripe.edgeEvent,Stripe.edgePoint,edgeAxes,e]

theorem edge_outcome (i j : I) :
    outcome (Stripe.edgeEvent i j) = edgeBits i j false true := by
  funext k
  rw [outcome,label,edge_axes]
  cases k with
  | inl a =>
    by_cases e : a = j <;>
      norm_num [swapLabel,Support.leftSide,Stripe.edgeEvent,Stripe.edgePoint,edgeAxes,edgeBits,e]
  | inr a =>
    by_cases e : a = i <;>
      norm_num [swapLabel,Support.leftSide,Stripe.edgeEvent,Stripe.edgePoint,edgeAxes,edgeBits,e]

theorem right_update (i j : I) (x y b : Bool) :
    update (edgeBits i j x y) (.inr i) b = edgeBits i j b y := by
  funext k
  cases k with
  | inl a => simp [edgeBits]
  | inr a => by_cases e : a = i
             · subst a; simp [edgeBits]
             · simp [edgeBits,e]

theorem left_update (i j : I) (x y b : Bool) :
    update (edgeBits i j x y) (.inl j) b = edgeBits i j x b := by
  funext k
  cases k with
  | inr a => simp [edgeBits]
  | inl a => by_cases e : a = j
             · subst a; simp [edgeBits]
             · simp [edgeBits,e]

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem edge_read (A : Ens (Bits I) r) (i j : I) :
    read A (edgeTest i j false true) = ((Stripe.edgeEvent i j).probability (portrait A) : ℂ) := by
  rw [←event,edge_axes,edge_outcome,edgeTest]

theorem edge_sign (h : Through 1 A B) (i j : I) (x y : Bool) :
    read A (edgeTest i j x y) - read B (edgeTest i j x y) =
      sign x y * (read A (edgeTest i j false true) - read B (edgeTest i j false true)) := by
  have small : flips (edgeAxes i j) ≤ 1+1 := (edge_flips i j).le
  have p (b : Bool) := toggle h small (edgeBits i j false b)
    (i := .inr i) (by simp [edgeAxes])
  have q := toggle h small (edgeBits i j false true)
    (i := .inl j) (by simp [edgeAxes])
  simp only [right_update,left_update] at p q
  change gap A B (edgeAxes i j) (edgeBits i j x y) =
    sign x y * gap A B (edgeAxes i j) (edgeBits i j false true)
  cases x <;> cases y <;> simp [sign] <;> first
    | exact q
    | linear_combination p false - q
    | linear_combination p true

theorem same_edge (h : Through 1 A B) (i j : I) (x y : Bool) :
    read A (edgeTest i j x y) = read B (edgeTest i j x y) ↔
    read A (edgeTest i j false true) = read B (edgeTest i j false true) := by
  have n : sign x y ≠ 0 := by unfold sign;split <;> norm_num
  rw [←sub_eq_zero,edge_sign h,mul_eq_zero,or_iff_right n,sub_eq_zero]

theorem amend {E : I → I → Prop} {d e : Columns.Double E}
    (loss : SingleLoss d e) {i j : I}
    (sep : MvPolynomial.eval (Stripe.edgePoint i j) (Columns.column d) ≠
      MvPolynomial.eval (Stripe.edgePoint i j) (Columns.column e))
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1)
    (z : SameZ A B) {x y : Bool} (a : read A (edgeTest i j x y) = read B (edgeTest i j x y)) :
    Tables A B := by
  have k := (same_edge ((one ha ma hb mb).mpr z) i j x y).mp a
  rw [edge_read,edge_read,Complex.ofReal_inj] at k
  have d := loss.recover sep (represented ha ma) (represented hb mb) (same_z.mp z) k
  exact all_events.mpr fun _ => by rw [d]

assert_kernel_only edge_read
assert_kernel_only edge_sign
assert_kernel_only same_edge
assert_kernel_only amend
end
end TetraStereo.Clar.Physical
