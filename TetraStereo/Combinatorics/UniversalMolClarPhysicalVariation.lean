import TetraStereo.Combinatorics.UniversalMolClarPhysicalFlip

/-! # Total variation of a setting with two X sites

Each fixed string of spectator bits permits at most two compatible
words. Their symmetric coherence accounts for the entire distance.
The factor four in the sum below includes counting both directions.
-/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Product Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {i j : Sites I} {v w : Bits I → ℂ}

def changeOne (i : Sites I) : Perm (Bits I) where
  toFun x := update x i (!(x i))
  invFun x := update x i (!(x i))
  left_inv x := by simp
  right_inv x := by simp

def crossNorm (v w : Bits I → ℂ) (i j : Sites I) (x : Bits I) :=
  ‖coherence v w x (turn i j x)‖

def sectionNorm (v w : Bits I → ℂ) (i j : Sites I) (x : Bits I) :=
  ‖coherence v w (put i j x false true) (put i j x true false)‖

theorem same_section (i j : Sites I) (x : Bits I) :
    sectionNorm v w i j (changeOne i x) = sectionNorm v w i j x := by
  have e : fixed i j x (changeOne i x) := fun _ k _ => update_of_ne k _ _
  rw [sectionNorm,sectionNorm,←fixed_put_eq e,←fixed_put_eq e]

theorem coherence_swap {H : Type*} (v w : H → ℂ) (x y : H) :
    coherence v w x y = coherence v w y x := by
  rw [coherence,coherence,add_comm,add_comm (conj (w x) * _)]

variable [Fintype I]

theorem cross_eq (h : i ≠ j) (bv : Balanced v) (bw : Balanced w) (x : Bits I) :
    crossNorm v w i j x = if x i = x j then 0 else sectionNorm v w i j x := by
  rw [crossNorm]
  split
  next k =>
    have zero (f : Bits I → ℂ) (b : Balanced f) :
        conj (f x) * f (turn i j x) + conj (f (turn i j x)) * f x = 0 := by
      by_cases p : f x = 0
      · simp [p]
      have q : f (turn i j x) = 0 := by_contra fun u => balanced_turn b b h p u k
      simp [q]
    rw [coherence,zero v bv,zero w bw,sub_zero,norm_zero]
  next k =>
    have p := put_labels h x
    have q := put_turn h x
    rw [sectionNorm]
    cases e : x i <;> cases d : x j <;> simp only [e,d] at k p q
    · exact False.elim (k trivial)
    · rw [p,←q]
      rfl
    · rw [p,←q,coherence_swap]
      rfl
    · exact False.elim (k trivial)

theorem split_norm (h : i ≠ j) (bv : Balanced v) (bw : Balanced w) (x : Bits I) :
    crossNorm v w i j x + crossNorm v w i j (changeOne i x) = sectionNorm v w i j x := by
  rw [cross_eq h bv bw,cross_eq h bv bw,same_section]
  have p : changeOne i x i = !(x i) := update_self _ _ _
  have q : changeOne i x j = x j := update_of_ne h.symm _ _
  rw [p,q]
  cases x i <;> cases x j <;> simp

theorem x_norm (b : Bool) : ‖bra true b false * bra true b true‖ = 1/2 := by
  rcases x_cross b with e|e <;> simp [e]

theorem gap_norm (h : i ≠ j) (bv : Balanced v) (bw : Balanced w)
    (z : SameZ (vector v) (vector w)) (x : Bits I) :
    ‖gap (vector v) (vector w) (xmask i j) x‖ = sectionNorm v w i j x / 4 := by
  rw [gap,pair_setting]
  change ‖pairGap v w i j x _ _‖ = _
  rw [pair_gap h x (real_bra _ _) (real_bra _ _) bv bw z,norm_mul,norm_mul,x_norm,x_norm,sectionNorm]
  ring

def variation {r s} (A : Ens (Bits I) r) (B : Ens (Bits I) s) (a : Bits I) :=
  (∑ x, ‖gap A B a x‖) / 2

theorem variation_eq (h : i ≠ j) (bv : Balanced v) (bw : Balanced w)
    (z : SameZ (vector v) (vector w)) :
    variation (vector v) (vector w) (xmask i j) = (∑ x, crossNorm v w i j x) / 4 := by
  simp only [variation,gap_norm h bv bw z,←sum_div,←split_norm h bv bw,sum_add_distrib]
  rw [Equiv.sum_comp (changeOne i) (crossNorm v w i j)]
  ring

theorem variation_zero {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s} {a : Bits I} :
    variation A B a = 0 ↔ ∀ x, read A (effect (setting a x)) = read B (effect (setting a x)) := by
  simp [variation,sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _),gap,sub_eq_zero]

assert_kernel_only cross_eq
assert_kernel_only gap_norm
assert_kernel_only variation_eq
assert_kernel_only variation_zero
end
end TetraStereo.Clar.Physical
