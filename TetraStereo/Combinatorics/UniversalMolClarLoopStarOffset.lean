import TetraStereo.Combinatorics.UniversalMolClarLoopStarCounts

/-! # The four-site offset from a single pair of matchings

In the union of Q and R, ask whether the two Z sites are forced to
share a bit. If so, the offset is twice the Q,R overlap divided by
the common mass. Otherwise it vanishes.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {P Q R : Perm I} {i : I} {u : ℂ}

def Linked (P Q R : Perm I) (i : I) :=
  ∀ x, accepts Q x → accepts R x → x (.inl (P i)) = x (.inl (R i))

variable [DecidableEq I]

def pairRow (M : Perm I) (a : I) : Bits I :=
  Sum.elim (fun j => decide (j = a)) (fun j => !(decide (M j = a)))

theorem pair_fits (M : Perm I) (a : I) : accepts M (pairRow M a) := by
  intro j
  simp [pairRow,flipped]

variable [Fintype I]

def offset (P Q R : Perm I) (i : I) :=
  if Linked P Q R i then 2 * overlap Q R / mass P Q R else 0

theorem Fork.zz_iff (f : Fork P Q R i) (x : Bits I) :
    coeff (test P Q R i true) x = 1 ↔ x (.inl (P i)) = x (.inl (R i)) := by
  rw [f.value]
  cases x (.inl (P i)) <;> cases x (.inl (R i)) <;> norm_num [sign]

theorem Fork.linked_iff (f : Fork P Q R i) :
    TrivialChar R Q (test P Q R i true) ↔ Linked P Q R i := by
  have e : coeff (test P Q R i true) (anchor I) = 1 := (f.zz_iff _).mpr rfl
  unfold TrivialChar Linked
  simp only [e,f.zz_iff]
  exact ⟨fun a x q r => a x r q, fun a x r q => a x q r⟩

theorem self_other (S : Perm I) (ne : S i ≠ Q i) :
    form (Bonds.bond S) (Bonds.bond S) (matrix (test P Q R i true)) = 0 := by
  apply no_transition
  rintro ⟨x,s,t⟩
  rw [changes] at t
  have e := t.at_site i
  simp [toggle,ne] at e
  have h := s.at_site i
  rw [e] at h
  cases k : x (.inr i) <;> simp [k] at h

theorem Fork.self_q (f : Fork P Q R i) :
    form (Bonds.bond Q) (Bonds.bond Q) (matrix (test P Q R i true)) = 0 := by
  apply character_zero
  intro h
  have e := h _ (pair_fits Q (P i)) (pair_fits Q (P i))
  rw [(f.zz_iff (anchor I)).mpr rfl,f.zz_iff] at e
  simp [pairRow,f.right.symm] at e

def singleOffset (P Q R : Perm I) (i : I) := if Linked P Q R i then overlap Q R else 0

theorem Fork.rq (f : Fork P Q R i) :
    form (Bonds.bond R) (Bonds.bond Q) (matrix (test P Q R i true)) =
      -(singleOffset P Q R i : ℂ) := by
  rw [singleOffset]
  split
  · rename_i h
    have e : accepts Q (flipWord (test P Q R i true) (anchor I)) := by
      rw [changes,toggle_iff]
      exact anchor_fits _
    rw [((f.linked_iff).mpr h).transition (anchor_fits R) e,(f.zz_iff (anchor I)).mpr rfl,mul_one]
    rw [bare]
    simp only [changes,bond_toggle,mul_neg,sum_neg_distrib]
    rw [← overlap_swap R Q,← overlap_form,form_eye]
  · rename_i h
    rw [character_zero (mt f.linked_iff.mp h),Complex.ofReal_zero,neg_zero]

theorem Fork.residual_base (f : Fork P Q R i) :
    form (residual Q R) (residual Q R) (matrix (test P Q R i true)) =
      2 * (singleOffset P Q R i : ℂ) := by
  let O := matrix (test P Q R i true)
  simp only [form,residual,map_sub,mul_sub,sub_mul,sum_sub_distrib]
  change (form (Bonds.bond Q) (Bonds.bond Q) O - form (Bonds.bond R) (Bonds.bond Q) O) -
    (form (Bonds.bond Q) (Bonds.bond R) O - form (Bonds.bond R) (Bonds.bond R) O) = _
  unfold O
  rw [f.self_q,self_other R f.distinct.symm,
    Circle.form_reverse (test P Q R i true) (Bonds.bond R) (Bonds.bond Q),f.rq,
    map_neg,Complex.conj_ofReal]
  ring

theorem Fork.xxzz_base (f : Fork P Q R i) :
    signal P Q R Complex.I (test P Q R i true) = (offset P Q R i : ℂ) := by
  rw [signal_eq _ _ _ (by simp),self_other P f.left,f.cross_eq,f.residual_base]
  simp only [factor,if_true,mul_one,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  unfold offset singleOffset
  split <;> simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_zero] <;> ring

theorem Fork.xxzz_exact (f : Fork P Q R i) (hu : u * conj u = 1) :
    signal P Q R u (test P Q R i true) =
      (offset P Q R i : ℂ) - (slope P Q R : ℂ) * u.re := by
  rw [f.xxzz hu,f.xxzz_base]

assert_kernel_only Fork.linked_iff
assert_kernel_only Fork.rq
assert_kernel_only Fork.xxzz_exact
end
end TetraStereo.Clar.Star
