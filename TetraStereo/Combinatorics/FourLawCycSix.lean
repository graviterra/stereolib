import TetraStereo.Combinatorics.FourLawCycCosets
import TetraStereo.Combinatorics.FourLawSZCounts

/-! Six offsets on a symmetric ring. The rival has no symmetry hypothesis. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset Midpoint Select Split.Fourfold
noncomputable section
set_option maxHeartbeats 1600000

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {x y v w : ZMod p → Bool}
  {u g : ZMod p} {η : ℂ}

/-- All conditions concern a single centered view of the reference word. -/
structure Symmetric (x : ZMod p → Bool) (u g : ZMod p) (n : ℕ) [NeZero n] (η : ℂ) : Prop where
  pos : 0 < (ones x).card
  small : 2*(ones x).card < p
  center : ∑ b ∈ ones x, b = 0
  nu : u ≠ 0
  sym : dilate u (ones x) = ones x
  h : 2 ≤ orderOf u
  bound : p-1 ≤ (orderOf u)^4
  size : p-1 = orderOf u*n
  even : 2 ∣ n
  gen : IsPrimitiveRoot g (p-1)
  root : IsPrimitiveRoot η n
  live : fourier (n := n) (cosets (ones x) g) η 1 * fourier (n := n) (cosets (ones x) g) η 2 ≠ 0

private theorem lift_shift (test : Symmetric x u g n η)
    (sy : dilate u (ones y) = ones y) (zero : 0 ∈ ones x ↔ 0 ∈ ones y)
    (a : ZMod n) (shift : ∀ j, cosets (ones y) g j = cosets (ones x) g (a+j)) :
    y ∈ views x := by
  have nz := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨nz.ne'⟩
  let d := Units.mk0 (g^a.val) (pow_ne_zero _ (test.gen.ne_zero nz.ne'))
  refine has_view.mpr ⟨0,d,.inl ?_⟩
  funext b
  have equiv : b ∈ ones y ↔ b*d.val ∈ ones x := by
    by_cases hb : b = 0
    · simpa only [hb,zero_mul] using zero.symm
    obtain ⟨j,_,rfl⟩ := test.gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)
    have e := shift (j : ZMod n)
    rw [cosets_cast test.gen test.size sy,show a+(j : ZMod n) = ((j+a.val : ℕ) : ZMod n) by
      simp [add_comm],cosets_cast test.gen test.size test.sym,pow_add] at e
    change g^j ∈ ones y ↔ g^j*g^a.val ∈ ones x
    split_ifs at e <;> simp_all
  simp only [ones,mem_filter,mem_univ,true_and] at equiv
  change y b = x (0+b*d.val)
  rw [zero_add]
  exact Bool.eq_iff_iff.mpr equiv

theorem centered (test : Symmetric x u g n η)
    (tie : SixCounts (ones x) (ones y)) (cen : Centered (ones x) (ones y)) :
    y ∈ views x := by
  obtain ⟨sy,zero,eq⟩ := coset_deck tie cen test.gen test.size test.nu test.sym test.h test.bound
  have hn : 2 ≤ n := by have := NeZero.ne n; have := test.even; omega
  obtain ⟨a,shift⟩ := two_fourier_orders hn test.even test.root
    (binary_cosets _ _) (binary_cosets _ _) eq test.live
  exact lift_shift test sy zero a shift

private theorem oriented (hp : Odd p) (test : Symmetric x u g n η)
    (same : wt x = wt w) (obs : scans 6 x = scans 6 w) : x ∈ views w := by
  have size := same
  rw [wt_card,wt_card,Nat.cast_inj] at size
  have pos := test.pos
  have small := test.small
  obtain ⟨y,hy,wy,_,cy,_⟩ := center_word w (by omega) (by omega)
  have tie : Tie6 x y := ⟨same.trans wy.symm,no_tie hp _,obs.trans (view_eq hy _).symm⟩
  rw [wt_card,wt_card,Nat.cast_inj] at wy
  have z := centered test (six_counts tie)
    ⟨MirrorBits.nonzero_two hp,by omega,small,pos,test.center,cy⟩
  exact cap p _ _ ((view_eq z _).symm.trans (view_eq hy _))

/-- Six-offset parity counts recover the word up to an affine permutation
and an optional exchange of the two colors. The witnessing view x may
already incorporate translation and the choice of minority color. -/
theorem six_offsets (hp : Odd p) (view : x ∈ views v) (test : Symmetric x u g n η)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h _⟩
  have obs := (view_eq view 6).trans eq
  have result : x ∈ views w := by
    rcases wt_layer (project_scans (by decide : 2 ≤ 6) obs.symm) with e|e
    · exact oriented hp test e obs
    have z := oriented hp test e (obs.trans (view_eq (complement w) 6).symm)
    exact cap p _ _ ((view_eq z _).trans (view_eq (complement w) _))
  exact cap p _ _ ((view_eq view _).symm.trans (view_eq result _))

assert_kernel_only centered
assert_kernel_only six_offsets
#print axioms six_offsets

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
