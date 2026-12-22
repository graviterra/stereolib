import TetraStereo.Combinatorics.FourLawYPrime

namespace TetraStereo.Four.Law.Spectral
open Finset Select Closing Multiplier
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

namespace MirrorBits

theorem nonzero_two (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  obtain ⟨j,hj⟩ := hp
  have t : 2 < p := by omega
  have e : ((2 : ℕ) : ZMod p) ≠ 0 :=
    fun z => Nat.not_dvd_of_pos_of_lt (by decide) t ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  simpa using e

/-- Triple invariance under negating the step gives a reflection center. -/
theorem center (hp : Odd p)
    (h : ∀ d : Steps p, light 3 v (d + Select.rev p) = light 3 v d) :
    Around v (-1) := by
  obtain ⟨a,ha⟩ : ∃ a, step 0 (-1 : (ZMod p)ˣ) v = step a 1 v := by
    apply prime_inner p
    intro L hl
    have e := congrFun (h 0) (⟨L,hl⟩ : Channel p 3)
    rw [zero_add] at e
    change (trans L (step 0 (-1) v) : ℂ) = trans L (step 0 1 v) at e
    rw [roll] at e
    exact Complex.ofReal_injective e
  let c := a/2
  have hc : c+c = a := by rw [← two_mul]; exact mul_div_cancel₀ a (nonzero_two hp)
  refine ⟨c,fun i => ?_⟩
  have e := congrFun ha (i-c)
  simp only [step, Units.val_one, Units.val_neg, mul_neg, mul_one, zero_add] at e ⊢
  rw [show -(i-c) = c + -i by ring, show a+(i-c) = c+i by rw [← hc]; ring] at e
  exact e

theorem count_bits (v : ZMod p → Bool) : ((∑ i, Multiplier.bits v i : ℤ) : ℝ) = wt v := by
  simp [Multiplier.bits,bundle_at,wt,raw]

theorem equal_hits (same : wt v = wt w)
    (e : ∀ j, trans [0,j] v = trans [0,j] w) : Multiplier.hits v = Multiplier.hits w := by
  have size : ∑ i, Multiplier.bits v i = ∑ i, Multiplier.bits w i :=
    Int.cast_injective (α := ℝ) ((count_bits v).trans (same.trans (count_bits w).symm))
  funext j
  have pair (x : ZMod p → Bool) : (signedPair x j 1 : ℝ) = trans [0,j] x := by
    have h := signed_read x 1 j
    change (signedPair x j 1 : ℝ) = trans [0,j] (step 0 1 x) at h
    rwa [roll] at h
  have eq := (pair v).trans ((e j).trans (pair w).symm)
  rw [Int.cast_inj,Multiplier.correlation,Multiplier.correlation,size] at eq
  omega

theorem square (h : Fixed v (-1)) (g : ZMod p) :
    (Multiplier.bits v ^ 2) g = Multiplier.hits v g := by
  rw [sq,Multiplier.conv,Multiplier.hits]
  refine sum_congr rfl fun i _ => ?_
  have eq := h (-i+g)
  simp only [Units.val_neg,Units.val_one,mul_neg,mul_one,neg_add_rev,neg_neg] at eq
  rw [show -g+i = i-g by ring] at eq
  simp only [Multiplier.bits,bundle_at,eq]

/-- In characteristic two the square records exactly the doubled sites.
Since the reflection is centered there is no unknown shift in this formula. -/
theorem unique (hp : Odd p) (hv : Fixed v (-1)) (hw : Fixed w (-1))
    (e : Multiplier.hits v = Multiplier.hits w) : v = w := by
  let u := Units.mk0 (2 : ZMod p) (nonzero_two hp)
  have pow (x : ZMod p → Bool) :
      Multiplier.reduce p 2 (Multiplier.move u (Multiplier.bits x)) = Multiplier.reduce p 2 (Multiplier.bits x ^ 2) := by
    rw [map_pow]
    simpa using Multiplier.frob (q := 2) (Multiplier.bits x) u 1 (by simp [u])
  have eq : Multiplier.bits v ^ 2 = Multiplier.bits w ^ 2 := by
    apply AddMonoidAlgebra.ext
    intro g
    rw [square hv,square hw,e]
  have move_eq := (pow v).trans ((congrArg (Multiplier.reduce p 2) eq).trans (pow w).symm)
  funext i
  have z := congrArg (fun A : ModRing p 2 => A (i*u.val)) move_eq
  change Multiplier.reduce p 2 _ _ = Multiplier.reduce p 2 _ _ at z
  simp only [Multiplier.mod_at,Multiplier.move_at,mul_assoc,Units.mul_inv,mul_one,Multiplier.bits,bundle_at] at z
  cases a : v i <;> cases b : w i <;> simp [a,b] at *

end MirrorBits

/-- For a mirror-symmetric reference it suffices to align the pair profiles.
The rival inherits a reflection center before either center is used. -/
theorem mirror_twelve (hp : Odd p) (x y : ZMod p → Bool) (same : wt x = wt y)
    (eq : scans 12 x = scans 12 y)
    (h : ∀ d : Steps p, light 3 x (d + Select.rev p) = light 3 x d) : x ∈ views y := by
  have hx := MirrorBits.center hp h
  have hy := share hp (y := y)
    ⟨same,no_tie hp _,project_scans (by decide : 6 ≤ 12) eq⟩ hx
  obtain ⟨c,hc⟩ := hx
  obtain ⟨a,ha⟩ := hy
  obtain ⟨g,hg⟩ := step_of_rank (prime_steps p) (by decide) 2 x y
    (light_deck (by decide) (by decide) same.symm (no_tie hp _) eq.symm)
  have hw : Fixed (step a g.toMul y) (-1) := by
    intro i
    have z := ha (i*g.toMul.val)
    simpa only [step,Units.val_one,Units.val_neg,mul_neg,mul_one,neg_mul] using z
  have paired (j : ZMod p) :
      trans [0,j] (step c 1 x) = trans [0,j] (step a g.toMul y) := by
    have e := congrFun (congrFun hg 0) (⟨[0,j],by simp⟩ : Channel p 2)
    rw [add_zero] at e
    exact (shift_feature [0,j] 1 false c x).trans ((Complex.ofReal_injective e).trans
      (shift_feature [0,j] g.toMul false a y).symm)
  have both := MirrorBits.unique hp hc hw (MirrorBits.equal_hits
    ((wt_step x c 1).trans (same.trans (wt_step y a g.toMul).symm)) paired)
  refine has_view.mpr ⟨a-c*g.toMul.val,g.toMul,Or.inl ?_⟩
  funext j
  have e := congrFun both (j-c)
  simp only [step,mul_one] at e ⊢
  rw [show c+(j-c) = j by ring,show a+(j-c)*g.toMul.val = a-c*g.toMul.val+j*g.toMul.val by ring] at e
  exact e

theorem mirror_sixteen (hp : Odd p) (x y : ZMod p → Bool) (same : wt x = wt y)
    (eq : scans 16 x = scans 16 y)
    (h : ∀ d : Steps p, light 3 x (d + Select.rev p) = light 3 x d) : x ∈ views y :=
  mirror_twelve hp x y same (project_scans (by decide : 12 ≤ 16) eq) h

assert_kernel_only MirrorBits.unique
assert_kernel_only mirror_twelve
assert_kernel_only mirror_sixteen
#print axioms mirror_sixteen

end
end TetraStereo.Four.Law.Spectral
