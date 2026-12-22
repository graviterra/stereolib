import TetraStereo.Combinatorics.FourLawSZBounds

/-! A sufficient statistic for prime rings. Once mark counts agree, only
three families of correlations on the step group are needed. The mixed
family couples the registrations on the two pure families. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Select Closing Multiplier Midpoint Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

/-- Each channel sums over origins first. Each product is then summed
over its common nonzero dilation. The bounds count factors, not sites. -/
structure Panels (v w : ZMod p → Bool) : Prop where
  pairs : Deck 6 (light 2 v) (light 2 w)
  triples : Deck 4 (light 3 v) (light 3 w)
  mixed : ∀ (L : List (Steps p × Channel p 2)) (M : List (Steps p × Channel p 3)),
    L.length ≤ 3 → M.length ≤ 2 →
    ∑ d, shiftedProd (light 2 v) L d * shiftedProd (light 3 v) M d =
    ∑ d, shiftedProd (light 2 w) L d * shiftedProd (light 3 w) M d

namespace Panels

theorem of_scans (hp : Odd p) (same : wt v = wt w) (eq : scans 12 v = scans 12 w) :
    Panels v w := by
  have ev : Even 12 := by decide
  exact ⟨light_deck ev (by decide) same (no_tie hp _) eq,
    light_deck ev (by decide) same (no_tie hp _) eq,
    fun L M hL hM => mixed_sum ev same (no_tie hp _) eq L M (by omega)⟩

private theorem close (data : Panels v w) {s : AddChar (Steps p) ℂ} {c d : ℂ} {r l : ℕ}
    (u : Wave (light 3 v) (light 3 w) r s c)
    (z : Wave (light 2 v) (light 2 w) l (-s) d)
    (hr : r ≤ 2) (hl : l ≤ 3) : c*d=1 := by
  unfold Wave at u z
  have e : ∑ i, s (-i) * (-s) (-i) = ∑ i, s (-i)*c*((-s) (-i)*d) := by
    apply z.weighted
    intro M hm
    simp only [mul_comm _ (shiftedProd _ _ _)]
    apply u.weighted
    intro L hn
    exact data.mixed M L (hm.trans hl) (hn.trans hr)
  have h (i : Steps p) : s (-i) * (-s) (-i) = 1 := by
    rw [← AddChar.add_apply, add_neg_cancel, AddChar.zero_apply]
  have j (i : Steps p) : s (-i)*c*((-s) (-i)*d) = c*d := by
    rw [mul_mul_mul_comm,h,one_mul]
  simp only [j,h,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (Steps p) : ℂ) ≠ 0) (e.symm.trans (mul_one _).symm)

variable {m : ℕ} {c : ℂ} {q : AddChar (Steps p) ℂ}
private theorem start (data : Panels v w) (odd : Odd m)
    (i : Channel p 2) (ns : coeff (light 3 v) q (wider i) ≠ 0)
    (pw : Powers (light 3 v) (light 3 w) (m • q) c) :
    Wave (light 3 v) (light 3 w) 2 ((m+1) • q) (c * ratio (light 3 v) (light 3 w) q (wider i)) := by
  have n : coeff (light 2 v) q i ≠ 0 := ns
  have hx := light_rat 2 v
  have d := data.pairs
  have back := hx.neg q i n
  have p1 := pw 1
  rw [one_smul,pow_one] at p1
  have b := Wave.all hx d le_rfl i back m
  have nsmul_neg (k : ℕ) : k • (-q) = -(k • q) := by
    induction k with
    | zero => rw [zero_nsmul,zero_nsmul]; exact (neg_eq_of_add_eq_zero_left (zero_add (0 : AddChar (Steps p) ℂ))).symm
    | succ k ih => rw [succ_nsmul,succ_nsmul,ih];abel
  rw [nsmul_neg] at b
  have e₁ := close data p1 b (by decide) (by decide)
  have e₂ := close data (Wave.base (wider i) ns) (Wave.base i back) (by decide) (by decide)
  change ratio (light 2 v) (light 2 w) q i * ratio (light 2 v) (light 2 w) (-q) i = 1 at e₂
  obtain ⟨j,hj⟩ : ∃ j, 2*j=m+1 := by obtain ⟨k,hk⟩ := odd;exact ⟨k+1,by omega⟩
  obtain ⟨e,f⟩ := Wave.even (y := light 3 w) (light_rat 3 v) (wider i) ns j
  have a := Wave.pair hx d le_rfl i back j
  rw [hj] at f
  rw [hj,nsmul_neg] at a
  have e₃ := close data f a (by decide) (by decide)
  have h : e = c * ratio (light 2 v) (light 2 w) q i := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e₃)
    rw [e₃,pow_succ,mul_mul_mul_comm,e₁,e₂,one_mul]
  rw [h] at f
  exact f


private theorem symmetric (v : ZMod p → Bool)
    (odd : ¬ ∃ t : AddChar (Steps p) ℂ, t (Select.rev p) = -1 ∧ Live v t) :
    ∀ d : Steps p, light 3 v (d + Select.rev p) = light 3 v d := by
  have fixed : (fun d => light 3 v (Select.rev p + d)) = light 3 v := by
    apply separate
    intro s i
    refine (coeff_translate _ s i (Select.rev p)).trans ?_
    rw [neg_eq_of_add_eq_zero_right twice]
    rcases Select.reversal s with a|a
    · rw [a,one_mul]
    have b : coeff (light 3 v) s i = 0 := by
      by_contra fail
      exact odd ⟨s,a,i,fail⟩
    rw [b,mul_zero]
  intro d
  rw [add_comm];exact congrFun fixed d


private theorem mirror (hp : Odd p) (x y : ZMod p → Bool) (same : wt x = wt y)
    (data : Panels x y)
    (odd : ¬ ∃ t : AddChar (Steps p) ℂ, t (Select.rev p) = -1 ∧ Live x t) : x ∈ views y := by
  have hx := MirrorBits.center hp (symmetric x odd)
  have hy := MirrorBits.center hp (symmetric y (by
    rintro ⟨t,ht,h⟩
    exact odd ⟨t,ht,back_live data.triples 0 t (Or.inr h)⟩))
  obtain ⟨c,hc⟩ := hx
  obtain ⟨a,ha⟩ := hy
  have revDeck : Deck 6 (light 2 y) (light 2 x) := fun L h => (data.pairs L h).symm
  obtain ⟨g,hg⟩ := step_of_rank (prime_steps p) (by decide) 2 x y revDeck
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

theorem register (hp : Odd p) (same : wt v = wt w) (data : Panels v w) :
    v ∈ views w ∨ ∃ z : ZMod p → Bool, z ∈ views v ∧ wt z = wt v ∧
      profile z = profile w ∧ Matches z w := by
  by_cases odd : ∃ t : AddChar (Steps p) ℂ, t (Select.rev p) = -1 ∧ Live v t
  · obtain ⟨t,ht,i,live⟩ := odd
    have deck : Deck 4 (light 3 v) (light 3 w) :=
      data.triples
    have hx := light_rat 3 v
    have hy := light_rat 3 w
    obtain ⟨a,m,mo,card⟩ := Nat.exists_eq_two_pow_mul_odd (Fintype.card_ne_zero (α := Steps p))
    obtain ⟨u,hu⟩ := common_shift deck
    let z := step 0 (-u).toMul v
    have go (s : AddChar (Steps p) ℂ) (j : Channel p 3) :
        coeff (light 3 z) s j = s u * coeff (light 3 v) s j := by
      unfold z
      rw [returned,neg_neg]
    have pow (s : AddChar (Steps p) ℂ) (hs : s (Select.rev p) = 1) :=
      dyadic card mo _ twice ht hs hx deck i live
    have hv : z ∈ views v := has_view.mpr ⟨0,(-u).toMul,Or.inl rfl⟩
    refine .inr ⟨z,hv,wt_step _ _ _,?_,?_⟩
    · apply separate
      intro s j
      by_cases hs : s (Select.rev p) = 1
      · obtain ⟨c,hc⟩ := pow s hs
        let k : Channel p 2 := ⟨[0,j],by simp⟩
        exact (go s (wider k)).trans
          (solve card mo hx hy deck u hu _ hc (fun h => start data mo k h hc)).symm
      exact (not_ne_iff.mp (mt (even_profile (v:=z) s j) hs)).trans
        (not_ne_iff.mp (mt (even_profile (v:=w) s j) hs)).symm
    intro l r hl hr lt' lr' k
    obtain ⟨j,nj⟩ := back_live deck (-u) l lt'
    obtain ⟨b,nb⟩ := back_live deck (-u) r lr'
    have hs : (l+r) (Select.rev p) = 1 := by rw [AddChar.add_apply,hl,hr];norm_num
    obtain ⟨c,hc⟩ := pow _ hs
    exact (go _ k).trans (solve card mo hx hy deck u hu _ hc
      (fun h => cross_start card mo _ twice hl hs rfl hx deck j b k nj nb h hc)).symm
  exact Or.inl (mirror hp v w same data odd)


/-- On a nonempty minority layer, the three families classify the word. -/
theorem recover (hp : Odd p) (same : wt v = wt w) (data : Panels v w)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p) : v ∈ views w := by
  rcases Panels.register hp same data with h|⟨z,hz,sz,pr,ma⟩
  · exact h
  have zw := sz.trans same
  have Bsame := B_of_pairs (pairs_eq pr zw)
  rw [wt_card,wt_card,Nat.cast_inj] at sz zw
  have m : z ∈ views w := by
    rcases by_triples_uncentered (MirrorBits.nonzero_two hp) zw (by omega) (by omega)
      Bsame (compared hp ma) with ⟨a,ha⟩|⟨a,ha⟩
    · apply moved a 1
      simpa only [Units.val_one,mul_one,add_comm a] using ha
    apply moved a (-1)
    simpa only [Units.val_neg,Units.val_one,mul_neg,mul_one,sub_eq_add_neg] using ha
  exact cap p _ _ ((view_eq hz _).symm.trans (view_eq m _))


theorem iff_scans (hp : Odd p) (same : wt v = wt w)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p) :
    Panels v w ↔ scans 12 v = scans 12 w :=
  ⟨fun data => view_eq (recover hp same data pos bound) _, of_scans hp same⟩

assert_kernel_only of_scans
assert_kernel_only register
assert_kernel_only recover
assert_kernel_only iff_scans
#print axioms iff_scans
end Panels
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
