import TetraStereo.Combinatorics.FourLawZAlign

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}

theorem profile_rat (x : ZMod p → Bool) : Rational (profile x) := by
  intro d j
  exact light_rat 2 x d ⟨[0,j],by simp⟩

theorem profile_deck (tie : Tie6 x y) : Deck 3 (profile x) (profile y) := by
  intro L hl
  let f := fun t : Steps p × ZMod p => (t.1,(⟨[0,t.2],by simp⟩ : Channel p 2))
  have e := light_deck (a := 2) (b := 3) (by decide) (by decide) tie.same tie.ub tie.eq
    (L.map f) (by simpa)
  simp only [List.map_map] at e
  exact e

theorem pair_period (hp : Odd p) (n : ℕ) (h : Orders (profile x) g n) :
    n ∣ (p-1)/2 := by
  obtain ⟨s,i,nz,rfl⟩ := h
  have same (t : Steps p) : profile x (Select.rev p+t) i = profile x t i := by
    change (read [0,i] ((-1:Dir p)*t.toMul) x : ℂ) = _
    rw [neg_one_mul,reflect_pair]; rfl
  have c := coeff_translate (profile x) s i (Select.rev p)
  simp only [same] at c
  have se : s (Select.rev p) = 1 := by
    have a : s (-(Select.rev p)) = 1 :=
      mul_right_cancel₀ nz (c.symm.trans (one_mul _).symm)
    have eq : -(Select.rev p) = Select.rev p := by
      apply neg_eq_of_add_eq_zero_left
      change Additive.ofMul ((-1 : Dir p)*(-1)) = Additive.ofMul 1
      rw [neg_one_mul,neg_neg]
    rwa [eq] at a
  obtain ⟨r,hr⟩ := Fold.goes_down s se
  rw [← hr,← Fold.size hp,orderOf_dvd_iff_pow_eq_one,← r.map_nsmul_eq_pow,card_nsmul_eq_zero]
  simp

theorem aligned (hp : Odd p) (tie : Tie6 x y) (h : Around x (-1))
    (e : ∃ d, profile y = fun u => profile x (d+u)) : x ∈ views y := by
  have hy := share hp tie h
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,ha⟩ := hy
  obtain ⟨d,hd⟩ := e
  have hw : Fixed (step a (-d).toMul y) (-1) := by
    intro i
    have z := ha (i*(-d).toMul.val)
    simpa only [step,Units.val_one,Units.val_neg,mul_neg,mul_one,neg_mul] using z
  have paired (j : ZMod p) :
      trans [0,j] (step c 1 x) = trans [0,j] (step a (-d).toMul y) := by
    have v := congrFun (congrFun hd (-d)) j
    rw [add_neg_cancel] at v
    exact (shift_feature [0,j] 1 false c x).trans ((Complex.ofReal_injective v.symm).trans
      (shift_feature [0,j] (-d).toMul false a y).symm)
  have both := MirrorBits.unique hp hc hw (MirrorBits.equal_hits
    ((wt_step x c 1).trans (tie.same.trans (wt_step y a (-d).toMul).symm)) paired)
  refine has_view.mpr ⟨a-c*(-d).toMul.val,(-d).toMul,Or.inl ?_⟩
  funext j
  have v := congrFun both (j-c)
  simp only [step,mul_one] at v ⊢
  rw [show c+(j-c) = j by ring,show a+(j-c)*(-d).toMul.val = a-c*(-d).toMul.val+j*(-d).toMul.val by ring] at v
  exact v

theorem mirror_tie (hp : Odd p) (tie : Tie6 x y) (h : Around x (-1))
    (hg : Generated g) (odd : ∀ n, Orders (profile x) g n → Odd n)
    (link : Linked (Orders (profile x) g)) : x ∈ views y :=
  aligned hp tie h (align hg (profile_rat x) (profile_rat y) (profile_deck tie) odd link)

/-- A six-site criterion on a single ring, with no hypotheses on the rival. -/
theorem mirror_six (hp : Odd p) (h : Around x (-1))
    (hg : Generated g) (odd : ∀ n, Orders (profile x) g n → Odd n)
    (link : Linked (Orders (profile x) g)) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact mirror_tie hp ⟨e,no_tie hp _,eq⟩ h hg odd link
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have f := mirror_tie hp (y := flip y) ⟨e,no_tie hp _,eq.trans (view_eq fy 6).symm⟩ h hg odd link
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl x y
    ((view_eq f _).trans (view_eq fy _))

assert_kernel_only pair_period
assert_kernel_only mirror_six
#print axioms mirror_six

end
end TetraStereo.Four.Law.Spectral.Binary
