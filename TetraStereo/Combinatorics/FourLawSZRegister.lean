import TetraStereo.Combinatorics.FourLawSZPhase
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

def Live (x : ZMod p → Bool) (s : AddChar (Steps p) ℂ) :=
  ∃ i, coeff (light 3 x) s i ≠ 0

def Matches (v w : ZMod p → Bool) :=
  ∀ t r : AddChar (Steps p) ℂ, t (Select.rev p) = -1 → r (Select.rev p) = -1 →
    (Live v t ∨ Live w t) → (Live v r ∨ Live w r) →
      ∀ i, coeff (light 3 v) (t+r) i = coeff (light 3 w) (t+r) i

theorem returned (d : Steps p) (s : AddChar (Steps p) ℂ) (i : Channel p 3) :
    coeff (light 3 (step 0 d.toMul v)) s i = s (-d) * coeff (light 3 v) s i := by
  refine Eq.trans ?_ (coeff_translate (light 3 v) s i d)
  unfold coeff
  apply sum_congr rfl
  intro a _
  apply congrArg (s a * ·)
  have e := shifted (a.toMul,false,i.val) v 0 d.toMul false
  change (feature (step 0 d.toMul v) a.toMul false i.val : ℂ) =
    (feature v (d.toMul*a.toMul).val false i.val : ℂ)
  rw [mul_comm]
  exact congrArg Complex.ofReal e

theorem back_live (eq : Deck 4 (light 3 v) (light 3 w)) (d : Steps p)
    (s : AddChar (Steps p) ℂ) (h : Live (step 0 d.toMul v) s ∨ Live w s) :
    Live v s := by
  rcases h with ⟨i,hi⟩|⟨i,hi⟩
  · refine ⟨i,fun e => hi ?_⟩
    rw [returned,e,mul_zero]
  refine ⟨i,fun e => ?_⟩
  have h := eq.relation [(s,i),(-s,i)] (by simp) (by simp [modes])
  simp [spectrum,e,hi] at h
  exact (light_rat 3 w).neg _ _ hi h

theorem twice : Select.rev p + Select.rev p = 0 := by
  change Additive.ofMul ((-1 : (ZMod p)ˣ)*(-1)) = Additive.ofMul 1
  rw [neg_one_mul,neg_neg]

theorem even_profile (s : AddChar (Steps p) ℂ) (i : ZMod p)
    (nz : coeff (profile v) s i ≠ 0) : s (Select.rev p) = 1 := by
  have same (t : Steps p) : profile v (Select.rev p+t) i = profile v t i := by
    change (read [0,i] ((-1:Dir p)*t.toMul) v : ℂ) = _
    rw [neg_one_mul,reflect_pair]; rfl
  have c := coeff_translate (profile v) s i (Select.rev p)
  simp only [same] at c
  rw [neg_eq_of_add_eq_zero_left twice] at c
  exact mul_right_cancel₀ nz (c.symm.trans (one_mul _).symm)


theorem register (hp : Odd p) (same : wt v = wt w) (eq : scans 12 v = scans 12 w) :
    v ∈ views w ∨ ∃ z : ZMod p → Bool, z ∈ views v ∧ wt z = wt v ∧
      profile z = profile w ∧ Matches z w := by
  by_cases odd : ∃ t : AddChar (Steps p) ℂ, t (Select.rev p) = -1 ∧ Live v t
  · obtain ⟨t,ht,i,live⟩ := odd
    have deck : Deck 4 (light 3 v) (light 3 w) :=
      light_deck (by decide) (by decide) same (no_tie hp _) eq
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
          (solve card mo hx hy deck u hu _ hc (fun h => pair_start hp same eq mo k h hc)).symm
      exact (not_ne_iff.mp (mt (even_profile (v:=z) s j) hs)).trans
        (not_ne_iff.mp (mt (even_profile (v:=w) s j) hs)).symm
    intro l r hl hr lt' lr' k
    obtain ⟨j,nj⟩ := back_live deck (-u) l lt'
    obtain ⟨b,nb⟩ := back_live deck (-u) r lr'
    have hs : (l+r) (Select.rev p) = 1 := by rw [AddChar.add_apply,hl,hr];norm_num
    obtain ⟨c,hc⟩ := pow _ hs
    exact (go _ k).trans (solve card mo hx hy deck u hu _ hc
      (fun h => cross_start card mo _ twice hl hs rfl hx deck j b k nj nb h hc)).symm
  left
  apply mirror_twelve hp v w same eq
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

assert_kernel_only register
#print axioms register
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
