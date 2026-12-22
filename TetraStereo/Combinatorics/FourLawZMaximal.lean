import TetraStereo.Combinatorics.FourLawZForced

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}

variable {u : Dir p}

theorem from_fixed_modes (hp : Odd p) (h : Fixed x (-1))
    (w : ∀ t : AddChar (Steps p) ℂ, ∀ i, coeff (profile x) t i ≠ 0 →
      t (Additive.ofMul u) = 1) : Fixed x u := by
  have shifted : Fixed (step 0 u x) (-1) := by
    intro i
    simpa only [step,Units.val_one,Units.val_neg,mul_neg,mul_one,neg_mul,zero_add] using h (i*u.val)
  have eq (i : ZMod p) : profile x 0 i = profile x (Additive.ofMul u) i := by
    apply mul_left_cancel₀
      (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Steps p) : ℂ) ≠ 0)
    rw [← inversion,← inversion]
    refine sum_congr rfl (fun t _ => ?_)
    by_cases z : coeff (profile x) t i = 0
    · simp [z]
    have f := t.map_add_eq_mul (-(Additive.ofMul u)) (Additive.ofMul u)
    rw [neg_add_cancel,t.map_zero_eq_one,w _ _ z,mul_one] at f
    rw [neg_zero,t.map_zero_eq_one,f]
  have hits := MirrorBits.equal_hits (wt_step x 0 u).symm (fun j => by
    have v := eq j
    change (trans [0,j] (step 0 1 x) : ℂ) = (trans [0,j] (step 0 u x) : ℂ) at v
    rw [roll] at v
    exact Complex.ofReal_injective v)
  have e := MirrorBits.unique hp h shifted hits
  intro i
  simpa only [step,zero_add] using congrFun e.symm i

theorem top_mode (hp : Odd p) (h : Fixed x (-1)) (g : Steps p)
    (nontriv : ¬Fixed x (u^2)) {m : ℕ}
    (bound : ∀ n, Orders (profile x) g n → n ∣ 2^m) :
    ∃ s : AddChar (Steps p) ℂ, ∃ i, coeff (profile x) s i ≠ 0 ∧
      ∀ n, Orders (profile x) g n → n ∣ orderOf (s g) := by
  let T := Finset.univ.filter fun s : AddChar (Steps p) ℂ => ∃ i, coeff (profile x) s i ≠ 0
  have some : T.Nonempty := by
    by_contra bad
    apply nontriv
    apply from_fixed_modes hp h
    intro t i nz
    exact False.elim (bad ⟨t,mem_filter.mpr ⟨mem_univ _,i,nz⟩⟩)
  obtain ⟨s,hs,ge⟩ := exists_max_image T (fun t => orderOf (t g)) some
  obtain ⟨i,hi⟩ := (mem_filter.mp hs).2
  refine ⟨s,i,hi,fun n hn => ?_⟩
  obtain ⟨t,j,nz,rfl⟩ := hn
  have le := ge t (mem_filter.mpr ⟨mem_univ _,j,nz⟩)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (bound _ ⟨t,j,nz,rfl⟩)
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (bound _ ⟨s,i,hi,rfl⟩)
  rw [hb,ha] at le ⊢
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp le)

theorem quarter {z : ℂ} {m : ℕ} (kill : z^(2^m : ℕ) = 1) (ne : z^2 ≠ 1) :
    ∃ k : ℕ, (z^(2^k : ℕ))^2 = -1 := by
  induction m generalizing z with
  | zero => simp at kill; simp [kill] at ne
  | succ m ih =>
    by_cases h : (z^2)^2 = 1
    · have b : z^2 = -1 := (sq_eq_sq_iff_eq_or_eq_neg.mp
        (h.trans (one_pow 2).symm)).resolve_left ne
      exact ⟨0,by simpa⟩
    rw [pow_succ',pow_mul] at kill
    obtain ⟨k,hk⟩ := ih kill h
    exact ⟨k+1,by rw [pow_succ' 2 k,pow_mul,hk]⟩

assert_kernel_only top_mode
assert_kernel_only quarter

end
end TetraStereo.Four.Law.Spectral.Binary
