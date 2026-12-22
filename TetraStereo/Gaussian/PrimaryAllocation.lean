import TetraStereo.Gaussian.PrimarySegment
import TetraStereo.Gaussian.PrimaryGreedy

/-!
# Graviterra — exact allocation of a finite observation budget

A degree-d polynomial contributes a list of slopes with a*d repetitions
per step. A multiset of polynomial names describes an exact integer
optimizer. Each contribution is realized numerically by splitting the
output between two consecutive kernel lengths. The upper bound applies
to all competing nonnegative real allocations, even those of infinite
support.
-/

noncomputable section
namespace Graviterra.Primary
open Finset

theorem blend {a d : ℕ} (hd : 0 < d) (k i : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    clipped a d i ((a:ℝ)*d*(k+t)) =
      (a:ℝ)*(1-t)*share k i + (a:ℝ)*t*share (k+1) i := by
  have hp : 0 < (d:ℝ) * ((i:ℝ)+1) := by positivity
  unfold clipped
  by_cases h : k ≤ i
  · have u : (k:ℝ)+t ≤ (i:ℝ)+1 :=
      add_le_add (Nat.cast_le.mpr h) ht'
    have q := mul_le_mul_of_nonneg_left u (show 0 ≤ (a:ℝ)*d by positivity)
    rw [min_eq_right ((div_le_iff₀ hp).mpr (by linarith)), share_of_le (by omega : k ≤ i+1),
      share_of_le (by omega : k+1 ≤ i+1), Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have u : (i:ℝ)+1 ≤ (k:ℝ)+t :=
    (show (i:ℝ)+1 ≤ k from by exact_mod_cast (show i+1 ≤ k by omega)).trans
      (le_add_of_nonneg_right ht)
  have q := mul_le_mul_of_nonneg_left u (show 0 ≤ (a:ℝ)*d by positivity)
  rw [min_eq_left ((le_div_iff₀ hp).mpr (by linarith)), share_full (by omega : i+1 ≤ k),
    share_full (by omega : i+1 ≤ k+1)]
  ring

theorem Profile.blend_eq (P : Profile) (a : ℕ) {d : ℕ} (hd : 0 < d)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.response a d ((a:ℝ)*d*(k+t)) =
      (a:ℝ)*(1-t)*P.w k + (a:ℝ)*t*P.w (k+1) := by
  have h := ((P.recover k).mul_left ((a:ℝ)*(1-t))).add
    ((P.recover (k+1)).mul_left ((a:ℝ)*t))
  unfold response
  rw [← h.tsum_eq]
  apply tsum_congr
  intro i
  dsimp only
  rw [blend hd k i ht ht']
  ring

/-- Ranks of the two complementary output summands. -/
def fraction (a d n : ℕ) : ℝ := ((n % (a*d) : ℕ) : ℝ) / ((a:ℝ)*d)

theorem fraction_data {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    0 ≤ fraction a d n ∧ fraction a d n < 1 ∧
    (a:ℝ)*d*((n / (a*d) : ℕ) + fraction a d n) = n := by
  unfold fraction
  have e : 0 < (a:ℝ)*d := by positivity
  refine ⟨by positivity, (div_lt_iff₀ e).mpr ?_, ?_⟩
  · rw [one_mul]
    exact_mod_cast Nat.mod_lt n (Nat.mul_pos ha hd)
  rw [mul_add, mul_div_cancel₀ _ e.ne']
  exact_mod_cast Nat.div_add_mod n (a*d)

theorem Profile.split (P : Profile) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l+r = a ∧
      (let k := n / (a*d)
       (d:ℝ) * (l*k + r*((k:ℝ)+1)) = n ∧
       P.response a d n = l * P.w k + r * P.w (k+1)) := by
  obtain ⟨hn,hl,e⟩ := fraction_data ha hd n
  refine ⟨(a:ℝ)*(1-fraction a d n),(a:ℝ)*fraction a d n,
    mul_nonneg (by positivity) (sub_nonneg.mpr hl.le),by positivity,by ring,?_⟩
  dsimp only
  constructor
  · linarith
  simpa only [e] using P.blend_eq a hd (n/(a*d)) hn hl.le

namespace Law
variable {ι : Type*} (D : Law ι) (degree : ι → ℕ) (hd : ∀ p, 0 < degree p)

def prices (a : ℕ) (hd : ∀ p, 0 < degree p) : Prices ι where
  value p := (D.primary p).slope a (degree p)
  nonneg p := (D.primary p).slope_nonneg a (degree p)
  anti p := (D.primary p).slope_anti a (degree p)
  start := by
    simpa only [Profile.slope,Nat.zero_div, Profile.step,zero_add,Profile.zero,sub_zero,score]
      using D.score_summable degree hd

def gain (a : ℕ) (p : ι) := (D.primary p).response a (degree p)

theorem supports {a : ℕ} (ha : 0 < a) :
    (D.prices degree a hd).Supports (D.gain degree a) where
  zero i := (D.primary i).response_zero _ _
  nonneg i _ := (D.primary i).response_nonneg _ _
  step i := (D.primary i).increment ha (hd i)
  line i k _ := (D.primary i).tangent ha (hd i) k

variable [DecidableEq ι]

theorem allocate [Nonempty ι] {a : ℕ} (ha : 0 < a) (h : ℕ) :
    ∃ m : Multiset ι, m.card = h ∧ (D.prices degree a hd).Top m ∧
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ s : Finset ι, ∑ i ∈ s, x i ≤ (h:ℝ)) →
        ∑' i, D.gain degree a i (x i) ≤ Prices.payoff (D.gain degree a) m) ∧
      Prices.payoff (D.gain degree a) m =
        ∑ p ∈ m.toFinset, ∑ k ∈ range (m.count p),
          (D.primary p).step (k / (a * degree p)) / (degree p:ℝ) := by
  obtain ⟨m,hm,top⟩ := (D.prices degree a hd).exists_top h
  have S := D.supports degree hd ha
  exact ⟨m,hm,top,fun x hx cost => S.optimal_sum top x hx (by rwa [hm]), S.value m⟩

theorem plentiful {a : ℕ} {p : ι} (mx : ∀ q, D.score degree q ≤ D.score degree p)
    {h : ℕ} (ha : 0 < a) (bound : h ≤ a) :
    let m := Multiset.replicate h p
    (D.prices degree a hd).Top m ∧
    Prices.payoff (D.gain degree a) m = (h:ℝ) * D.score degree p := by
  let m := Multiset.replicate h p
  have card : m.card = h := Multiset.card_replicate _ _
  have val (q : ι) (k : ℕ) (hk : k < m.count q) :
      (D.prices degree a hd).value q k = D.score degree p := by
    have eq : q = p := (Multiset.eq_of_mem_replicate (Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hk)))
    subst q
    have b : k < a * degree p :=
      hk.trans_le (((Multiset.count_le_card p m).trans_eq card).trans
        (bound.trans (Nat.le_mul_of_pos_right a (hd p))))
    simp only [prices,Profile.slope,Nat.div_eq_of_lt b,Profile.step,zero_add,
      Profile.zero,sub_zero,score]
  have start (q : ι) : (D.prices degree a hd).value q 0 = D.score degree q := by
    simp only [prices,Profile.slope,Nat.zero_div, Profile.step,zero_add,Profile.zero,sub_zero,score]
  constructor
  · intro i j k hk
    rw [val i k hk]
    exact ((D.prices degree a hd).anti j (Nat.zero_le _)).trans ((start j).trans_le (mx j))
  rw [(D.supports degree hd ha).value]
  change ∑ i ∈ m.toFinset, ∑ k ∈ range (m.count i), _ = _
  calc
    _ = ∑ i ∈ m.toFinset, (m.count i:ℝ) * D.score degree p := by
      apply sum_congr rfl
      intro i _
      rw [sum_congr rfl (fun k hk => val i k (mem_range.mp hk))]
      simp
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, card]

end Law
end Graviterra.Primary

#print axioms Graviterra.Primary.Profile.split
#print axioms Graviterra.Primary.Law.allocate
#print axioms Graviterra.Primary.Law.plentiful
