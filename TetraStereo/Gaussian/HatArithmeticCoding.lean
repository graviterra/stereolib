import TetraStereo.Gaussian.ScalarDigits
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Graviterra — separating continuum many monomials with slow exponents

At depth n take as many binary prefix digits m as a single deterministic
size bound permits. Assign to each stream a distinct power of m+1 once
its prefix separates it from the finitely many competitors. Distinct
monomials have exponents separated by at least m+1. No real powers or
choices of a transcendence basis are needed.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coding

open Filter Function Graviterra.Dyadic

abbrev Stream := ℕ → Bool
abbrev Word := Stream →₀ ℕ

lemma radix {ι : Type} (s : Finset ι) (b : ℕ) (hb : 0 < b)
    (f p q : ι → ℕ) (hi : Set.InjOn f s)
    (hd : ∀ i ∈ s, p i < b ∧ q i < b)
    (he : ∑ i ∈ s, b^(f i) * p i = ∑ i ∈ s, b^(f i) * q i) :
    ∀ i ∈ s, p i = q i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hs,hl⟩ := s.exists_min_image f hne
    have divisible (r : ι → ℕ) : b^(f i+1) ∣ ∑ k ∈ s.erase i, b^(f k)*r k := by
      apply Finset.dvd_sum
      intro k hk
      obtain ⟨hne',hk'⟩ := Finset.mem_erase.mp hk
      have hlt := lt_of_le_of_ne (hl k hk') fun h => hne' (hi hk' hs h.symm)
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _
    rw [← Finset.add_sum_erase _ _ hs,← Finset.add_sum_erase _ (fun k => b^(f k)*q k) hs] at he
    have hp : p i = q i := by
      obtain ⟨u,hu⟩ := divisible p
      obtain ⟨v,hv⟩ := divisible q
      rw [hu,hv,pow_succ,mul_assoc,mul_assoc,← mul_add,← mul_add] at he
      have h' := congrArg (fun x => x % b) (Nat.eq_of_mul_eq_mul_left (pow_pos hb _) he)
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd i hs).1,
        Nat.mod_eq_of_lt (hd i hs).2] using h'
    rw [hp] at he
    have hrest := ih (s.erase i) (Finset.erase_ssubset hs)
      (hi.mono (Finset.erase_subset _ _)) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (Nat.add_left_cancel he)
    intro k hk
    by_cases e : k = i
    · exact e.symm ▸ hp
    exact hrest k (Finset.mem_erase.mpr ⟨e,hk⟩)

def budget (m : ℕ) := m * (m+1)^(2^m)
def level (n : ℕ) := Nat.findGreatest (fun m => budget m ≤ n) n

theorem fits (n : ℕ) : budget (level n) ≤ n :=
  Nat.findGreatest_spec (P := fun m => budget m ≤ n) (Nat.zero_le n) (by simp [budget])

theorem diverges : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (budget m)] with n hn hn'
  exact Nat.le_findGreatest hn hn'

def exponent (s : Stream) (n : ℕ) := (level n + 1) ^ (code s (level n) + 1)

theorem controlled (s : Stream) (n : ℕ) : level n * exponent s n ≤ n :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (code_lt s (level n)))).trans
    (fits n)

theorem distinct {s t : Stream} (h : s ≠ t) :
    ∀ᶠ n in atTop, code s (level n) ≠ code t (level n) := by
  have hn : integer s - integer t ≠ 0 := sub_ne_zero.mpr (integer_inj.ne h)
  obtain ⟨m,hm⟩ := witness hn
  rw [map_sub,sub_ne_zero] at hm
  filter_upwards [diverges.eventually (eventually_ge_atTop m)] with n hmn
  intro e
  apply hm
  change (code s m : Res m) = (code t m : Res m)
  rw [← code_mod s hmn,← code_mod t hmn,e]

def score (p : Word) (n : ℕ) := p.sum (fun s k => exponent s n * k)

lemma unequal {p q : Word} (h : p ≠ q) :
    ∀ᶠ n in atTop, score p n ≠ score q n := by
  classical
  let a := p.support ∪ q.support
  have hs : ∀ᶠ n in atTop, ∀ s ∈ a, ∀ t ∈ a,
      code s (level n) + 1 = code t (level n) + 1 → s = t := by
    refine a.eventually_all.mpr fun s _ => a.eventually_all.mpr fun t _ => ?_
    by_cases e : s = t
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [distinct e] with n hn
    exact fun he => (hn (Nat.succ.inj he)).elim
  have hd : ∀ᶠ n in atTop, ∀ s ∈ a, p s < level n+1 ∧ q s < level n+1 := by
    refine a.eventually_all.mpr fun s _ => ?_
    filter_upwards [diverges.eventually (eventually_ge_atTop (max (p s) (q s)))] with n hn
    exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans hn),
      Nat.lt_succ_of_le ((le_max_right _ _).trans hn)⟩
  filter_upwards [hs,hd] with n hn hn'
  intro he
  have hp : p.support ⊆ a := Finset.subset_union_left
  have hq : q.support ⊆ a := Finset.subset_union_right
  rw [score,score,p.sum_of_support_subset hp _ (fun _ _ => mul_zero _),
    q.sum_of_support_subset hq _ (fun _ _ => mul_zero _)] at he
  have hr := radix a (level n+1) (Nat.succ_pos _) (fun s => code s (level n)+1) p q
    (fun ⦃s⦄ s' ⦃t⦄ t' => hn s s' t t') hn' he
  apply h
  ext s
  by_cases e : s ∈ a
  · exact hr s e
  exact (Finsupp.notMem_support_iff.mp fun hs' => e (hp hs')).trans
    (Finsupp.notMem_support_iff.mp fun hs' => e (hq hs')).symm

lemma multiple (p : Word) (n : ℕ) : level n+1 ∣ score p n := by
  unfold score Finsupp.sum
  exact Finset.dvd_sum fun i _ =>
    dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _

theorem gap {p q : Word} (h : p ≠ q) :
    ∀ᶠ n in atTop, score p n + (level n+1) ≤ score q n ∨
      score q n + (level n+1) ≤ score p n := by
  filter_upwards [unequal h] with n he
  obtain ⟨a,ha⟩ := multiple p n
  obtain ⟨b,hb⟩ := multiple q n
  have hne : a ≠ b := by intro e; apply he; rw [ha,hb,e]
  rw [ha,hb,← Nat.mul_succ,← Nat.mul_succ]
  exact (lt_or_gt_of_ne hne).imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)

#print axioms radix
#print axioms diverges
#print axioms controlled
#print axioms gap

end Graviterra.Hat.Arithmetic.Coding
