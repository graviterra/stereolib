import TetraStereo.Replication.MarginBinomial
import TetraStereo.Replication.MarginCube
import TetraStereo.Replication.MarginEntropy

/-!
# Realizing a margin gap with sign rows

Choose one exceptional coordinate and half a count everywhere else.
Every frequency affordable through N is far from this center. The same
sign cover is used independently of the budget.
-/

noncomputable section
namespace Replication.Margin
open Finset
variable {β : Type*} [Fintype β] [DecidableEq β]

private lemma many_large (y : β → ℝ) (j₀ : β) (hy : ∑ j, y j = 0) {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ j, j ≠ j₀ → t ≤ |y j|) :
    2 * (↑(Fintype.card β / 2 : ℕ) : ℝ) * t ≤ ∑ j, |y j| := by
  let S := univ.erase j₀
  let P (j : β) := 0 ≤ y j
  let A := S.filter P
  let B := S.filter fun j => ¬ P j
  have hc : A.card + B.card = Fintype.card β - 1 := by
    unfold A B
    rw [card_filter_add_card_filter_not]
    simp [S, card_erase_of_mem]
  have large (U : Finset β) (f : β → ℝ) (hf : ∑ j, f j = 0)
      (hu : Fintype.card β / 2 ≤ U.card) (hu' : ∀ j ∈ U, t ≤ |y j| ∧ f j = |y j|)
      (hn : ∀ j, 0 ≤ |y j| + f j) :
      2 * (↑(Fintype.card β / 2 : ℕ) : ℝ) * t ≤ ∑ j, |y j| := by
    have hle : (∑ _j ∈ U, 2*t) ≤ ∑ j, (|y j| + f j) :=
      le_trans (sum_le_sum (show ∀ j ∈ U, 2*t ≤ |y j| + f j from fun j hj => by
        rw [(hu' j hj).2]; linarith only [(hu' j hj).1]))
        (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun j _ _ => hn j))
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, hf, add_zero] at hle
    have huℝ := (Nat.cast_le (α := ℝ)).mpr hu
    linarith only [hle,mul_le_mul_of_nonneg_right huℝ ht]
  by_cases h : Fintype.card β / 2 ≤ A.card
  · apply large A y hy h
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact ⟨hl j (mem_erase.mp hj).1, (abs_of_nonneg hp).symm⟩
    intro j
    linarith [neg_le_abs (y j)]
  · apply large B (fun j => -y j) (by simp [hy]) (by omega)
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact ⟨hl j (mem_erase.mp hj).1, (abs_of_neg (lt_of_not_ge hp)).symm⟩
    intro j
    linarith [le_abs_self (y j)]

private lemma center (N : ℕ) (hN : 0 < N) (hd : Fintype.card β ≤ 2*N+1)
    (j₀ : β) :
    ∃ w : β → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ j, j ≠ j₀ → 2*N*w j = 1 := by
  let c := 1 - (Fintype.card β : ℝ) / (2*N)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun j => 1/(2*N : ℝ) + (if j = j₀ then c else 0), ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · unfold c
      have h : (Fintype.card β : ℝ) ≤ 2*N+1 := by exact_mod_cast hd
      field_simp
      linarith
    positivity
  · simp [sum_add_distrib, c]
    ring
  intro j hj
  simp only [if_neg hj, add_zero]
  field_simp

/-- A single real center works for every shorter denominator. -/
theorem distance_through [Nonempty β] {N : ℕ} (hN : 0 < N) (hd : Fintype.card β ≤ 2*N+1) :
    ∃ w : β → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ (n : ℕ) (p : β → ℕ), n ≤ N → ∑ j, p j = n →
      (↑(Fintype.card β / 2 : ℕ) : ℝ)*n ≤ N * ∑ j, |(p j : ℝ) - n*w j| := by
  obtain ⟨j₀⟩ := ‹Nonempty β›
  obtain ⟨w,hw,hs,hj⟩ := center N hN hd j₀
  refine ⟨w,hw,hs,fun n p hn hp => ?_⟩
  let y (j : β) := 2*(N : ℝ)*((p j : ℝ) - n*w j)
  have hy : ∑ j, y j = 0 := by
    simp only [y, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum, hp, hs, mul_one, sub_self, mul_zero]
  have hl (j : β) (hj' : j ≠ j₀) : (n : ℝ) ≤ |y j| := by
    unfold y
    rw [mul_sub, mul_left_comm _ (n : ℝ), hj j hj', mul_one]
    rcases Nat.eq_zero_or_pos (p j) with hz|hz
    · simp [hz]
    apply le_trans _ (le_abs_self _)
    have h1 : (1 : ℝ) ≤ p j := by exact_mod_cast hz
    have h2 : (n : ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  have he := many_large y j₀ hy (Nat.cast_nonneg n) hl
  simp only [y, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), abs_of_pos (by norm_num : (0:ℝ)<2),
    ← mul_sum] at he
  linarith only [he]

variable [Nonempty β]

/-- At the center every row has score zero. On every word of positive
length at most N a row reaches G/N per copy. -/
def Through {m : ℕ} (v : Fin m → β → ℝ) (N : ℕ) (G : ℝ) : Prop :=
  (∃ w : β → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∀ i, ∑ j, v i j * w j = 0) ∧
  ∀ (n : ℕ) (p : β → ℕ), 0 < n → n ≤ N → ∑ j, p j = n →
    ∃ i, G * n ≤ N * ∑ j, v i j * (p j : ℝ)

omit [Nonempty β] [DecidableEq β] in
theorem Through.forced {N m : ℕ} {G : ℝ} {v : Fin m → β → ℝ} (ht : Through v N G)
    (hN : 0 < N) : ForcedLoss v N G := by
  obtain ⟨⟨w,hw,hs,hc⟩,h⟩ := ht
  refine ⟨w,0,hw,hs,fun i => (hc i).le, fun p hp => ?_⟩
  obtain ⟨i,hi⟩ := h N p hN (le_refl N) hp
  refine ⟨i, ?_⟩
  rw [mul_zero,zero_add]
  rw [mul_comm G] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

private def row (S : Finset β) (w : β → ℝ) (j : β) : ℝ :=
  (sign S j - ∑ l, sign S l*w l)/2

omit [Nonempty β] in
private lemma row_eq (S : Finset β) (w p : β → ℝ) (n : ℝ) (hp : ∑ j, p j = n) :
    2*(∑ j, row S w j * p j) = ∑ j, sign S j * (p j - n*w j) := by
  rw [mul_sum]
  simp only [row, show ∀ a b : ℝ, 2 * (a/2 * b) = a*b from fun a b => by ring,
    sub_mul, mul_sub, mul_left_comm _ n, sum_sub_distrib, ← mul_sum, hp]
  ring

/-- At these parameters there is a unit-range table on the original
number of probes giving the stated gap through the entire budget. -/
theorem margin_construction {N m R k h : ℕ} {x z : ℝ}
    (hN : 0 < N) (hd : Fintype.card β ≤ 2*N+1) (hd' : 2 ≤ Fintype.card β)
    (hx : 0 ≤ x) (hz : z < 1) (hz' : 0 ≤ z) (hR : 0 < R)
    (hl : (Fintype.card β : ℝ) ≤ (z-x)*R)
    (hh : FewErrors (Fintype.card β) k h z)
    (hn : (2*R+1)^Fintype.card β * (2^Fintype.card β - h)^m < (2^Fintype.card β)^m) :
    ∃ v : Fin m → β → ℝ, UnitRange v ∧ Through v N (x*(↑(Fintype.card β / 2 : ℕ) : ℝ)/2) := by
  obtain ⟨w,hw,hs,dist⟩ := distance_through hN hd
  obtain ⟨C,hC⟩ := cube_cover (β := β) hz hz' hR hl hh hn
  refine ⟨fun i => row (C i) w, ?_, ⟨w,hw,hs,?_⟩, ?_⟩
  · intro i j l
    have a := (abs_le.mp (sign_abs (C i) j).le).2
    have b := (abs_le.mp (sign_abs (C i) l).le).1
    dsimp only [row]
    linarith only [a,b]
  · intro i
    have he := row_eq (C i) w w 1 hs
    simp only [one_mul, sub_self, mul_zero, sum_const_zero] at he
    linarith only [he]
  intro n p hp hn' he
  have hb := dist n p hn' he
  have hd2 : 0 < Fintype.card β / 2 := by omega
  have hy : 0 < ∑ j, |(p j : ℝ) - n*w j| := by
    have hp' := lt_of_lt_of_le (by positivity) hb
    exact pos_of_mul_pos_right hp' (Nat.cast_nonneg N)
  obtain ⟨i,hi⟩ := hC (fun j => (p j : ℝ) - n*w j) hy
  refine ⟨i, ?_⟩
  unfold hits at hi
  rw [← row_eq (C i) w (fun j => (p j : ℝ)) (n : ℝ) (by rw [← Nat.cast_sum, he])] at hi
  linarith only [mul_le_mul_of_nonneg_left hb hx,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) N)]

/-- Matching entropy scale with an explicit polynomial prefactor, uniformly
for every budget N with d ≤ 2N+1. All shorter words are blocked too. -/
theorem entropy_construction {N m : ℕ} {x : ℝ} (hN : 0 < N)
    (hd : Fintype.card β ≤ 2*N+1) (hx : 0 ≤ x) (hx' : 8 ≤ (Fintype.card β : ℝ)*(1-x))
    (hm : 8*(Fintype.card β : ℝ)^9 * Real.exp (Fintype.card β * rate x) < m) :
    ∃ v : Fin m → β → ℝ, UnitRange v ∧ Through v N (x*Fintype.card β/4) := by
  obtain ⟨u,hu,hu',hux,hmu⟩ := odd_adjust (m := m) hx hx' hm
  obtain ⟨k,h,z,hz,hz',hl,hh,hn⟩ := cover_parameters hu hu' hmu
  have hd' : 2 ≤ Fintype.card β := by
    have hr : 2 ≤ (Fintype.card β : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card β)]
    exact_mod_cast hr
  obtain ⟨v,hv,hc,hp⟩ := margin_construction (R := (Fintype.card β)^2) (m := m) hN hd hd' hu hz hz'
    (by positivity) hl hh hn
  refine ⟨v,hv,hc,fun n p hn' hn'' he => ?_⟩
  obtain ⟨i,hi⟩ := hp n p hn' hn'' he
  exact ⟨i,(mul_le_mul_of_nonneg_right hux (Nat.cast_nonneg n)).trans hi⟩

#print axioms distance_through
#print axioms Through.forced
#print axioms margin_construction
#print axioms entropy_construction
end Replication.Margin
