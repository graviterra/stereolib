import TetraStereo.Combinatorics.HexagonRealizeStrictData

/-!
# Positive clearance on a strip with an alternating interior

One-step XX and all two-step estimates use only the local rays. For
longer spans, the projection of each internal step is exactly one.
Only the initial and terminal steps can reduce this advance.
-/
namespace TetraStereo.Combinatorics.HexagonStrip.StrictPlan

noncomputable section
open scoped InnerProductSpace

variable {L : ℕ} {y u : ℕ → V} {n t : V}

def middle (y u : ℕ → V) (i : ℕ) := y i + (1/2:ℝ) • (u i - u (i+1))

def atSite (y u : ℕ → V) (t : V) (i : Site L) :=
  site (fun i => y i + t) (middle y u) (fun i => y i - t) i

private theorem scalar {p q : V} (hp : ‖p‖^2 = 1) (hq : ‖q‖^2 = 1) :
    ⟪p,q⟫_ℝ ≤ 1 := by
  have h := sq_nonneg ‖p-q‖
  rw [norm_sub_sq_real,hp,hq] at h
  linarith

private theorem detect {p q : V} {a : ℝ} (ha : 0 ≤ a) (hp : ‖p‖^2 < a^2)
    (h : a ≤ ⟪p,q⟫_ℝ) : 1 < ‖q‖ := by
  by_contra! he
  have hk : ‖p‖ < a := by nlinarith only [hp,ha]
  exact (not_lt.mpr (h.trans ((real_inner_le_norm p q).trans
    (mul_le_of_le_one_right (norm_nonneg p) he)))) hk

theorem projected_sq {p q : V} {a : ℝ} (ha : 0 ≤ a) (hp : 0 < ‖p‖^2)
    (hs : (8/3:ℝ)*‖p‖^2 ≤ a^2) (h : a ≤ ⟪p,q⟫_ℝ) : 8/3 ≤ ‖q‖^2 := by
  have hsq := pow_le_pow_left₀ ha (h.trans (real_inner_le_norm p q)) 2
  rw [mul_pow] at hsq
  exact le_of_mul_le_mul_right ((hs.trans hsq).trans_eq (mul_comm _ _)) hp

theorem adjacent_sq (h : StrictPlan L y u t n) (i : ℕ) (hi : i < L) :
    8/3 ≤ ‖middle y u (i+1) - middle y u i‖^2 := by
  apply projected_sq (p:=u (i+1)) (a:=5/3) (by norm_num)
    (by rw [h.unit _ (by omega)]; norm_num) (by rw [h.unit _ (by omega)]; norm_num)
  unfold middle
  rw [h.step i hi]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (u i) (u (i+1))]
  linarith only [h.unit (i+1) (by omega),h.adj i hi.le,h.adj (i+1) hi]

theorem adjacent (h : StrictPlan L y u t n) (i : ℕ) (hi : i < L) :
    1 < ‖middle y u (i+1) - middle y u i‖ := by
  nlinarith only [h.adjacent_sq i hi,norm_nonneg (middle y u (i+1) - middle y u i)]

theorem site_shift (y u : ℕ → V) (t p : V) (ho : ⟪p,t⟫_ℝ = 0) (i : Site L) :
    ⟪p,atSite y u t i⟫_ℝ = ⟪p,y i.1.val⟫_ℝ ∨
    ⟪p,atSite y u t i⟫_ℝ = ⟪p,y i.1.val⟫_ℝ +
      (⟪p,u i.1.val⟫_ℝ - ⟪p,u (i.1.val+1)⟫_ℝ)/2 := by
  unfold atSite site
  split_ifs
  · left; rw [inner_add_right,ho,add_zero]
  · right; unfold middle; rw [inner_add_right, real_inner_smul_right,inner_sub_right]; ring
  · left; rw [inner_sub_right,ho,sub_zero]

theorem gap_two_sq (h : StrictPlan L y u t n) (i j : Site L)
    (hj : i.1.val+2 = j.1.val) : 8/3 ≤ ‖atSite y u t j - atSite y u t i‖^2 := by
  let r := i.1.val
  have hr : r+2 ≤ L := by unfold r; omega
  let v := u (r+1) + u (r+2)
  have a := h.unit (r+1) (by omega)
  have b := h.unit (r+2) (by omega)
  have c := h.adj (r+1) (by omega)
  have hn : ‖v‖^2 = 8/3 := by unfold v; rw [norm_add_sq_real,a,b,c]; norm_num
  have ho : ⟪v,t⟫_ℝ = 0 := by
    unfold v
    rw [inner_add_left, h.orth _ (by omega), h.orth _ (by omega),add_zero]
  apply projected_sq (p:=v) (a:=8/3) (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
  have adv : ⟪v,y j.1.val⟫_ℝ = ⟪v,y r⟫_ℝ + 8/3 := by
    have hy : y j.1.val = y r + v := by
      rw [← hj]; change y (r+1+1) = _
      rw [h.step (r+1) (by omega), h.step r (by omega),add_assoc]
    rw [hy,inner_add_right,real_inner_self_eq_norm_sq,hn]
  have first : ⟪v,u r⟫_ℝ ≤ ⟪v,u (r+1)⟫_ℝ := by
    unfold v
    simp only [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (u r) (u (r+1)),
      real_inner_comm (u (r+1)) (u (r+2))]
    linarith only [a,c,h.adj r (by omega),scalar b (h.unit r (by omega))]
  have last : ⟪v,u (j.1.val+1)⟫_ℝ ≤ ⟪v,u j.1.val⟫_ℝ := by
    rw [← hj]; change ⟪v,u (r+2+1)⟫_ℝ ≤ ⟪v,u (r+2)⟫_ℝ
    unfold v
    simp only [inner_add_left,real_inner_self_eq_norm_sq]
    linarith only [b,c,h.adj (r+2) hr,scalar a (h.unit (r+2+1) (by omega))]
  rw [inner_sub_right]
  unfold r at adv first
  rcases site_shift y u t v ho i with h₁|h₁ <;> rcases site_shift y u t v ho j with h₂|h₂ <;>
    linarith only [adv,h₁,h₂,first,last]

private theorem singles (h : StrictPlan L y u t n) (i : ℕ) (hi : i ≤ L+1) :
    ⟪n,u i⟫_ℝ ≤ 5/4 := by
  have h₁ : ‖n‖ ≤ 5/4 := by nlinarith only [h.norm]
  have h₂ : ‖u i‖ ≤ 1 := by nlinarith only [h.unit i hi]
  exact (real_inner_le_norm n (u i)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁)

theorem center_line (h : StrictPlan L y u t n) (i : ℕ) (hi : 1 ≤ i) (hj : i < L) :
    ⟪n,y i⟫_ℝ = ⟪n,y 1⟫_ℝ + i - 1 := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [h.step i (by omega),inner_add_right,h.center (i+1) (by omega) hj,
      ih (by omega),Nat.cast_succ]
    ring

private theorem long_span (h : StrictPlan L y u t n) (hl : 5 ≤ L)
    (i j : ℕ) (hij : i+3 ≤ j) (hj : j ≤ L) :
    5/3 ≤ ⟪n,y j⟫_ℝ - ⟪n,y i⟫_ℝ := by
  have h0 : ⟪n,y 0⟫_ℝ ≤ ⟪n,y 1⟫_ℝ + 1/3 := by
    rw [h.step 0 (by omega),inner_add_right]
    linarith only [h.left]
  have hL : ⟪n,y L⟫_ℝ ≥ ⟪n,y 1⟫_ℝ + L - 2 - 1/3 := by
    have h' := h.step (L-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h'
    rw [h',inner_add_right,h.center_line (L-1) (by omega) (by omega),
      Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one]
    linarith only [h.right]
  have g : (i:ℝ) + 3 ≤ j := by exact_mod_cast hij
  have hh : (5:ℝ) ≤ L := by exact_mod_cast hl
  rcases eq_or_lt_of_le hj with rfl|hlt
  · by_cases he : i=0
    · subst i; linarith only [hh,h0,hL]
    rw [h.center_line i (by omega) (by omega)]
    linarith only [g,hL]
  · rw [h.center_line j (by omega) hlt]
    by_cases he : i=0
    · subst i; rw [Nat.cast_zero] at g; linarith only [h0,g]
    rw [h.center_line i (by omega) (by omega)]
    linarith only [g]

theorem gap (h : StrictPlan L y u t n) (hl : 5 ≤ L) (i j : Site L)
    (hij : i.1.val + 2 ≤ j.1.val) : 1 < ‖atSite y u t j - atSite y u t i‖ := by
  rcases eq_or_lt_of_le hij with he|hlt
  · nlinarith only [h.gap_two_sq i j he,norm_nonneg (atSite y u t j - atSite y u t i)]
  have h₁ : ⟪n,u i.1.val⟫_ℝ ≤ ⟪n,u (i.1.val+1)⟫_ℝ + 1/4 := by
    by_cases hi : i.1.val = 0
    · rw [hi]; linarith only [h.start]
    rw [h.center (i.1.val+1) (by omega) (by omega)]
    linarith only [h.singles i.1.val (by omega)]
  have h₂ : ⟪n,u (j.1.val+1)⟫_ℝ ≤ ⟪n,u j.1.val⟫_ℝ + 1/4 := by
    by_cases hj : j.1.val = L
    · rw [hj]; linarith only [h.finish]
    rw [h.center j.1.val (by omega) (by omega)]
    linarith only [h.singles (j.1.val+1) (by omega)]
  have adv := h.long_span hl i.1.val j.1.val (by omega) (by omega)
  apply detect (p:=n) (a:=17/12) (by norm_num) (by rw [h.norm]; norm_num)
  rw [inner_sub_right]
  rcases site_shift y u t n h.perp i with ha|ha <;> rcases site_shift y u t n h.perp j with hb|hb <;>
    linarith only [adv,ha,hb,h₁,h₂]

assert_kernel_only adjacent_sq
assert_kernel_only gap_two_sq
assert_kernel_only adjacent
assert_kernel_only gap

end

end TetraStereo.Combinatorics.HexagonStrip.StrictPlan
