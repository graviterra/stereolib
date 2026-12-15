import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# A signed distance coordinate on the full intersection of two spheres

Use the squared distance to a deterministic off-axis point, plus one, and
the sign of oriented volume. There are no divisions or square roots.
Zero volume belongs to the positive side. The code also covers tangency.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def pole (d : V) : V := if d 0 = 0 then !₂[1,0,0] else !₂[0,1,0]

theorem pole_off {d : V} (hd : d ≠ 0) : cp d (pole d) ≠ 0 := by
  intro h
  have h₁ := congrArg (fun x : V => x 1) h
  have h₂ := congrArg (fun x : V => x 2) h
  by_cases e : d 0 = 0
  · simp [pole,e,cp] at h₁ h₂
    apply hd
    ext i
    fin_cases i <;> simp [e,h₁,h₂]
  simp [pole,e,cp] at h₂

def signed (e x : V) (w : ℝ) : ℝ :=
  if 0 ≤ w then 1 + ‖x-e‖^2 else -(1 + ‖x-e‖^2)

def key (a b x : V) : ℝ :=
  signed (pole (b-a)) (x-a) (det (x-a) (b-a) (pole (b-a)))

theorem signed_equal {e x y : V} {u v : ℝ}
    (h : signed e x u = signed e y v) :
    ‖x-e‖^2 = ‖y-e‖^2 ∧ (0 ≤ u ↔ 0 ≤ v) := by
  unfold signed at h
  split_ifs at h with hu hv hv
  · exact ⟨by linarith,iff_of_true hu hv⟩
  · linarith [sq_nonneg ‖x-e‖,sq_nonneg ‖y-e‖]
  · linarith [sq_nonneg ‖x-e‖,sq_nonneg ‖y-e‖]
  · exact ⟨by linarith,iff_of_false hu hv⟩

private theorem perp {x y d : V} (hx : ‖x‖^2 = ‖y‖^2)
    (hd : ‖x-d‖^2 = ‖y-d‖^2) : ⟪x-y,d⟫_ℝ = 0 := by
  rw [norm_sub_sq_real,norm_sub_sq_real] at hd
  rw [inner_sub_left]
  linarith

private theorem same_side {x y n : V} (hx : ‖x‖^2 = ‖y‖^2)
    (hn : 0 ≤ ⟪n,x⟫_ℝ ↔ 0 ≤ ⟪n,y⟫_ℝ) {t : ℝ} (ht : x-y = t • n) : x = y := by
  have h : ⟪x-y,x+y⟫_ℝ = 0 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_comm y x,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith
  rw [ht,real_inner_smul_left,inner_add_right] at h
  rcases mul_eq_zero.mp h with z|z
  · rw [z,zero_smul] at ht
    exact sub_eq_zero.mp ht
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪x-y,x-y⟫_ℝ = t * (⟪n,x⟫_ℝ-⟪n,y⟫_ℝ) := by
      rw [← inner_sub_right,← real_inner_smul_left,← ht]
    _ = 0 := by
      by_cases u : 0 ≤ ⟪n,x⟫_ℝ
      · rw [show ⟪n,x⟫_ℝ - ⟪n,y⟫_ℝ = 0 by linarith [hn.mp u],mul_zero]
      linarith [mt hn.mpr u]

theorem key_injective {a b x y : V} (hab : b ≠ a)
    (ha : ‖x-a‖^2 = ‖y-a‖^2) (hb : ‖x-b‖^2 = ‖y-b‖^2)
    (h : key a b x = key a b y) : x = y := by
  obtain ⟨hp,hs⟩ := signed_equal h
  have hd := sub_ne_zero.mpr hab
  have hb' : ‖(x-a)-(b-a)‖^2 = ‖(y-a)-(b-a)‖^2 := by
    rwa [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  have H : cp (cp (b-a) (pole (b-a))) ((x-a)-(y-a)) = 0 := by
    rw [show ∀ p q : V, cp p q = -cp q p from by
      intro p q; ext i; fin_cases i <;> simp [cp] <;> ring]
    rw [triple_cp,perp ha hp,perp ha hb',zero_smul,zero_smul,sub_self,neg_zero]
  obtain ⟨t,ht⟩ := Hinge.parallel_of_normal_zero (pole_off hd) H
  rw [← Hinge.normal_dot,← Hinge.normal_dot] at hs
  exact sub_left_inj.mp (same_side ha hs ht)

assert_kernel_only pole_off
assert_kernel_only key_injective
end
end TetraStereo.Combinatorics.Universal.Packing
