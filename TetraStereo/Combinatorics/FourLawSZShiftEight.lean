import TetraStereo.Combinatorics.FourLawSZShiftRaw

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

theorem Gap.common (g : Gap X Y 2 4) :
    S X 2 = S Y 2 ∧ S X 3 = S Y 3 ∧ S X 4 = S Y 4 ∧ S X 6 = S Y 6 := by
  have s2 := congrFun g.pairs 2
  have s3 : C X 2 = C Y 2 := sub_eq_zero.mp (g.minusC.1 2 (by decide))
  have s4 := congrFun g.pairs 4
  have s6 := congrFun g.pairs 6
  have nz := mul_ne_zero g.two g.toAligned.nz
  rw [B_two g.cx,B_two g.cy,← g.size] at s2
  have e2 := mul_left_cancel₀ nz s2
  rw [expandC2 g.cx,expandC2 g.cy,← g.size] at s3
  have e3 := mul_left_cancel₀ nz s3
  rw [expandB4 g.cx,expandB4 g.cy,← g.size,e2] at s4
  have e4 := mul_left_cancel₀ nz (add_right_cancel s4)
  rw [expandB6 g.cx,expandB6 g.cy,← g.size,e2,e3,e4] at s6
  exact ⟨e2,e3,e4,mul_left_cancel₀ nz (add_right_cancel (sub_left_inj.mp s6))⟩

def residual (X : Finset (ZMod p)) : ZMod p :=
  2 * (X.card : ZMod p)^2 * Vdm X + 12 * X.card * C X 4 * C X 6 -
    3 * X.card * B X 4 * B X 8 - 180 * S X 2 * (C X 4)^2

set_option maxHeartbeats 800000 in
theorem Gap.residual (g : Gap X Y 2 4) : Midpoint.residual X = Midpoint.residual Y := by
  obtain ⟨e2,e3,e4,e6⟩ := g.common
  unfold Midpoint.residual
  rw [expandVdm g.cx, expandC4 g.cx, expandC6 g.cx, expandB4 g.cx, expandB8 g.cx,
      expandVdm g.cy, expandC4 g.cy, expandC6 g.cy, expandB4 g.cy, expandB8 g.cy,
      e2,e3,e4,e6,g.size]
  ring

theorem Gap.boundary (g : Gap X Y 2 4) (four : B X 4 ≠ 0)
    (ten : Visible X Y 10) (twelve : Visible X Y 12) (vand : Vdm X = Vdm Y) : False := by
  have d4 : D X 4 = D Y 4 := g.early (by decide)
  have sq : C X 4*C X 4 = C Y 4*C Y 4 := anchors g.toAligned ten d4 d4
  have residual_eq := g.residual
  unfold Midpoint.residual at residual_eq
  rw [vand,g.size,g.pairs,g.common.1,pow_two (C X 4),sq,←pow_two] at residual_eq
  have six : (12:ZMod p) ≠ 0 := by
    have h : 3 < p := by have := g.bound;have := g.high;omega
    have n : (3:ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne,ZMod.natCast_eq_zero_iff]
      exact fun d => h.not_ge (Nat.le_of_dvd (by decide) d)
    rw [show (12:ZMod p) = 2*2*3 by ring]
    exact mul_ne_zero (mul_ne_zero g.two g.two) n
  have same : C X 4*C X 6 = C Y 4*C Y 6 := by
    have nz := mul_ne_zero six g.toAligned.nz
    rw [g.size] at nz
    apply mul_left_cancel₀ nz
    linear_combination residual_eq
  have eq := mixed g.pairs 4 6 twelve
  rw [same,sub_self,mul_zero,d4,sub_self,mul_zero,add_zero] at eq
  exact g.firstD.2 ((mul_eq_zero.mp eq).resolve_left four)

theorem Vdm_refl (X : Finset (ZMod p)) : Vdm (refl X) = Vdm X := by
  unfold Vdm refl
  simp only [sum_image (Function.Injective.injOn neg_injective)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [show -a - -b = -(a-b) by ring, show -b - -c = -(b-c) by ring,
      show -c - -a = -(c-a) by ring]
  simp only [Even.neg_pow (show Even 4 by exact ⟨2,rfl⟩)]

theorem recover_boundary (a : Aligned X Y) (two : B X 2 ≠ 0) (four : B X 4 ≠ 0)
    (six : Visible X Y 6) (vand : 8 ≤ 2*X.card → ¬ Visible X Y 8 → Vdm X = Vdm Y)
    (cover : ∀ n, Even n → 8 ≤ n → n ≤ 2*X.card → ¬ Visible X Y n →
      Visible X Y (n+2) ∧ Visible X Y (n+4)) : X = Y ∨ X = refl Y := by
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have lift (n : ℕ) (h : Visible X Y n) : Visible X Z n := by
    rcases hz with h₁|h₁
    · rw [h₁]; exact h
    · rw [h₁]; exact visible_refl _ _ h
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by exact ⟨1,rfl⟩)
  have miss := g.missing
  have ns : r+j+2 ≠ 6 := fun e => miss (e.symm ▸ lift _ six)
  have low := g.low
  have ord := g.order
  have high := g.high
  obtain ⟨u,hu⟩ := g.evenU
  obtain ⟨v,hv⟩ := g.evenV
  obtain ⟨p2,p4⟩ := cover _ ev (by omega) (by omega) (fun h => miss (lift _ h))
  by_cases large : 10 ≤ r+j+2
  · exact g.neighbors two four large (lift _ p2) (lift _ p4)
  have er : r = 2 := by omega
  have ej : j = 4 := by omega
  rw [er,ej] at g p2 p4 miss
  apply g.boundary four (lift _ p2) (lift _ p4)
  have e := vand (by omega) (fun h => miss (lift _ h))
  rcases hz with e'|e'
  · rw [e']; exact e
  · rw [e',Vdm_refl]; exact e

assert_kernel_only Gap.boundary
assert_kernel_only recover_boundary

end
end TetraStereo.Four.Midpoint
