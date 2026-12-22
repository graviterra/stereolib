import TetraStereo.Engine.RingRotorSplitProfileNewCost
import TetraStereo.Engine.RingRotorSplitSwitchBounds
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Block comparison in global units

Each block of the observation record acts on the continuation between
the two opposite orders of its direct and reciprocal contributions.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block
open Response

/-- Bounds between globally normalized information x at the start
and y at the end of a block. The reciprocal sum q includes the variance. -/
structure Stage (W q x y : ℝ) : Prop where
  w : 0 ≤ W
  q₀ : 0 ≤ q
  tail : 0 ≤ y
  lo : shunt q (W+y) ≤ x
  hi : x ≤ W+shunt q y

variable {A B C p q r x y z t : ℝ}

theorem Stage.first (h : Stage A p x y) : 0 ≤ x :=
  (Response.nonneg h.q₀ (add_nonneg h.w h.tail)).trans h.lo

theorem Stage.chain (h : Stage A p x y) (g : Stage B q y z) :
    Stage (A+B) (p+q) x z := by
  refine ⟨add_nonneg h.w g.w,add_nonneg h.q₀ g.q₀,g.tail,?_,?_⟩
  · rw [add_assoc,← join h.q₀ g.q₀ (add_nonneg h.w (add_nonneg g.w g.tail))]
    exact (mono h.q₀ (Response.nonneg g.q₀ (add_nonneg h.w (add_nonneg g.w g.tail)))
      ((Response.add_le g.q₀ h.w (add_nonneg g.w g.tail)).trans
        (add_le_add le_rfl g.lo))).trans h.lo
  · rw [add_assoc,← join h.q₀ g.q₀ g.tail]
    exact h.hi.trans (add_le_add le_rfl ((mono h.q₀ h.tail g.hi).trans
      (Response.add_le h.q₀ g.w (Response.nonneg g.q₀ g.tail))))

theorem Stage.direct (h : Stage A p x y) : shunt p A ≤ x :=
  (mono h.q₀ h.w (le_add_of_nonneg_right h.tail)).trans h.lo

theorem Stage.reciprocal (h : Stage A p x y) (hp : 0 < p) : x ≤ A+p⁻¹ := by
  refine h.hi.trans (add_le_add le_rfl ?_)
  have hy := h.tail
  rw [shunt,div_le_iff₀ (by positivity),mul_add,← mul_assoc,inv_mul_cancel₀ hp.ne']
  linarith [inv_pos.mpr hp]

theorem rise (a : Stage A p x y) (b : Stage B q y z) (c : Stage C r z t)
    (hq : 0 < q) :
    shunt p (A + shunt (q+r) C) ≤ x ∧ x ≤ A+B+q⁻¹ := by
  have bc := b.chain c
  have hl := (mono bc.q₀ c.w (le_add_of_nonneg_left b.w)).trans bc.direct
  refine ⟨(mono a.q₀ (add_nonneg a.w (Response.nonneg bc.q₀ c.w))
    (add_le_add le_rfl hl)).trans a.lo,?_⟩
  have hle : shunt p y ≤ y :=
    div_le_self a.tail (le_add_of_nonneg_right (mul_nonneg a.q₀ a.tail))
  rw [add_assoc]
  exact a.hi.trans (add_le_add le_rfl (hle.trans (b.reciprocal hq)))

theorem fall (a : Stage A p x y) (b : Stage B q y z) (c : Stage C r z t)
    (hr : 0 < r) :
    shunt (p+q) B ≤ x ∧ x ≤ A+shunt p (B+C+r⁻¹) := by
  have ab := a.chain b
  refine ⟨(mono ab.q₀ b.w (le_add_of_nonneg_left a.w)).trans ab.direct,?_⟩
  have hle : shunt q z ≤ z :=
    div_le_self b.tail (le_add_of_nonneg_right (mul_nonneg b.q₀ b.tail))
  rw [add_assoc B]
  exact a.hi.trans (add_le_add le_rfl (mono a.q₀ a.tail (b.hi.trans
    (add_le_add le_rfl (hle.trans (c.reciprocal hr))))))

variable {a e : ℝ} {S : ℕ → ℝ} {i j : ℕ}

def direct (a : ℝ) (S : ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ Finset.Ico i j, (exp (S (k+1))+a*exp (S k))^2

def resistance (S : ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ Finset.Ico i j, exp (-(2*S (k+1)))

theorem direct_pos (ha : 0 ≤ a) (S : ℕ → ℝ) (hij : i < j) : 0 < direct a S i j :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hij⟩⟩

theorem resistance_pos (S : ℕ → ℝ) (hij : i < j) : 0 < resistance S i j :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hij⟩⟩

private theorem step (ha : 0 ≤ a) (he : 0 ≤ e) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hy : 0 ≤ y) :
    Stage ((v+a*u)^2) (e/v^2) (u^2*Bridge.step a e (v/u) y) (v^2*y) := by
  have hr : 0 < v/u := div_pos hv hu
  have hr' : u^2*(v/u)^2 = v^2 := by field_simp
  have hr'' : u^2*(v/u+a)^2 = (v+a*u)^2 := by field_simp
  have hb := local_bounds ha he hr hy
  have lo := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg u)
  have hi := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg u)
  rw [rescale hu,div_div, mul_comm ((v/u)^2),hr',mul_add,hr'',
    ← mul_assoc,hr'] at lo
  rw [mul_add,hr'',← mul_assoc,hr',rescale hv] at hi
  exact ⟨sq_nonneg _,by positivity,by positivity,lo,hi⟩

theorem stages (ha : 0 ≤ a) (he : 0 ≤ e) (S : ℕ → ℝ) (Y : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ Y n) (hij : i ≤ j)
    (hs : ∀ k < j, Y k = Bridge.step a e (exp (S (k+1)-S k)) (Y (k+1))) :
    Stage (direct a S i j) (e*resistance S i j)
      (exp (S i)^2*Y i) (exp (S j)^2*Y j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hp := mul_nonneg (sq_nonneg (exp (S i))) (hn i)
    simp only [direct,resistance,Finset.Ico_self,Finset.sum_empty,mul_zero]
    exact ⟨le_rfl,le_rfl,hp,by simp [shunt],by simp [shunt]⟩
  | succ j hj ih =>
    have h := step ha he (exp_pos (S j)) (exp_pos (S (j+1))) (hn (j+1))
    rw [← exp_sub,← hs j (Nat.lt_succ_self j)] at h
    have h' := (ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))).chain h
    simp only [direct,resistance,Finset.sum_Ico_succ_top hj,mul_add,exp_neg,
      two_mul,exp_add,← sq,← div_eq_mul_inv] at h' ⊢
    exact h'

assert_kernel_only rise
assert_kernel_only fall
assert_kernel_only stages
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
