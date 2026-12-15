import TetraStereo.KernelOnly
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # A tight linear upper bound from a one-sided stability estimate

The feasible set of (measurement, target) need only be convex and
contain zero, the reference and its double. It need not be closed.
The separating functional preserves the proposed error constant exactly.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def above (a : E) (b K : ℝ) := {p : E × ℝ | b + K * ‖p.1 - a‖ < p.2}

theorem convex_above (a : E) (b : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    Convex ℝ (above a b K) := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy r s hr hs hsum
  change b + K * ‖x-a‖ < u at hx
  change b + K * ‖y-a‖ < v at hy
  change b + K * ‖r • x + s • y - a‖ < r * u + s * v
  have eq : r • x + s • y - a = r • (x-a) + s • (y-a) := by
    calc
      _ = r • x + s • y - (r+s) • a := by rw [hsum,one_smul]
      _ = _ := by module
  have le := norm_add_le (r • (x-a)) (s • (y-a))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs] at le
  rw [eq]
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left le hk))
  have l := mul_le_mul_of_nonneg_left hx.le hr
  have m := mul_le_mul_of_nonneg_left hy.le hs
  rcases hr.eq_or_lt with h|h
  · have e : s = 1 := by linarith
    rw [← h,e]
    linarith
  linarith only [mul_lt_mul_of_pos_left hx h,m,congrArg (fun t => b*t) hsum]

def tight (S : Set (E × ℝ)) (a : E) (b K : ℝ) (w : E →ₗ[ℝ] ℝ) : Prop :=
  w a = b ∧ (∀ x, |w x| ≤ K * ‖x‖) ∧ ∀ p ∈ S, p.2 ≤ w p.1

theorem support {S : Set (E × ℝ)} {a : E} {b K : ℝ}
    (hc : Convex ℝ S) (hz : 0 ∈ S) (h : (a,b) ∈ S) (hd : (a,b) + (a,b) ∈ S)
    (hk : 0 ≤ K) (limit : ∀ p ∈ S, p.2 ≤ b + K * ‖p.1 - a‖) :
    ∃ w, tight S a b K w := by
  have ho : IsOpen (above a b K) :=
    isOpen_lt (continuous_const.add (continuous_const.mul
      (continuous_fst.sub continuous_const).norm)) continuous_snd
  have dis : Disjoint (above a b K) S :=
    disjoint_left.mpr fun _ h1 h2 => (limit _ h2).not_gt h1
  obtain ⟨f,c,bad,good⟩ := geometric_hahn_banach_open (convex_above a b hk) ho hc dis
  let u : E →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  let s := -f (0,1)
  have rep (x : E) (y : ℝ) : f (x,y) = u x - s*y := by
    have e : (x,y) = (x,(0:ℝ)) + y • ((0,1) : E × ℝ) := by simp
    rw [e,map_add,map_smul,smul_eq_mul]
    change u x + y * f (0,1) = _
    unfold s
    ring
  have ha := good _ h
  have hi := bad (a,b+1) (by simp [above])
  rw [rep] at ha hi
  have pos : 0 < s := by linarith only [ha,hi]
  have major (x : E) : u x - c ≤ (b + K * ‖x-a‖) * s := by
    rw [← div_le_iff₀ pos]
    by_contra! e
    have t := bad (x,(u x-c)/s) e
    rw [rep,mul_div_cancel₀ _ pos.ne'] at t
    linarith
  have atA := major a
  rw [sub_self,norm_zero] at atA
  have z := good 0 hz
  rw [map_zero] at z
  have dbl := good _ hd
  rw [map_add,rep] at dbl
  have zero : c = 0 := by linarith only [z,ha,dbl,atA]
  subst c
  have touch : u a = b*s := by linarith only [atA,ha]
  let w := s⁻¹ • u
  have eq (x : E) : w x = u x / s := by simp [w,div_eq_mul_inv,mul_comm]
  have one (x : E) : w x ≤ K * ‖x‖ := by
    rw [eq,div_le_iff₀ pos]
    have t := major (x+a)
    rw [add_sub_cancel_right,map_add,touch] at t
    linarith only [t]
  refine ⟨w,by rw [eq,touch,mul_div_cancel_right₀ _ pos.ne'],?_,?_⟩
  · intro x
    have m := one (-x)
    rw [map_neg,norm_neg] at m
    exact abs_le.mpr ⟨by linarith only [m],one x⟩
  rintro ⟨x,y⟩ mem
  have g := good _ mem
  rw [rep] at g
  change y ≤ w x
  rw [eq,le_div_iff₀ pos]
  linarith only [g]

theorem support_iff {S : Set (E × ℝ)} {a : E} {b K : ℝ}
    (hc : Convex ℝ S) (hz : 0 ∈ S) (h : (a,b) ∈ S) (hd : (a,b) + (a,b) ∈ S)
    (hk : 0 ≤ K) :
    (∀ p ∈ S, p.2 ≤ b + K * ‖p.1 - a‖) ↔ ∃ w, tight S a b K w := by
  refine ⟨support hc hz h hd hk,?_⟩
  rintro ⟨w,ha,hn,major⟩ p hp
  have le := (abs_le.mp (hn (p.1-a))).2
  rw [map_sub,ha] at le
  linarith only [le,major p hp]

assert_kernel_only convex_above
assert_kernel_only support
assert_kernel_only support_iff
end TetraStereo.Combinatorics.Universal.Choice.Dual
