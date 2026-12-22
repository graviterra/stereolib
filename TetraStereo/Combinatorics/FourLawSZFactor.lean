import TetraStereo.KernelOnly
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Real four-point factorization, over any field. -/
namespace TetraStereo.Four.Rotate
noncomputable section

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- A nonzero restriction to the kernel of the real triple difference. -/
def Live (D U : W →ₗ[K] K) := ∃ w, D w = 0 ∧ U w ≠ 0

variable {D U V X Y : W →ₗ[K] K} {c : K}

theorem split_zero
    (q : ∀ w, D w = 0 → X w * Y w = c * (U w * V w)) :
    (∀ w, D w = 0 → U w = 0 → X w = 0) ∨
    (∀ w, D w = 0 → U w = 0 → Y w = 0) := by
  by_cases h : ∀ w, D w = 0 → U w = 0 → X w = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨x, dx, ux, xx⟩ := h
  have yx : Y x = 0 := (mul_eq_zero.mp (by simpa [ux] using q x dx :
    X x * Y x = 0)).resolve_left xx
  right
  intro w dw uw
  by_contra yw
  have xw : X w = 0 := (mul_eq_zero.mp (by simpa [uw] using q w dw :
    X w * Y w = 0)).resolve_right yw
  have e := q (x+w) (by simp [dx,dw])
  simp [xw,yx,ux,uw,xx,yw] at e

theorem lift_kernel (nd : ∃ w, D w ≠ 0)
    (h : ∀ w, D w = 0 → X w = 0) : ∃ b : K, ∀ w, X w = b * D w := by
  obtain ⟨t,ht⟩ := nd
  refine ⟨X t / D t,fun w => ?_⟩
  have z := h (D t • w - D w • t) (by simp [mul_comm])
  simp only [map_sub,map_smul,smul_eq_mul] at z
  field_simp
  linear_combination z

theorem lift_two (nd : ∃ w, D w ≠ 0) (hu : Live D U)
    (h : ∀ w, D w = 0 → U w = 0 → X w = 0) :
    ∃ a b : K, ∀ w, X w = a * U w + b * D w := by
  obtain ⟨u,du,uu⟩ := hu
  let a := X u / U u
  have z : ∀ w, D w = 0 → (X - a • U) w = 0 := by
    intro w dw
    have e := h (U u • w - U w • u) (by simp [dw,du]) (by simp [mul_comm])
    simp only [map_sub,map_smul,smul_eq_mul] at e
    change X w - a * U w = 0
    unfold a
    field_simp
    linear_combination e
  obtain ⟨b,hb⟩ := lift_kernel nd z
  exact ⟨a,b,fun w => sub_eq_iff_eq_add'.mp (hb w)⟩

theorem cancel_factor (hu : Live D U)
    (h : ∀ w, D w = 0 → U w * V w = 0) :
    ∀ w, D w = 0 → V w = 0 := by
  obtain ⟨u,du,uu⟩ := hu
  have vu := (mul_eq_zero.mp (h u du)).resolve_left uu
  intro w dw
  rcases mul_eq_zero.mp (h w dw) with uw | vw
  · have e := h (w+u) (by simp [dw,du])
    simpa [uw,vu,uu] using e
  exact vw

def AffinePair (D U V X Y : W →ₗ[K] K) (c : K) : Prop :=
  ∃ a b e f : K, a * e = c ∧ (∀ w, X w = a * U w + b * D w) ∧
    (∀ w, Y w = e * V w + f * D w)

theorem oriented (nd : ∃ w, D w ≠ 0) (hu : Live D U) (hv : Live D V)
    (hc : c ≠ 0) (q : ∀ w, D w = 0 → X w * Y w = c * (U w * V w))
    (h : ∀ w, D w = 0 → U w = 0 → X w = 0) :
    AffinePair D U V X Y c := by
  obtain ⟨a,b,hx⟩ := lift_two nd hu h
  have hy : ∀ w, D w = 0 → (a • Y - c • V) w = 0 := by
    apply cancel_factor hu
    intro w dw
    change U w * (a * Y w - c * V w) = 0
    have en := q w dw
    rw [hx,dw,mul_zero,add_zero] at en
    linear_combination en
  have na : a ≠ 0 := by
    intro eq
    obtain ⟨v,dv,vv⟩ := hv
    have en := hy v dv
    change a * Y v - c * V v = 0 at en
    simp [eq,hc,vv] at en
  obtain ⟨g,hg⟩ := lift_kernel nd hy
  refine ⟨a,b,c/a,g/a,mul_div_cancel₀ _ na,hx,fun w => ?_⟩
  have en := hg w
  change a * Y w - c * V w = g * D w at en
  field_simp
  linear_combination en

/-- The two linear factors are recovered up to interchange and multiples of D. -/
theorem factor (nd : ∃ w, D w ≠ 0) (hu : Live D U) (hv : Live D V)
    (hc : c ≠ 0) (q : ∀ w, D w = 0 → X w * Y w = c * (U w * V w)) :
    AffinePair D U V X Y c ∨ AffinePair D V U X Y c := by
  rcases split_zero q with a | b
  · exact Or.inl (oriented nd hu hv hc q a)
  obtain ⟨e,f,a,b',eq,hY,hX⟩ := oriented nd hu hv hc
    (X := Y) (Y := X) (fun w dw => by rw [mul_comm, q w dw]) b
  exact Or.inr ⟨a,b',e,f,(mul_comm _ _).trans eq,hX,hY⟩

assert_kernel_only factor
#print axioms factor
end
end TetraStereo.Four.Rotate
