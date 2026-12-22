import TetraStereo.Engine.RingRotorSplitCost
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.LinearCombination

/-!
# Two supporting bounds for schedule precision
Write t for the inverse variance multiplier. A primal test at the old optimum
gives the affine upper bound. A polarized lower bound gives a matching tangent
from below. The bounds are stable under limits of schedules and allow zero
displacement variances and arbitrary signed drift ratios.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace TetraStereo.Engine.RingSaddle.Bridge.Scale

def value (a : ℝ) (xs : List (ℝ × ℝ)) (t : ℝ) :=
  precision a (xs.map fun p => (p.1,p.2 / t))

/-- p is the displacement component of the matching cost for a unit input gap.
The two arbitrary input gaps v and w in the last inequality allow composition. -/
structure Witness (g : ℝ → ℝ) (t p : ℝ) : Prop where
  nonneg : 0 ≤ p
  le : p ≤ g t
  upper : ∀ u > 0, g u ≤ g t + p * (u/t - 1)
  lower : ∀ u > 0, ∀ v w : ℝ,
    2 * g t * v * w ≤ (g t + p * (t/u - 1)) * v^2 + g u * w^2

variable {g : ℝ → ℝ} {a r e t p : ℝ}

private theorem weighted (_ht : 0 < t) (he : 0 < e) (x y v : ℝ) :
    cost a (e/t) r x v y = (y-a*v)^2 + (t/e)*(y+r*v)^2 + x*y^2 := by
  rw [cost]
  field_simp

private theorem optimizer (a r : ℝ) (ht : 0 < t) (he : 0 < e) {x : ℝ} (hx : 0 ≤ x) :
    ∃ y : ℝ, (y-a) + (t/e)*(y+r) + x*y = 0 ∧
      step a (e/t) r x = (y-a)^2 + (t/e)*(y+r)^2 + x*y^2 := by
  let y := (a-(t/e)*r)/(1+t/e+x)
  have hy : (y-a) + (t/e)*(y+r) + x*y = 0 := by
    dsimp [y]
    field_simp
    ring
  refine ⟨y,hy,?_⟩
  obtain ⟨⟨z,hz⟩,hm⟩ := step_minimum a r 1 (div_pos he ht) hx
  have hu := hm (mem_range_self y)
  rw [weighted ht he,one_pow,mul_one,mul_one,mul_one] at hu hz
  refine le_antisymm hu ?_
  rw [← hz]
  have hid : (z-a)^2 + (t/e)*(z+r)^2 + x*z^2 =
      (y-a)^2 + (t/e)*(y+r)^2 + x*y^2 + (1+t/e+x)*(z-y)^2 := by
    linear_combination 2 * (z-y) * hy
  rw [hid]
  exact le_add_of_nonneg_right (by positivity)

private theorem crossed (_ht : 0 < t) {u : ℝ} (hu : 0 < u) (he : 0 < e)
    (b c : ℝ) : 2 * (t/e) * b * c ≤ (t/e)*(t/u)*b^2 + (u/e)*c^2 := by
  field_simp
  nlinarith only [sq_nonneg (t*b-u*c)]

private theorem add_step (hg : ∀ u > 0, 0 ≤ g u) (h : Witness g t p)
    (ht : 0 < t) (he : 0 < e) (a r : ℝ) :
    ∃ q, Witness (fun u => step a (e/u) r (g u)) t q := by
  obtain ⟨y,hy,heq⟩ := optimizer a r ht he (hg t ht)
  refine ⟨(t/e)*(y+r)^2+p*y^2,?_⟩
  constructor
  · have hp := h.nonneg
    positivity
  · dsimp only
    rw [heq]
    linarith only [sq_nonneg (y-a),mul_le_mul_of_nonneg_right h.le (sq_nonneg y)]
  · intro u hu
    have hb := (step_minimum a r 1 (div_pos he hu) (hg u hu)).2 (mem_range_self y)
    rw [weighted hu he,one_pow,mul_one,mul_one,mul_one] at hb
    rw [heq]
    have hm : u/e = t/e * (u/t) := by field_simp
    rw [hm] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right (h.upper u hu) (sq_nonneg y)]
  · intro u hu v w
    obtain ⟨z,hz⟩ := (step_minimum a r w (div_pos he hu) (hg u hu)).1
    rw [weighted hu he] at hz
    rw [heq,← hz]
    have hb : 2 * ((y-a)^2 + (t/e)*(y+r)^2 + g t*y^2) * v * w =
        2 * ((y-a)*v) * (z-a*w) + 2*(t/e)*((y+r)*v)*(z+r*w) + 2*g t*(y*v)*z := by
      linear_combination 2*v*(y*w-z)*hy
    rw [hb]
    linarith only [sq_nonneg ((y-a)*v-(z-a*w)),crossed ht hu he ((y+r)*v) (z+r*w),
      h.lower u hu (y*v) z]

private theorem zero_step (h : Witness g t p) (a r : ℝ) :
    Witness (fun u => step a (0/u) r (g u)) t (r^2*p) := by
  constructor
  · exact mul_nonneg (sq_nonneg _) h.nonneg
  · simp only [zero_div,step_zero]
    exact (mul_le_mul_of_nonneg_left h.le (sq_nonneg r)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  · intro u hu
    simp only [zero_div,step_zero]
    linarith only [mul_le_mul_of_nonneg_left (h.upper u hu) (sq_nonneg r)]
  · intro u hu v w
    simp only [zero_div,step_zero]
    linarith only [mul_le_mul_of_nonneg_left (h.lower u hu v w) (sq_nonneg r),
      sq_nonneg ((r+a)*(v-w))]

variable {xs : List (ℝ × ℝ)}

theorem nonneg (a : ℝ) (h : ∀ z ∈ xs, 0 ≤ z.2) (ht : 0 < t) :
    0 ≤ value a xs t := by
  apply precision_nonneg
  intro q hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  exact div_nonneg (h z hz) ht.le

theorem witness (a : ℝ) (h : ∀ z ∈ xs, 0 ≤ z.2) (ht : 0 < t) :
    ∃ p, Witness (value a xs) t p := by
  induction xs with
  | nil =>
    refine ⟨0,le_rfl,le_rfl,?_,?_⟩ <;> simp [value,precision]
  | cons z xs ih =>
    rcases z with ⟨r,e⟩
    have he : 0 ≤ e := h _ (List.mem_cons_self ..)
    have hs : ∀ z ∈ xs, 0 ≤ z.2 := fun z hz => h _ (List.mem_cons_of_mem _ hz)
    obtain ⟨p,hp⟩ := ih hs
    rcases he.eq_or_lt with rfl|he
    · exact ⟨_, zero_step hp a r⟩
    · exact add_step (fun _ hu => nonneg a hs hu) hp ht he a r

theorem concave_of_witness (h : ∀ t > 0, ∃ p, Witness g t p) :
    ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy b c hb hc hbc
  simp only [smul_eq_mul]
  have ht : 0 < b*x+c*y := (convex_Ioi (0:ℝ)) hx hy hb hc hbc
  obtain ⟨p,hp⟩ := h _ ht
  have he : b*(x/(b*x+c*y)) + c*(y/(b*x+c*y)) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,div_self ht.ne']
  linarith only [mul_le_mul_of_nonneg_left (hp.upper _ hx) hb,
    mul_le_mul_of_nonneg_left (hp.upper _ hy) hc,
    congrArg (fun z => z*p) he, congrArg (fun z => z*(g (b*x+c*y)-p)) hbc]

theorem concave (a : ℝ) (h : ∀ z ∈ xs, 0 ≤ z.2) :
    ConcaveOn ℝ (Ioi 0) (value a xs) := concave_of_witness fun _ => witness a h

assert_kernel_only witness
assert_kernel_only concave
end TetraStereo.Engine.RingSaddle.Bridge.Scale
end
