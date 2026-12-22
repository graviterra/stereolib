import TetraStereo.Engine.RingRotorSplitLattice

/-!
# Finite range walk: exact gains from the moment recursion

These are algebraic implications of the independent-extension moment
equations. They do not construct a random walk or prove that the walk
satisfies those equations. They explain the nonmonotone convergence of
the earlier-extremum column in the discrete check.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Lattice

/-- The unconditional exit duration and its square solve the two
first-step systems on an integer interval, with zero boundary values. -/
structure Duration (N : ℕ) (m v : ℕ → ℝ) : Prop where
  left : m 0 = 0
  right : m N = 0
  average : ∀ i, i+2 ≤ N → m (i+2) + m i + 2 = 2*m (i+1)
  zero : v 0 = 0
  terminal : v N = 0
  second : ∀ i, i+2 ≤ N → v (i+2) + v i + 4*m (i+1) - 2 = 2*v (i+1)

theorem Duration.solve {N : ℕ} {m v : ℕ → ℝ} (h : Duration N m v) (hn : 0 < N) :
    ∀ i ≤ N, m i = i * ((N:ℝ)-i) ∧
      v i = m i * ((N:ℝ)^2 - 2 + m i)/3 := by
  have hm (i : ℕ) (hi : i ≤ N) : m i = i * ((N:ℝ)-i) := by
    apply sub_eq_zero.mp
    refine harmonic_zero hn (u := fun j => m j - j*((N:ℝ)-j))
      (by simp [h.left]) (by simp [h.right]) ?_ i hi
    intro j hj
    push_cast
    linarith only [h.average j hj]
  intro i hi
  refine ⟨hm i hi, sub_eq_zero.mp ?_⟩
  refine harmonic_zero hn (u := fun j => v j - m j*((N:ℝ)^2-2 + m j)/3)
    (by simp [h.zero,h.left]) (by simp [h.terminal,h.right]) ?_ i hi
  intro j hj
  have hh := h.second j hj
  rw [hm (j+1) (by omega)] at hh
  dsimp only
  rw [hm (j+2) hj,hm (j+1) (by omega),hm j (by omega)]
  push_cast at hh ⊢
  linarith only [hh]

/-- Completion mean and variance, earlier mean and second moment,
and variance of the conditional mean of earlier time. -/
structure Table where
  t : ℕ → ℝ
  v : ℕ → ℝ
  u : ℕ → ℝ
  w : ℕ → ℝ
  q : ℕ → ℝ
  start : t 1 = 1 ∧ v 1 = 0 ∧ u 1 = 0 ∧ w 1 = 0 ∧ q 1 = 0
  next : ∀ j : ℕ, 1 ≤ j →
    t (j+1) = t j + (j+1 : ℝ) ∧
    v (j+1) = v j + (j+1 : ℝ) * (((j:ℝ)+2)^2-2+(j+1))/3 - (j+1:ℝ)^2 ∧
    ((j:ℝ)+2) * u (j+1) = t j + ((j:ℝ)+1)*u j ∧
    ((j:ℝ)+2) * w (j+1) = (v j + t j^2) + ((j:ℝ)+1)*w j ∧
    q (j+1) = q j + (unitTime j)^2 * (1/((j:ℝ)+2)) * (1-1/((j:ℝ)+2))

namespace Table

/-- These recursions admit a solution at all positive integer ranges. -/
def canonical : Table where
  t m := (m:ℝ)*(m+1)/2
  v m := (m:ℝ)*(m-1)*(m+1)*(m+2)/12
  u m := (m:ℝ)*(m-1)/6
  w m := (m:ℝ)*(m-1)*(2*(m:ℝ)^2-3)/30
  q m := (m:ℝ)*(m-1)*(m+1)*(3*m-2)/108
  start := by norm_num
  next := by
    intro j _
    unfold unitTime
    push_cast
    refine ⟨by ring,by ring,by ring,by ring,?_⟩
    field_simp
    ring

theorem closed (H : Table) {m : ℕ} (hm : 1 ≤ m) :
    H.t m = (m:ℝ)*(m+1)/2 ∧
    H.v m = (m:ℝ)*(m-1)*(m+1)*(m+2)/12 ∧
    H.u m = (m:ℝ)*(m-1)/6 ∧
    H.w m = (m:ℝ)*(m-1)*(2*(m:ℝ)^2-3)/30 ∧
    H.q m = (m:ℝ)*(m-1)*(m+1)*(3*m-2)/108 := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨a,b,c,d,e⟩ := H.start
    norm_num [a,b,c,d,e]
  | succ j hj ih =>
    obtain ⟨a,b,c,d,e⟩ := H.next j hj
    obtain ⟨a',b',c',d',e'⟩ := ih
    rw [a,a',b,b',e,e',unitTime]
    rw [a',c'] at c
    rw [a',b',d'] at d
    push_cast
    have hp : (j:ℝ)+2 ≠ 0 := by positivity
    refine ⟨by ring,by ring,?_,?_,?_⟩
    · apply mul_left_cancel₀ hp
      rw [c]
      ring
    · apply mul_left_cancel₀ hp
      rw [d]
      ring
    · field_simp
      ring


/-- Reflection gives a half mixture of the two possible maximum times.
The final bit adds one quarter of the squared deterministic clock term
to the predictor variance. -/
def completion (H : Table) (m : ℕ) := H.q m / H.v m
def earlier (H : Table) (m : ℕ) := H.q m / (H.w m - H.u m ^ 2)
def maximum (H : Table) (m : ℕ) :=
  (H.q m + (unitTime m)^2/4) /
  ((H.v m + H.t m ^ 2 + H.w m)/2 - ((H.t m+H.u m)/2)^2)

theorem gains (H : Table) {m : ℕ} (hm : 2 ≤ m) :
    H.completion m = (3*(m:ℝ)-2)/(9*(m+2)) ∧
    H.earlier m = 5*((m:ℝ)+1)*(3*m-2)/(3*(m+2)*(7*m-9)) ∧
    H.maximum m = 5*(6*(m:ℝ)^3+10*(m:ℝ)^2+9*m+2)/(3*(m+2)*(2*m+1)*(8*m-3)) := by
  obtain ⟨ht,hv,hu,hw,hq⟩ := H.closed (show 1 ≤ m by omega)
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hj : 0 < (m:ℝ)-1 := by linarith
  have hk : 0 < 7*(m:ℝ)-9 := by linarith
  have hl : 0 < 8*(m:ℝ)-3 := by linarith
  have vu : H.w m - H.u m^2 = (m:ℝ)*(m-1)*(m+2)*(7*m-9)/180 := by rw [hw,hu]; ring
  have vx : (H.v m + H.t m ^ 2 + H.w m)/2 - ((H.t m+H.u m)/2)^2 =
      (m:ℝ)*(m+2)*(2*m+1)*(8*m-3)/180 := by rw [hw,hv,ht,hu]; ring
  rw [completion,earlier,maximum,vu,vx,hq,hv,unitTime]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem earlier_difference (H : Table) {m : ℕ} (hm : 2 ≤ m) :
    H.earlier m - 5/7 = -40*((m:ℝ)-5)/(21*(m+2)*(7*m-9)) ∧
    H.earlier (m+1) - H.earlier m =
      40*((m:ℝ)^2-9*m-6)/(3*(m+2)*(m+3)*(7*m-9)*(7*m-2)) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < 7*(m:ℝ)-9 := by linarith
  have hl : 0 < 7*(m:ℝ)-2 := by linarith
  have hf : 0 < 7*((m:ℝ)+1)-9 := by linarith
  rw [(H.gains hm).2.1,(H.gains (show 2 ≤ m+1 by omega)).2.1]
  push_cast
  constructor <;> rw [div_sub_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)] <;> ring

theorem earlier_turn (H : Table) {m : ℕ} (hm : 2 ≤ m) :
    H.earlier 5 = 5/7 ∧
    (m < 10 → H.earlier (m+1) < H.earlier m) ∧
    (10 ≤ m → H.earlier m < H.earlier (m+1)) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < 7*(m:ℝ)-9 := by linarith
  have hl : 0 < 7*(m:ℝ)-2 := by linarith
  refine ⟨by norm_num [(H.gains (show 2 ≤ 5 by decide)).2.1],?_,?_⟩
  · intro hx
    have hh : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    rw [← sub_neg,(H.earlier_difference hm).2]
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  · intro hx
    have hh : (10:ℝ) ≤ m := by exact_mod_cast hx
    rw [← sub_pos,(H.earlier_difference hm).2]
    apply div_pos _ (by positivity)
    nlinarith

/-- Cost of replacing both clock terms by their uncorrected squares at
range two, using change probability one third and stay probability two thirds. -/
theorem uncorrected (H : Table) :
    let stay := unitTime 2 - 4/3
    let change := unitTime 2 + unitTime 1 - (4/3+1/3)
    1 - (H.v 2 - H.q 2 + (2*stay^2 + change^2)/3) / H.v 2 = -31/27 := by
  obtain ⟨_,hv,_,_,hq⟩ := H.closed (show 1 ≤ 2 by decide)
  norm_num [hv,hq,unitTime]

end Table
assert_kernel_only Duration.solve
assert_kernel_only Table.closed
assert_kernel_only Table.gains
assert_kernel_only Table.earlier_turn
assert_kernel_only Table.uncorrected
end TetraStereo.Engine.RingSaddle.Lattice
end
