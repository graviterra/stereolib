import TetraStereo.Combinatorics.UniversalGaugeTripod

/-!
# Collision checks on a family of ideal tetrahedral sites

The first coordinate suffices to separate the closed stars. Within a
star, the negative inner product excludes any noncentral intersection.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {K i j : ℕ} {ρ s t : ℝ} {a b : Branch}

def point (K : ℕ) (ρ : ℝ) (i : ℕ) (a : Branch) (t : ℝ) : V :=
  center K i + t • (terminal K ρ i a - center K i)

@[simp] theorem point_zero (K : ℕ) (ρ : ℝ) (i : ℕ) (a : Branch) :
    point K ρ i a 0 = center K i := by simp [point]

@[simp] theorem point_one (K : ℕ) (ρ : ℝ) (i : ℕ) (a : Branch) :
    point K ρ i a 1 = terminal K ρ i a := by simp [point]

private theorem axis_abs (a : Branch) : |axis a 0| = 1 := by
  cases a with
  | none => simp [axis,top]
  | some a => fin_cases a <;> norm_num [axis,ray]

theorem point_bound (h : ρ ∈ Set.Ioc (0:ℝ) 1) (K i : ℕ) (a : Branch)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |point K ρ i a t 0 - center K i 0| ≤ 1 := by
  have le : scale ρ a ≤ 1 := by cases a <;> simp [scale,h.2]
  simp only [point,terminal,add_sub_cancel_left,smul_smul,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,abs_mul,axis_abs,abs_of_nonneg ht.1,abs_of_pos (scale_pos h.1 a),mul_one]
  exact (mul_le_of_le_one_right ht.1 le).trans ht.2

theorem spacing (hk : 0 < K) (ij : i < j) : center K i 0 + 2 < center K j 0 := by
  have bound : 4*K*i+2 < 4*K*j := by
    have step := Nat.mul_le_mul_left (4*K) (show i+1 ≤ j from ij)
    rw [Nat.mul_add,Nat.mul_one] at step
    omega
  change 4*(K:ℝ)*i+2 < 4*K*j
  exact_mod_cast bound

theorem point_index (hk : 0 < K) (h : ρ ∈ Set.Ioc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : point K ρ i a s = point K ρ j b t) : i = j := by
  have hi := point_bound h K i a hs
  rw [eq] at hi
  obtain ⟨l,r⟩ := abs_le.mp hi
  obtain ⟨l',r'⟩ := abs_le.mp (point_bound h K j b ht)
  rcases lt_trichotomy i j with lt|e|gt
  · linarith [spacing hk lt]
  · exact e
  linarith [spacing hk gt]

theorem separated (hk : 0 < K) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (ne : i ≠ j) (a b : Branch) :
    Separated (center K i) (terminal K ρ i a) (center K j) (terminal K ρ j b) :=
  fun _ _ hs ht eq => ne (point_index hk h hs ht (a:=a) (b:=b) eq)

theorem point_injective (h : 0 < ρ) (K i : ℕ) (hs : 0 < s) (ht : 0 ≤ t)
    (eq : point K ρ i a s = point K ρ i b t) : a = b ∧ s = t := by
  simp only [point,terminal,add_sub_cancel_left,add_right_inj,smul_smul] at eq
  have p := congrArg (fun v : V => ⟪v,axis a⟫_ℝ) eq
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,axis_sq] at p
  by_cases same : b = a
  · subst b
    rw [real_inner_self_eq_norm_sq,axis_sq] at p
    exact ⟨rfl,mul_right_cancel₀ (scale_pos h a).ne' (by linarith)⟩
  rw [axis_dot same] at p
  have pos := mul_pos hs (scale_pos h a)
  have nn := mul_nonneg ht (scale_pos h b).le
  linarith

def arm : Option Branch → Branch
  | none => none
  | some a => a

def edgeParam : Option Branch → ℝ
  | none => 0
  | some _ => 1

private theorem edgeParam_mem (u : Option Branch) : edgeParam u ∈ Set.Icc (0:ℝ) 1 := by
  cases u <;> simp [edgeParam]

private theorem position_eq (K : ℕ) (ρ : ℝ) (i : ℕ) (u : Option Branch) :
    position K ρ (i,u) = point K ρ i (arm u) (edgeParam u) := by
  cases u <;> simp [arm,edgeParam,position]

theorem position_injective (hk : 0 < K) (h : ρ ∈ Set.Ioc (0:ℝ) 1) :
    Function.Injective (position K ρ) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  rw [position_eq,position_eq] at eq
  have e := point_index hk h (edgeParam_mem u) (edgeParam_mem v) eq
  subst j
  cases u <;> cases v <;> simp only [edgeParam,arm] at eq
  · rfl
  · exact (one_ne_zero (point_injective h.1 K i one_pos le_rfl eq.symm).2).elim
  · exact (one_ne_zero (point_injective h.1 K i one_pos le_rfl eq).2).elim
  rw [(point_injective h.1 K i one_pos zero_le_one eq).1]

assert_kernel_only point_bound
assert_kernel_only spacing
assert_kernel_only separated
assert_kernel_only point_injective
assert_kernel_only position_injective
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
