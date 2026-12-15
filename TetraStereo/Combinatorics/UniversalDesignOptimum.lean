import TetraStereo.Combinatorics.UniversalDesignReadout
import TetraStereo.Combinatorics.UniversalDesignTolerance

/-!
# Exact closed perturbation tolerance of one binary alkene readout

The score uses the two repeated-squaring chains of the scalar construction.
The right end of the Z-only interval is open exactly when score zero is
admitted. The manufactured interval is closed in both cases.
-/

noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Optimum
open UniversalStereo Tolerance

def cap (o : Bool) (x y : ℝ) : Prop := if o then x < y else x ≤ y

def score (k : ℕ) (a r t : ℝ) : ℝ :=
  Readout.squares (r-1) k + Readout.squares 2 k * a * t

def admits (k : ℕ) (a : ℝ) (o : Bool) (r : ℝ) (g : Geometry) : Prop :=
  1 ≤ r ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ Readout.reading g t ∧
    (if o then 0 ≤ score k a r t else 0 < score k a r t)

def onlyZ (k : ℕ) (a : ℝ) (o : Bool) (r : ℝ) : Prop :=
  admits k a o r .Z ∧ ¬ admits k a o r .E

def target (k : ℕ) (a : ℝ) (o : Bool) (u : Unit → ℝ) : Prop :=
  onlyZ k a o (u ())

variable {k : ℕ} {a α d : ℝ}

theorem admits_Z (k : ℕ) (ha : 0 < a) (o : Bool) (r : ℝ) :
    admits k a o r .Z ↔ 1 ≤ r := by
  refine ⟨fun h => h.1,fun h => ⟨h,1,Or.inl rfl,(Readout.reading_iff ..).mpr one_pos,?_⟩⟩
  have hpos : 0 < score k a r 1 := by
    rw [score,Readout.squares_eq,Readout.squares_eq,mul_one]
    exact add_pos_of_nonneg_of_pos (pow_nonneg (sub_nonneg.mpr h) _)
      (mul_pos (by positivity) ha)
  split
  · exact hpos.le
  exact hpos

theorem admits_E (k : ℕ) (a : ℝ) (o : Bool) (r : ℝ) :
    admits k a o r .E ↔ 1 ≤ r ∧ ¬ cap o (Readout.squares (r-1) k) (Readout.squares 2 k * a) := by
  constructor
  · rintro ⟨hr,t,h,read,test⟩
    have neg : t < 0 := (Readout.reading_iff ..).mp read
    rcases h with rfl|rfl
    · linarith
    refine ⟨hr,?_⟩
    cases o <;> simp [score,cap] at test ⊢ <;> linarith
  rintro ⟨hr,test⟩
  refine ⟨hr,-1,Or.inr rfl,(Readout.reading_iff ..).mpr (neg_lt_zero.mpr one_pos),?_⟩
  cases o <;> simp [score,cap] at test ⊢ <;> linarith

theorem interval (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool) (r : ℝ) :
    onlyZ k a o r ↔ 1 ≤ r ∧ cap o r (1+2*α) := by
  have pos : 0 < a := eq ▸ pow_pos ha _
  rw [onlyZ,admits_Z k pos,admits_E,and_congr_right_iff]
  intro h
  rw [and_iff_right h,not_not,Readout.squares_eq,Readout.squares_eq,← eq,← mul_pow]
  have lo := sub_nonneg.mpr h
  have hi : 0 ≤ 2*α := by positivity
  have hn : (2:ℕ)^k ≠ 0 := by positivity
  cases o
  · change (r-1)^(2^k) ≤ (2*α)^(2^k) ↔ r ≤ 1+2*α
    rw [pow_le_pow_iff_left₀ lo hi hn]
    constructor <;> intro u <;> linarith
  change (r-1)^(2^k) < (2*α)^(2^k) ↔ r < 1+2*α
  rw [pow_lt_pow_iff_left₀ lo hi hn]
  constructor <;> intro u <;> linarith

theorem works_iff (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool)
    (c : Unit → ℝ) (hd : 0 ≤ d) :
    Works (target k a o) c d ↔ 1 ≤ c () - d ∧ cap o (c () + d) (1+2*α) := by
  simp only [Works,target,interval ha eq]
  constructor
  · intro h
    have left := h (fun _ => c () - d) (by
      intro i; cases i; rw [abs_le]; constructor <;> linarith)
    have right := h (fun _ => c () + d) (by
      intro i; cases i; rw [abs_le]; constructor <;> linarith)
    exact ⟨left.1,right.2⟩
  rintro ⟨left,right⟩ u hu
  obtain ⟨lo,hi⟩ := abs_le.mp (hu ())
  refine ⟨by linarith,?_⟩
  cases o <;> simp only [cap,Bool.false_eq_true,↓reduceIte] at right ⊢ <;> linarith

theorem smaller (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool) (hd : 0 ≤ d) (lt : d < α) :
    Works (target k a o) (fun _ => 1+α) d := by
  rw [works_iff ha eq o _ hd]
  refine ⟨by linarith,?_⟩
  cases o <;> simp [cap] <;> linarith

theorem attain_iff (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool) (c : Unit → ℝ) :
    Works (target k a o) c α ↔ o = false ∧ c () = 1+α := by
  rw [works_iff ha eq o _ ha.le]
  cases o <;> simp [cap]
  · constructor
    · rintro ⟨lo,hi⟩; linarith
    intro h; constructor <;> linarith
  intro h; linarith

theorem feasible_iff (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool) (hd : 0 ≤ d) :
    (∃ c, Works (target k a o) c d) ↔ cap o d α := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨lo,hi⟩ := (works_iff ha eq o c hd).mp h
    cases o <;> simp [cap] at hi ⊢ <;> linarith
  intro h
  refine ⟨fun _ => 1+α, (works_iff ha eq o _ hd).mpr ?_⟩
  cases o <;> simp [cap] at h ⊢ <;> constructor <;> linarith

theorem failure_iff (ha : 0 < α) (eq : α^(2^k) = a) (o : Bool) (d : ℝ) :
    Failed (target k a o) d ↔ if o then α ≤ d else α < d := by
  by_cases h : 0 ≤ d
  · rw [Failed,and_iff_right h,feasible_iff ha eq o h]
    cases o <;> simp [cap]
  cases o <;> simp [Failed,h] <;> linarith

theorem center_degree (α : ℝ) :
    (minpoly ℚ (1+α)).natDegree = (minpoly ℚ α).natDegree := by
  have eq := minpoly.add_algebraMap α (1:ℚ)
  rw [map_one] at eq
  rw [add_comm,eq,Polynomial.natDegree_comp,Polynomial.natDegree_X_sub_C,mul_one]

theorem sharp (hk : 0 < k) :
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ α^(2^k) = 2 ∧
      (minpoly ℚ α).natDegree = 2^k ∧ (minpoly ℚ (1+α)).natDegree = 2^k ∧
      ∀ o : Bool,
        (∀ d : ℝ, Failed (target k 2 o) d ↔ if o then α ≤ d else α < d) ∧
        (∀ c, Works (target k 2 o) c α ↔ o = false ∧ c () = 1+α) ∧
        (∀ d : ℝ, 0 ≤ d → d < α → Works (target k 2 o) (fun _ => 1+α) d) := by
  obtain ⟨α,lo,hi,eq,deg,_⟩ := Degree.double hk
  have pos : 0 < α := zero_lt_one.trans lo
  exact ⟨α,lo,hi,eq,deg,(center_degree α).trans deg,fun o =>
    ⟨failure_iff pos eq o,attain_iff pos eq o,fun _ => smaller pos eq o⟩⟩

/-- Restricting centers to rationals removes the endpoint even for a closed target. -/
theorem rational_centers (hk : 0 < k) (ha : 0 < α) (eq : α^(2^k) = 2)
    (o : Bool) (hd : 0 ≤ d) :
    (∃ q : Unit → ℚ, Works (target k 2 o) (fun i => (q i : ℝ)) d) ↔ d < α := by
  constructor
  · rintro ⟨q,h⟩
    have le : d ≤ α := by
      have b := (feasible_iff ha eq o hd).mp ⟨_,h⟩
      cases o <;> simp [cap] at b <;> linarith
    apply lt_of_le_of_ne le
    rintro rfl
    have c : (q () : ℝ) = 1 + d := ((attain_iff ha eq o _).mp h).2
    have unit : (minpoly ℚ (1+d)).natDegree = 1 := by
      rw [minpoly.natDegree_eq_one_iff]
      exact ⟨q (),c⟩
    rw [center_degree,Degree.degree (by positivity) eq] at unit
    exact (one_lt_pow₀ (by decide : (1:ℕ) < 2) hk.ne').ne' unit
  intro lt
  exact Tolerance.rational (smaller ha eq o
    (show 0 ≤ (d+α)/2 by linarith) (by linarith)) (by linarith)

/-- The companion target four has the previous level's degree. -/
theorem sharp_four (k : ℕ) :
    ∃ β : ℝ, 1 < β ∧ β ≤ 2 ∧ β^(2^(k+1)) = 4 ∧
      (minpoly ℚ β).natDegree = 2^k ∧ (minpoly ℚ (1+β)).natDegree = 2^k ∧
      ∀ o : Bool,
        (∀ d : ℝ, Failed (target (k+1) 4 o) d ↔ if o then β ≤ d else β < d) ∧
        (∀ c, Works (target (k+1) 4 o) c β ↔ o = false ∧ c () = 1+β) ∧
        (∀ d : ℝ, 0 ≤ d → d < β → Works (target (k+1) 4 o) (fun _ => 1+β) d) := by
  obtain ⟨α,lo,_,eq,_,_⟩ := Degree.double (Nat.succ_pos k)
  have mid : (α^2)^(2^k) = 2 := by
    rw [← pow_mul,mul_comm,← pow_succ,eq]
  have four : (α^2)^(2^(k+1)) = 4 := by
    rw [Degree.square_step,mid]
    norm_num
  have lower := one_lt_pow₀ lo (by decide : (2:ℕ) ≠ 0)
  have upper : α^2 ≤ 2 := by
    have bound : (1:ℕ) ≤ 2^k := Nat.one_le_of_lt (by positivity)
    simpa only [pow_one,mid] using pow_le_pow_right₀ lower.le bound
  have deg := Degree.degree (by positivity) mid
  have pos : 0 < α^2 := zero_lt_one.trans lower
  exact ⟨α^2,lower,upper,four,deg,(center_degree _).trans deg,fun o =>
    ⟨failure_iff pos four o,attain_iff pos four o,fun _ => smaller pos four o⟩⟩

assert_kernel_only admits_Z
assert_kernel_only admits_E
assert_kernel_only interval
assert_kernel_only works_iff
assert_kernel_only smaller
assert_kernel_only attain_iff
assert_kernel_only feasible_iff
assert_kernel_only failure_iff
assert_kernel_only center_degree
assert_kernel_only sharp
assert_kernel_only rational_centers
assert_kernel_only sharp_four

end TetraStereo.Combinatorics.Universal.Design.Optimum
