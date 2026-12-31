import TetraStereo.Engine.RingContactPivot

/-!
# One conditional contact in strychnine

First read H22 to H20b and H23b. Next read H16 to H18b, H20a and
either H15a or H13. Use H15a at and below the median pure ratio.
Index order K1, K3, Schmidt major, K2, Schmidt minor.
Table S3 assignment as in RingContactSurvey.optimum.
-/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace TetraStereo.Engine.RingContactMedian
open RingContactPivot RingStrychnine RingProtonSignal
def channel (a b : Nat) : Row := fun i =>
  signal (match i with
    | 0 => k1
    | 1 => k3
    | 2 => major
    | 3 => k2
    | _ => minor) a b

def f := channel 35 41
def g := channel 32 41
def low : Panel := ⟨channel 39 43, channel 34 43, channel 43 46⟩
def high : Panel := ⟨low.x, low.y, channel 33 43⟩
def threshold : ℚ := f 2 / g 2
def left : ℚ := 4/5
def right : ℚ := 8/5

theorem bounds : ∀ i : I, 0 < g i ∧ left * g i ≤ f i ∧ f i ≤ right * g i := by
  decide +kernel

theorem ordered :
    f 1 < threshold * g 1 ∧ f 2 = threshold * g 2 ∧ threshold * g 3 < f 3 ∧
    (10273540520 : ℚ)/10^10 < threshold ∧ threshold < (10273540521 : ℚ)/10^10 := by
  decide +kernel

theorem lowerSigns :
    Check low f g left right 1 1 ∧ Check low f g left right 2 (-1) ∧
    Check low f g left right 3 (-1) ∧ Check low f g left right 4 1 := by
  decide +kernel

theorem upperSigns :
    Check high f g left right 1 (-1) ∧ Check high f g left right 2 (-1) ∧
    Check high f g left right 3 1 ∧ Check high f g left right 4 1 := by
  decide +kernel

assert_kernel_only bounds
assert_kernel_only ordered
assert_kernel_only lowerSigns
assert_kernel_only upperSigns

noncomputable section
def Law (p : Vec) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Sparse (p : Vec) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    0 < p i → 0 < p j → 0 < p k → False
def ratio (p : Vec) := read p f / read p g
def choose (q : ℝ) := if q ≤ (threshold : ℝ) then low else high

/-- Scale changes in the two acquisitions may be independent. -/
def Matches (P : Panel) (p r : Vec) := ratio r = ratio p ∧
  ∃ t : ℝ, 0 < t ∧ read r P.x = t * read p P.x ∧ read r P.y = t * read p P.y ∧
    read r P.z = t * read p P.z

theorem range {p : Vec} (hp : Law p) :
    0 < read p g ∧ (left : ℝ) ≤ ratio p ∧ ratio p ≤ (right : ℝ) := by
  have pos : 0 < read p g := by
    have ex : ∃ i, 0 < p i := by
      by_contra! h
      have u := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [hp.2] at u
      exact one_pos.not_ge u
    obtain ⟨i,hi⟩ := ex
    exact Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast (bounds j).1.le) (hp.1 j))
      ⟨i, Finset.mem_univ i, mul_pos (by exact_mod_cast (bounds i).1) hi⟩
  refine ⟨pos,(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩
  · simp only [RingContactPivot.read, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast (bounds i).2.1) (hp.1 i)
  · simp only [RingContactPivot.read, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast (bounds i).2.2) (hp.1 i)

theorem exclude {p : Vec} (hp : Law p) (hs : Sparse p) (h2 : 0 < p 2) :
    (0 < p 3 → (threshold : ℝ) < ratio p) ∧
    (0 < p 1 → ratio p < (threshold : ℝ)) := by
  have hz (i j : I) (hi : 0 < p i) (a : i ≠ 2) (b : j ≠ 2) (c : i ≠ j) : p j = 0 :=
    le_antisymm (le_of_not_gt (hs 2 i j (Ne.symm a) (Ne.symm b) c h2 hi)) (hp.1 j)
  have m : (f 2 : ℝ) = (threshold : ℝ) * g 2 := by exact_mod_cast ordered.2.1
  constructor
  · intro h
    have e : (threshold : ℝ) * g 3 < (f 3 : ℝ) := by exact_mod_cast ordered.2.2.1
    apply (lt_div_iff₀ (range hp).1).mpr
    simp [RingContactPivot.read, Fin.sum_univ_succ, hz 3 0 h (by decide) (by decide) (by decide),
      hz 3 1 h (by decide) (by decide) (by decide),hz 3 4 h (by decide) (by decide) (by decide), m]
    linarith only [mul_lt_mul_of_pos_right e h]
  · intro h
    have e : (f 1 : ℝ) < (threshold : ℝ) * g 1 := by exact_mod_cast ordered.1
    apply (div_lt_iff₀ (range hp).1).mpr
    simp [RingContactPivot.read, Fin.sum_univ_succ, hz 1 0 h (by decide) (by decide) (by decide),
      hz 1 3 h (by decide) (by decide) (by decide),hz 1 4 h (by decide) (by decide) (by decide), m]
    linarith only [mul_lt_mul_of_pos_right e h]

def diff (p r : Vec) (t : ℝ) : Vec := fun i => r i - t * p i

theorem diff_read (p r : Vec) (t : ℝ) (a : Row) :
    read (diff p r t) a = read r a - t * read p a := by
  simp only [RingContactPivot.read, diff, mul_sub, mul_left_comm _ t, Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem diff_zero {p r : Vec} (hp : Law p) (hr : Law r) {t : ℝ}
    (h : ∀ i, diff p r t i = 0) : r = p := by
  have e : ∀ i, r i = t * p i := fun i => sub_eq_zero.mp (h i)
  have s : (∑ i, r i) = ∑ i, t * p i := Finset.sum_congr rfl (fun i _ => e i)
  rw [← Finset.mul_sum, hp.2, hr.2, mul_one] at s
  funext i
  simpa [← s] using e i

theorem diff_first {p r : Vec} (hp : Law p) (hr : Law r) (q : ratio r = ratio p) (t : ℝ) :
    read (diff p r t) f = ratio p * read (diff p r t) g := by
  have ep : read p f = ratio p * read p g := (div_mul_cancel₀ _ (range hp).1.ne').symm
  have er : read r f = ratio p * read r g := by
    rw [← q,ratio,div_mul_cancel₀ _ (range hr).1.ne']
  rw [diff_read,diff_read,ep,er]
  ring

theorem pattern {P : Panel} {p v : Vec} (hp : Law p) (h : Invisible P v)
    (e : read v f = ratio p * read v g) {i : I} (ne : i ≠ 0) {s : ℚ}
    (c : Check P f g left right i s) : ∃ k : ℝ, 0 < k ∧ (s : ℝ) * v i = k * v 0 :=
  sign_rule h e (range hp).2.1 (range hp).2.2 ne c


/-- Any ambiguous sparse target must occupy the minority sign class. -/
theorem low_failure {p v : Vec} (hp : Law p) (hs : Sparse p)
    (hv : Invisible low v) (e : read v f = ratio p * read v g)
    (neg : ∀ i, v i < 0 → 0 < p i) :
    (∀ i, v i = 0) ∨ (0 < p 2 ∧ 0 < p 3) := by
  obtain ⟨k1,h1,e1⟩ := pattern hp hv e (by decide) lowerSigns.1
  obtain ⟨k2,h2,e2⟩ := pattern hp hv e (by decide) lowerSigns.2.1
  obtain ⟨k3,h3,e3⟩ := pattern hp hv e (by decide) lowerSigns.2.2.1
  obtain ⟨k4,h4,e4⟩ := pattern hp hv e (by decide) lowerSigns.2.2.2
  norm_num at e1 e2 e3 e4
  rcases lt_trichotomy (v 0) 0 with t|t|t
  · exact (hs 0 1 4 (by decide) (by decide) (by decide) (neg 0 t)
      (neg 1 (e1.symm ▸ mul_neg_of_pos_of_neg h1 t))
      (neg 4 (e4.symm ▸ mul_neg_of_pos_of_neg h4 t))).elim
  · left
    rw [t,mul_zero] at e1 e2 e3 e4
    simp only [neg_eq_zero] at e2 e3
    intro i
    fin_cases i <;> assumption
  · exact Or.inr ⟨neg 2 (by linarith only [e2,mul_pos h2 t]),
      neg 3 (by linarith only [e3,mul_pos h3 t])⟩

/-- Any ambiguous sparse target must occupy the minority sign class. -/
theorem high_failure {p v : Vec} (hp : Law p) (hs : Sparse p)
    (hv : Invisible high v) (e : read v f = ratio p * read v g)
    (neg : ∀ i, v i < 0 → 0 < p i) :
    (∀ i, v i = 0) ∨ (0 < p 2 ∧ 0 < p 1) := by
  obtain ⟨k1,h1,e1⟩ := pattern hp hv e (by decide) upperSigns.1
  obtain ⟨k2,h2,e2⟩ := pattern hp hv e (by decide) upperSigns.2.1
  obtain ⟨k3,h3,e3⟩ := pattern hp hv e (by decide) upperSigns.2.2.1
  obtain ⟨k4,h4,e4⟩ := pattern hp hv e (by decide) upperSigns.2.2.2
  norm_num at e1 e2 e3 e4
  rcases lt_trichotomy (v 0) 0 with t|t|t
  · exact (hs 0 3 4 (by decide) (by decide) (by decide) (neg 0 t)
      (neg 3 (e3.symm ▸ mul_neg_of_pos_of_neg h3 t))
      (neg 4 (e4.symm ▸ mul_neg_of_pos_of_neg h4 t))).elim
  · left
    rw [t,mul_zero] at e1 e2 e3 e4
    simp only [neg_eq_zero] at e2 e1
    intro i
    fin_cases i <;> assumption
  · exact Or.inr ⟨neg 2 (by linarith only [e2,mul_pos h2 t]),
      neg 1 (by linarith only [e1,mul_pos h1 t])⟩

theorem adaptive {p r : Vec} (hp : Law p) (hr : Law r) (hs : Sparse p)
    (m : Matches (choose (ratio p)) p r) : r = p := by
  obtain ⟨q,t,ht,x,y,z⟩ := m
  have hv : Invisible (choose (ratio p)) (diff p r t) := by
    simp only [Invisible,diff_read,x,y,z,sub_self,and_self]
  have e := diff_first hp hr q t
  have neg (i : I) (h : diff p r t i < 0) : 0 < p i := by
    by_contra! hi
    exact (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le hi).trans (hr.1 i))).not_gt h
  apply diff_zero hp hr (t := t)
  unfold choose at hv
  split at hv
  · rename_i he
    exact (low_failure hp hs hv e neg).resolve_right fun a =>
      he.not_gt ((exclude hp hs a.1).1 a.2)
  · rename_i he
    exact (high_failure hp hs hv e neg).resolve_right fun a =>
      he ((exclude hp hs a.1).2 a.2).le

assert_kernel_only range
assert_kernel_only exclude
assert_kernel_only low_failure
assert_kernel_only high_failure
assert_kernel_only adaptive

/-- Retaining both alternatives with one shared H16 scale handles all
five populations with no support restriction. -/
theorem all_four {p r : Vec} (hp : Law p) (hr : Law r) (q : ratio r = ratio p)
    (t : ℝ) (x : read r low.x = t * read p low.x) (y : read r low.y = t * read p low.y)
    (z : read r low.z = t * read p low.z) (w : read r high.z = t * read p high.z) :
    r = p := by
  have hv : Invisible low (diff p r t) := by
    simp only [Invisible,diff_read,x,y,z,sub_self,and_self]
  have hu : Invisible high (diff p r t) :=
    ⟨hv.1,hv.2.1, by rw [diff_read,w,sub_self]⟩
  have e := diff_first hp hr q t
  obtain ⟨k1,h1,e1⟩ := pattern hp hv e (by decide) lowerSigns.1
  obtain ⟨k2,h2,e2⟩ := pattern hp hv e (by decide) lowerSigns.2.1
  obtain ⟨k3,h3,e3⟩ := pattern hp hv e (by decide) lowerSigns.2.2.1
  obtain ⟨k4,h4,e4⟩ := pattern hp hv e (by decide) lowerSigns.2.2.2
  norm_num at e1 e2 e3 e4
  obtain ⟨ku,hk,eu⟩ := pattern hp hu e (by decide) upperSigns.1
  norm_num at eu
  have zer : diff p r t 0 = 0 := by
    apply (mul_eq_zero.mp (show (k1+ku) * diff p r t 0 = 0 by linarith only [e1,eu])).resolve_left
    exact (add_pos h1 hk).ne'
  rw [zer,mul_zero] at e1 e2 e3 e4
  simp only [neg_eq_zero] at e2 e3
  apply diff_zero hp hr (t := t)
  intro i
  fin_cases i <;> assumption

assert_kernel_only all_four
end
end TetraStereo.Engine.RingContactMedian
