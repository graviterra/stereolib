import TetraStereo.Engine.RingContactReading

/-!
# Worst ambiguity and minimax error of a single contact

A worst-case pair can always be chosen with one pure population. Among all
functions of the scalar reading, the midpoint of the feasible population
interval achieves the smallest worst absolute error.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactRisk
open RingContactRange RingContactOrder RingContactReading
noncomputable section

def diameter (t : Test) : ℝ :=
  if t.gap ≤ 0 then 1 else threshold (max t.left t.right) t.gap

theorem overlap_bound {t : Test} {p q : ℝ} (hp : unit p) (hq : unit q)
    (h : overlap t p q) : q-p ≤ diameter t := by
  unfold diameter
  split
  · linarith only [hp.1,hq.2]
  next hneg =>
    have l := le_max_left t.left t.right
    have r := le_max_right t.left t.right
    have pos := add_pos_of_nonneg_of_pos ((widths t).1.trans l) (lt_of_not_ge hneg)
    apply (le_div_iff₀ pos).mpr
    unfold overlap at h
    linarith only [h,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hq.2),
      mul_le_mul_of_nonneg_left r hp.1]

theorem boundary (t : Test) :
    ∃ p q, unit p ∧ unit q ∧ p ≤ q ∧ (p = 0 ∨ q = 1) ∧
      overlap t p q ∧ q-p = diameter t := by
  have z : unit 0 := ⟨le_rfl,zero_le_one⟩
  have o : unit 1 := ⟨zero_le_one,le_rfl⟩
  unfold diameter
  rcases le_or_gt t.gap 0 with h|h
  · exact ⟨0,1,z,o,zero_le_one,Or.inl rfl,blind h z o zero_le_one,by rw [if_pos h,sub_zero]⟩
  rw [if_neg (not_le.mpr h)]
  rcases le_total t.right t.left with l|r
  · rw [max_eq_left l]
    obtain ⟨u,e⟩ := threshold_laws (widths t).1 h
    exact ⟨0,_,z,u,u.1,Or.inl rfl,by unfold overlap; linarith only [e],sub_zero _⟩
  · rw [max_eq_right r]
    obtain ⟨u,e⟩ := threshold_laws (widths t).2 h
    have v : unit (1-threshold t.right t.gap) :=
      ⟨sub_nonneg.mpr u.2,sub_le_self _ u.1⟩
    exact ⟨_,1,v,o,v.2,Or.inr rfl,by unfold overlap; linarith only [e],by ring⟩

theorem monotone {L S : Test} (h : Dominates L S) : diameter L ≤ diameter S := by
  obtain ⟨p,q,hp,hq,pq,_,o,e⟩ := boundary L
  rw [← e]
  exact overlap_bound hp hq (h p q hp hq pq o)

variable {X : Type*} {J : X → Bool} {F : X → ℝ} {t : Test}

theorem shared_bound (hf : Exact J F t.r) {p q : ℝ} (h : shares J F t.e p q) :
    |q-p| ≤ diameter t := by
  obtain ⟨y,a,b⟩ := h
  have ok : y-t.e ≤ y+t.e := by linarith only [t.err]
  have hp := ((band_iff hf p _ _ ok).mp a).1
  have hq := ((band_iff hf q _ _ ok).mp b).1
  rcases le_total p q with pq|qp
  · rw [abs_of_nonneg (sub_nonneg.mpr pq)]
    exact overlap_bound hp hq ((collision hf hp hq pq).mp ⟨y,a,b⟩)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr qp)]
    exact overlap_bound hq hp ((collision hf hq hp qp).mp ⟨y,b,a⟩)

theorem attained (hf : Exact J F t.r) :
    ∃ p q, unit p ∧ unit q ∧ p ≤ q ∧ (p = 0 ∨ q = 1) ∧
      shares J F t.e p q ∧ q-p = diameter t := by
  obtain ⟨p,q,hp,hq,pq,b,o,e⟩ := boundary t
  exact ⟨p,q,hp,hq,pq,b,(collision hf hp hq pq).mpr o,e⟩

/-- Only values at feasible readings affect the worst error. -/
def midpoint (t : Test) (y : ℝ) : ℝ :=
  (low t.r (y-t.e) (y+t.e) + high t.r (y-t.e) (y+t.e))/2

def Guarantees (J : X → Bool) (F : X → ℝ) (e : ℝ) (estimate : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ p y, fits J F p (y-e) (y+e) → |estimate y - p| ≤ r

theorem midpoint_bound (hf : Exact J F t.r) :
    Guarantees J F t.e (midpoint t) (diameter t / 2) := by
  intro p y h
  have inv := fun x => fits_iff hf x (y-t.e) (y+t.e)
  obtain ⟨l,u⟩ := (inv p).mp h
  have lu := l.trans u
  have b := shared_bound hf ⟨y,(inv _).mpr ⟨le_rfl,lu⟩,(inv _).mpr ⟨lu,le_rfl⟩⟩
  rw [abs_of_nonneg (sub_nonneg.mpr lu)] at b
  unfold midpoint
  rw [abs_le]
  constructor <;> linarith only [l,u,b]

theorem minimax_iff (hf : Exact J F t.r) (r : ℝ) :
    (∃ estimate, Guarantees J F t.e estimate r) ↔ diameter t / 2 ≤ r := by
  constructor
  · rintro ⟨estimate,h⟩
    obtain ⟨p,q,_,_,_,_,⟨y,a,b⟩,e⟩ := attained hf
    linarith only [e,(abs_le.mp (h p y a)).2,(abs_le.mp (h q y b)).1]
  · intro hr
    exact ⟨midpoint t,fun p y h => (midpoint_bound hf p y h).trans hr⟩

assert_kernel_only overlap_bound
assert_kernel_only boundary
assert_kernel_only monotone
assert_kernel_only shared_bound
assert_kernel_only attained
assert_kernel_only midpoint_bound
assert_kernel_only minimax_iff
end
end TetraStereo.Engine.RingContactRisk
