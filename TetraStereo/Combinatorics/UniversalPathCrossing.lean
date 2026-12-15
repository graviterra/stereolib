import TetraStereo.Combinatorics.UniversalPathArms

/-! # Exact first contact in the two equilateral octagons

All comparisons are in units of carbon-bond length. Contacts at endpoints
count. The upper limit 4/5 is a sufficient limit for the other estimates. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def inward : ℝ := 1-a+2*s*h
def threshold : ℝ := a / inward

theorem bounds : 0 < threshold ∧ threshold < 109/154 := by
  have ls : 7/10 < s := by nlinarith [s_bounds.1,s_sq]
  have lh : 2/3 < h := by nlinarith [h_pos,h_sq]
  have lb : 17/15 < inward := by
    unfold inward a
    nlinarith
  have pos : 0 < inward := by linarith
  have ha : 0 < a := by unfold a; linarith [s_bounds.2]
  exact ⟨div_pos ha pos,(div_lt_iff₀ pos).mpr (by unfold a; linarith)⟩

def axial (e : Bool) := 1-a + (if e then s else -s) * (2*h)
def height (e : Bool) := h - (if e then s else -s) * (2*(1-a))

theorem axial_le (e : Bool) : axial e ≤ inward := by
  unfold axial inward
  cases e <;> simp <;> nlinarith [h_pos,s_bounds.1]

theorem inward_pos : 0 < inward := by
  unfold inward a
  nlinarith [s_bounds.1,h_pos]

theorem direction0 (e : Bool) :
    dir false 0 e = !₂[-axial e,0,height e] := by
  change ray (point false 1 - point false 0) (point false 7 - point false 0) _ = _
  ext i
  cases e <;> fin_cases i <;> simp [ray,cp,point,axial,height] <;> ring_nf <;> simp

theorem direction4 (e : Bool) :
    dir false 4 e = !₂[axial e,0,height e] := by
  change ray (point false 5 - point false 4) (point false 3 - point false 4) _ = _
  ext i
  cases e <;> fin_cases i <;> simp [ray,cp,point,axial,height,z] <;> ring_nf <;> simp

variable {r : ℝ}

theorem hit (big : threshold ≤ r) :
    ¬ Separated (point false 0) (tip false r 0 true) (point false 4) (tip false r 4 true) := by
  have pos := bounds.1.trans_le big
  let t := threshold/r
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos bounds.1 pos).le,(div_le_one pos).mpr big⟩
  intro dis
  apply dis t t ht ht
  have eq : threshold * axial true = a := by
    have e : axial true = inward := by simp [axial,inward]; ring
    rw [e,threshold,div_mul_cancel₀ _ inward_pos.ne']
  simp only [tip,add_sub_cancel_left,direction0,direction4,
    smul_smul,show t*r = threshold from div_mul_cancel₀ _ pos.ne']
  ext i
  fin_cases i <;> simp [point,z]; linarith

theorem pass (pos : 0 < r) (small : r < threshold) (e d : Bool) :
    Separated (point false 0) (tip false r 0 e) (point false 4) (tip false r 4 d) := by
  have less := (lt_div_iff₀ inward_pos).mp small
  have side (k : Bool) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : t*r*axial k < a :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (axial_le k) (mul_nonneg ht.1 pos.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left pos.le ht.2) inward_pos.le)) less
  intro t u ht hu same
  simp only [tip,add_sub_cancel_left,direction0,direction4,smul_smul] at same
  have eq := congrArg (fun v : V => v 0) same
  simp [point] at eq
  linarith [side e t ht,side d u hu]

def Clear (f : Bool) (r : ℝ) :=
  (∀ i j : Label, i ≠ j → i ≠ j+1 → i+1 ≠ j →
    Separated (point f i) (point f (i+1)) (point f j) (point f (j+1))) ∧
  (∀ i j e, i ≠ j → i ≠ j+1 →
    Separated (point f i) (tip f r i e) (point f j) (point f (j+1))) ∧
  (∀ i j e d, i ≠ j →
    Separated (point f i) (tip f r i e) (point f j) (tip f r j d))

theorem clear_iff (f : Bool) (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) :
    Clear f r ↔ f = true ∨ r < threshold := by
  constructor
  · intro ok
    cases f
    · exact .inr (lt_of_not_ge fun big => hit big (ok.2.2 0 4 true true (by decide)))
    exact .inl rfl
  intro h
  refine ⟨disjoint f,arm_bond f hr,?_⟩
  intro i j e d ne
  by_cases exc : f = false ∧ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0))
  · obtain ⟨rfl,keys⟩ := exc
    have lt := h.resolve_left (by decide)
    rcases keys with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pass hr.1 lt e d
    exact fun t u ht hu eq => pass hr.1 lt d e u t hu ht eq.symm
  apply other_arms f hr i j e d ne
  cases f
  · exact .inr fun key => exc ⟨rfl,key⟩
  exact .inl rfl

assert_kernel_only bounds
assert_kernel_only pass
assert_kernel_only hit
assert_kernel_only clear_iff

end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
