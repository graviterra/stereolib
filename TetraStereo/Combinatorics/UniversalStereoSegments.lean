import TetraStereo.Combinatorics.UniversalCarbonArithmetic

/-!
# Disjoint closed segments of unequal lengths

For nonparallel directions a nonzero projected minor tests the unique
intersection in that projection, then checks all three coordinates.
In the parallel case one must also test whether the first segment
starts inside the second one. A zero length is allowed at either end.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

open HexagonCage

def onRayPart (u w : V) : Prop :=
  ∃ s ∈ Set.Icc (0:ℝ) 1, s • u = w

def onPartTest {α : Type} (u w : Vec α) : Formula α :=
  let d := sqExpr u
  let a := innerExpr u w
  .or (.eq (sqExpr w) 0) (.and (.lt 0 d) (.and (.le 0 a)
    (.and (.le a d) (vecEq (scale a u) (scale d w)))))

private theorem onPart_iff (u w : V) :
    onRayPart u w ↔ ‖w‖^2 = 0 ∨
    (0 < ‖u‖^2 ∧ 0 ≤ ⟪u,w⟫_ℝ ∧ ⟪u,w⟫_ℝ ≤ ‖u‖^2 ∧
      ⟪u,w⟫_ℝ • u = ‖u‖^2 • w) := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    by_cases hu : u = 0
    · simp [hu]
    have hd : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    right
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact ⟨hd,mul_nonneg hs.1 hd.le,mul_le_of_le_one_left hd.le hs.2,
      by rw [mul_comm,mul_smul]⟩
  · rintro (h|⟨hd,ha,ha',he⟩)
    · rw [sq_eq_zero_iff,norm_eq_zero] at h
      exact ⟨0,by norm_num,by simp [h]⟩
    refine ⟨⟪u,w⟫_ℝ/‖u‖^2,⟨div_nonneg ha hd.le,(div_le_iff₀ hd).mpr (by simpa using ha')⟩,?_⟩
    apply smul_right_injective _ hd.ne'
    change ‖u‖^2 • _ = ‖u‖^2 • _
    rw [smul_smul,mul_comm,div_mul_cancel₀ _ hd.ne',he]

private theorem cramer_iff_solution {u v w : V} {i j : Fin 3}
    (hd : 0 < minor u v i j) : cramer u v w i j ↔ meets u v w := by
  let d := minor u v i j
  let a := minor w v i j
  let b := minor w u i j
  constructor
  · rintro ⟨_,ha,ha',hb,hb',he⟩
    refine ⟨a/d,b/d,⟨div_nonneg ha hd.le,(div_le_iff₀ hd).mpr (by simpa using ha')⟩,
      ⟨div_nonneg hb hd.le,(div_le_iff₀ hd).mpr (by simpa using hb')⟩,?_⟩
    apply smul_right_injective _ hd.ne'
    have cancel (x : ℝ) : d * (x / d) = x := by rw [mul_comm,div_mul_cancel₀ _ hd.ne']
    change d • _ = d • _
    simp only [smul_add,smul_smul,cancel]
    exact he
  · rintro ⟨s,t,hs,ht,he⟩
    have hw : w = s • u - t • v := by rw [he,add_sub_cancel_right]
    have ha : minor w v i j = minor u v i j * s := by rw [hw]; simp [minor]; ring
    have hb : minor w u i j = minor u v i j * t := by rw [hw]; simp [minor]; ring
    unfold cramer
    simp only [ha,hb]
    refine ⟨hd,mul_nonneg hd.le hs.1,mul_le_of_le_one_right hd.le hs.2,
      mul_nonneg hd.le ht.1,mul_le_of_le_one_right hd.le ht.2,?_⟩
    rw [mul_smul,he,smul_add,mul_smul]

private theorem parallel_contact {u v w : V} (h : meets u v w)
    (hn : ¬ ∃ i j, 0 < minor u v i j) :
    onRayPart u w ∨ onRayPart u (w+v) ∨ onRayPart v (-w) := by
  obtain ⟨s,t,hs,ht,he⟩ := h
  by_cases hu : u = 0
  · right; right
    refine ⟨t,ht,?_⟩
    rw [hu,smul_zero] at he
    exact eq_neg_of_add_eq_zero_right he.symm
  have hn' : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact hu (by ext i; exact h' i)
  obtain ⟨i,hi⟩ := hn'
  let k := v i / u i
  have hv : v = k • u := by
    ext j
    have h₁ := le_of_not_gt (fun hh => hn ⟨i,j,hh⟩ : ¬ 0 < minor u v i j)
    have h₂ := le_of_not_gt (fun hh => hn ⟨j,i,hh⟩ : ¬ 0 < minor u v j i)
    unfold minor at h₁ h₂
    change v j = v i / u i * u j
    rw [div_mul_eq_mul_div,eq_div_iff hi]
    linarith
  let a := s-t*k
  have hw : w = a • u := by rw [show a = s-t*k by rfl,sub_smul,mul_smul,← hv,he,add_sub_cancel_right]
  by_cases ha : a ∈ Set.Icc (0:ℝ) 1
  · exact .inl ⟨a,ha,hw.symm⟩
  by_cases hb : a+k ∈ Set.Icc (0:ℝ) 1
  · exact .inr (.inl ⟨a+k,hb,by rw [add_smul,← hw,← hv]⟩)
  right; right
  have e : a + t*k = s := sub_add_cancel _ _
  have h0 : 0 ∈ Set.uIcc a (a+k) := by
    rw [Set.mem_uIcc]
    simp only [Set.mem_Icc,not_and_or,not_le] at ha hb
    rcases le_total 0 k with hk|hk
    · have h₁ := mul_nonneg ht.1 hk
      have h₂ := mul_le_of_le_one_left hk ht.2
      left
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> constructor <;>
        linarith only [h₁,h₂,ha,hb,e,hs.1,hs.2]
    · have h₁ := mul_nonpos_of_nonneg_of_nonpos ht.1 hk
      have h₂ := mul_le_mul_of_nonpos_right ht.2 hk
      right
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> constructor <;>
        linarith only [h₁,h₂,ha,hb,e,hs.1,hs.2]
  have cont : Continuous (fun z : ℝ => a + z*k) := by fun_prop
  have h0' : (0:ℝ) ∈ Set.uIcc (a+0*k) (a+1*k) := by simpa using h0
  obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc (a:=(0:ℝ)) (b:=1) cont.continuousOn h0'
  rw [Set.uIcc_of_le zero_le_one] at hz
  change a + z*k = 0 at hz'
  exact ⟨z,hz,by rw [hv,smul_smul,hw,show z*k = -a by linarith,neg_smul]⟩

theorem segment_contact (u v w : V) :
    meets u v w ↔ onRayPart u w ∨ onRayPart u (w+v) ∨ onRayPart v (-w) ∨
      ∃ i j, cramer u v w i j := by
  constructor
  · intro h
    by_cases hd : ∃ i j, 0 < minor u v i j
    · obtain ⟨i,j,hij⟩ := hd
      exact .inr (.inr (.inr ⟨i,j,(cramer_iff_solution hij).mpr h⟩))
    exact (parallel_contact h hd).imp_right (Or.imp_right Or.inl)
  · rintro (⟨s,hs,e⟩|⟨s,hs,e⟩|⟨t,ht,e⟩|⟨i,j,h⟩)
    · exact ⟨s,0,hs,by norm_num,by simpa using e⟩
    · exact ⟨s,1,hs,by norm_num,by simpa using e⟩
    · exact ⟨0,t,by norm_num,ht,by rw [zero_smul,e,add_neg_cancel]⟩
    exact (cramer_iff_solution h.1).mp h

def contactTest {α : Type} (u v w : Vec α) : Formula α :=
  .or (onPartTest u w) (.or (onPartTest u (plus w v))
    (.or (onPartTest v (scale (-1) w))
      (.any (List.finRange 3) fun i => .any (List.finRange 3) fun j => cramerExpr u v w i j)))

theorem contactTest_iff {α : Type} (ρ : α → ℝ) (u v w : Vec α) :
    (contactTest u v w).Holds ρ ↔ meets (Vec.realize ρ u) (Vec.realize ρ v) (Vec.realize ρ w) := by
  rw [segment_contact]
  simp [contactTest,onPartTest,onPart_iff]

assert_kernel_only segment_contact
assert_kernel_only contactTest_iff

end TetraStereo.Combinatorics.UniversalStereo
