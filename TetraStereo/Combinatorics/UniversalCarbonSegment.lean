import TetraStereo.Combinatorics.HexagonCageTest

/-!
# A cubic test for intersection of two closed unit segments

Project onto each ordered pair of coordinates. A positive minor permits
Cramer's test without division. Substitution in all three coordinates
rejects skew segments whose projections alone intersect. If all minors
vanish the unit lengths force equal or opposite directions. An overlap
then includes one of the second segment's endpoints. The conditions
contain no parameters along the bonds.
-/

namespace TetraStereo.Combinatorics.UniversalCarbon

open HexagonStrip HexagonCage
open scoped InnerProductSpace

noncomputable section

def minor (u v : V) (i j : Fin 3) : ℝ := u i * v j - u j * v i

def endpoint (u w : V) : Prop :=
  0 ≤ ⟪u,w⟫_ℝ ∧ ⟪u,w⟫_ℝ ≤ 1 ∧ ⟪u,w⟫_ℝ • u = w

def cramer (u v w : V) (i j : Fin 3) : Prop :=
  let d := minor u v i j
  let a := minor w v i j
  let b := minor w u i j
  0 < d ∧ 0 ≤ a ∧ a ≤ d ∧ 0 ≤ b ∧ b ≤ d ∧ a • u = d • w + b • v

private theorem cramer_meets {u v w : V} {i j : Fin 3} (h : cramer u v w i j) :
    meets u v w := by
  let d := minor u v i j
  let a := minor w v i j
  let b := minor w u i j
  obtain ⟨hd,ha,ha',hb,hb',he⟩ := h
  refine ⟨a/d,b/d,⟨div_nonneg ha hd.le,(div_le_iff₀ hd).mpr (by simpa using ha')⟩,
    ⟨div_nonneg hb hd.le,(div_le_iff₀ hd).mpr (by simpa using hb')⟩,?_⟩
  apply_fun (fun z : V => d • z) using (smul_right_injective _ hd.ne')
  have cancel (x : ℝ) : d * (x / d) = x := by rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  simp only [smul_add,smul_smul,cancel]
  exact he

private theorem cramer_of_meets {u v w : V} (h : meets u v w) {i j : Fin 3}
    (hd : 0 < minor u v i j) : cramer u v w i j := by
  obtain ⟨s,t,hs,ht,he⟩ := h
  have hw : w = s • u - t • v := by rw [he,add_sub_cancel_right]
  have ha : minor w v i j = minor u v i j * s := by rw [hw]; simp [minor]; ring
  have hb : minor w u i j = minor u v i j * t := by rw [hw]; simp [minor]; ring
  unfold cramer
  simp only [ha,hb]
  refine ⟨hd,mul_nonneg hd.le hs.1,mul_le_of_le_one_right hd.le hs.2,
    mul_nonneg hd.le ht.1,mul_le_of_le_one_right hd.le ht.2,?_⟩
  rw [mul_smul,he,smul_add,mul_smul]

private theorem directions {u v : V} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (h : ¬ ∃ i j, 0 < minor u v i j) : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ v = k • u := by
  have hn : ∃ i, u i ≠ 0 := by
    by_contra! hn
    have hz : u = 0 := by ext i; exact hn i
    rw [hz,norm_zero] at hu
    norm_num at hu
  obtain ⟨i,hi⟩ := hn
  let k := v i / u i
  have he : v = k • u := by
    ext j
    have h₁ := le_of_not_gt (fun hh => h ⟨i,j,hh⟩ : ¬ 0 < minor u v i j)
    have h₂ := le_of_not_gt (fun hh => h ⟨j,i,hh⟩ : ¬ 0 < minor u v j i)
    unfold minor at h₁ h₂
    change v j = v i / u i * u j
    rw [div_mul_eq_mul_div,eq_div_iff hi]
    linarith
  refine ⟨k,?_,he⟩
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hu] at hv
  apply eq_or_eq_neg_of_sq_eq_sq
  linarith

private theorem endpoint_of_position {u w : V} (hu : ‖u‖^2 = 1) {a : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hw : w = a • u) : endpoint u w := by
  unfold endpoint
  rw [hw,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,mul_one]
  exact ⟨ha.1,ha.2,rfl⟩

private theorem parallel {u v w : V} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (h : ¬ ∃ i j, 0 < minor u v i j) (hm : meets u v w) :
    endpoint u w ∨ endpoint u (w+v) := by
  obtain ⟨k,hk,e⟩ := directions hu hv h
  obtain ⟨s,t,hs,ht,he⟩ := hm
  have hw : w = (s-t*k) • u := by rw [sub_smul,mul_smul,← e,he,add_sub_cancel_right]
  by_cases ha : s-t*k ∈ Set.Icc (0:ℝ) 1
  · exact Or.inl (endpoint_of_position hu ha hw)
  right
  apply endpoint_of_position hu (a := s-t*k+k)
  · simp only [Set.mem_Icc] at hs ht ha ⊢
    rw [not_and_or] at ha
    rcases hk with rfl|rfl <;> rcases ha with ha|ha <;> constructor <;> linarith
  rw [add_smul,← hw,e]

theorem segment_iff {u v w : V} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1) :
    meets u v w ↔ endpoint u w ∨ endpoint u (w+v) ∨ ∃ i j, cramer u v w i j := by
  constructor
  · intro h
    by_cases hd : ∃ i j, 0 < minor u v i j
    · obtain ⟨i,j,hd⟩ := hd
      exact Or.inr (Or.inr ⟨i,j,cramer_of_meets h hd⟩)
    exact (parallel hu hv hd h).imp_right Or.inl
  rintro (⟨ha,hb,he⟩|⟨ha,hb,he⟩|⟨i,j,h⟩)
  · exact ⟨_,0,⟨ha,hb⟩,by norm_num,by simpa using he⟩
  · exact ⟨_,1,⟨ha,hb⟩,by norm_num,by simpa using he⟩
  exact cramer_meets h

assert_kernel_only segment_iff

end

end TetraStereo.Combinatorics.UniversalCarbon
