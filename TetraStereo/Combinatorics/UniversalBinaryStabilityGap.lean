import TetraStereo.Combinatorics.UniversalBinaryStabilityDual

/-!
# Certificates by squaring and a uniform bound for every bond pair

The general test can avoid a square root by demanding positive slack
before squaring. With equal tangent weights, the support vector for
the original difference gives a simpler bound depending on two lengths.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slack (u v t : E) (r a b : ℝ) : ℝ :=
  ⟪t,u-v⟫_ℝ - r*(2 + tangent t a + tangent t b)

theorem dual_negative (u v t : E) (r a b : ℝ) :
    dual u v t r a b < 0 ↔
    0 < slack u v t r a b ∧
      ‖u+v+(r*(1/b-1/a)) • t‖^2 < slack u v t r a b ^ 2 := by
  let x := u+v+(r*(1/b-1/a)) • t
  have e : dual u v t r a b = ‖x‖ - slack u v t r a b := by
    unfold dual slack x
    ring
  rw [e,sub_neg]
  refine ⟨fun h => ?_,fun h => (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp h.2⟩
  have p := (norm_nonneg _).trans_lt h
  exact ⟨p,(sq_lt_sq₀ (norm_nonneg _) p.le).mpr h⟩

/-- Every allowed triple of displacements preserves strict obtuseness. -/
def Stable (u v : E) (r : ℝ) :=
  ∀ i j k : E, ‖i‖ ≤ r → ‖j‖ ≤ r → ‖k‖ ≤ r → ⟪u+j-i,v+k-i⟫_ℝ < 0

/-- One certificate can be reused for all triples of displacements. -/
def Certified (u v : E) (r : ℝ) :=
  ∃ (t : E) (a b : ℝ), ‖t‖ ≤ 1 ∧ 0 < a ∧ 0 < b ∧ dual u v t r a b < 0

variable {u v : E} {r : ℝ}

theorem Certified.stable (h : Certified u v r) : Stable u v r := by
  obtain ⟨_,_,_,ht,ha,hb,d⟩ := h
  exact fun _ _ _ hi hj hk => dual_obtuse hi hj hk ht ha hb d

def rate : ℝ := 2 + 2 * Real.sqrt 2

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_upper : rate < 4.829 := by
  unfold rate
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem uniform_support (u v : E) (hr : 0 ≤ r) :
    ∃ t : E, ‖t‖ ≤ 1 ∧
      dual u v t r (Real.sqrt 2) (Real.sqrt 2) ≤ ‖u+v‖ - ‖u-v‖ + r*rate := by
  obtain ⟨t,ht,eq⟩ := norming (u-v)
  have a : tangent t (Real.sqrt 2) ≤ Real.sqrt 2 := by
    unfold tangent
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  refine ⟨t,ht,?_⟩
  simp only [dual,sub_self,mul_zero,zero_smul,add_zero,eq,rate]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [a]) hr)

theorem uniform_gap {i j k : E} (hi : ‖i‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k‖ ≤ r) :
    ‖(u+j-i)+(v+k-i)‖ - ‖(u+j-i)-(v+k-i)‖ ≤ ‖u+v‖ - ‖u-v‖ + r*rate := by
  obtain ⟨_,ht,e⟩ := uniform_support u v ((norm_nonneg _).trans hi)
  exact (dual_bound hi hj hk ht (by positivity) (by positivity)).trans e

theorem cert_of_gap (hr : 0 ≤ r) (gap : ‖u+v‖ + r*rate < ‖u-v‖) :
    Certified u v r := by
  obtain ⟨t,ht,e⟩ := uniform_support u v hr
  exact ⟨t,_,_,ht,by positivity,by positivity,e.trans_lt (by linarith only [gap])⟩

assert_kernel_only dual_negative
assert_kernel_only Certified.stable
assert_kernel_only rate_pos
assert_kernel_only rate_upper
assert_kernel_only uniform_support
assert_kernel_only uniform_gap
assert_kernel_only cert_of_gap
end
end TetraStereo.Combinatorics.Universal.Binary
