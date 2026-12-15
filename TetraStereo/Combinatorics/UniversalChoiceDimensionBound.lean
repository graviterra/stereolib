import TetraStereo.Combinatorics.UniversalChoiceDimensionFrame

/-!
# A linearly stable missing contact specific to three dimensions

Only twelve squared distances are measured. At the origin the vectors
Z,A,B form a frame. Since C has small dots with Z and B, its coefficient
along B is small. D has small dots with Z and A, so C and D have small
dot product too. This argument uses no near-coincidence assumption.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def TwoSq (ε : ℝ) (a b : V) := |‖a-b‖^2 - 2| ≤ ε

structure Measured (ε : ℝ) (o z a b c d : V) : Prop where
  oz : UnitSq ε (z-o)
  oa : UnitSq ε (a-o)
  ob : UnitSq ε (b-o)
  oc : UnitSq ε (c-o)
  od : UnitSq ε (d-o)
  za : TwoSq ε z a
  zb : TwoSq ε z b
  zc : TwoSq ε z c
  zd : TwoSq ε z d
  ab : TwoSq ε a b
  bc : TwoSq ε b c
  ad : TwoSq ε a d

structure Nearly (ε : ℝ) (z a b c d : V) : Prop extends Frame ε z a b where
  uc : UnitSq ε c
  ud : UnitSq ε d
  zc : SmallDot ε z c
  zd : SmallDot ε z d
  bc : SmallDot ε b c
  ad : SmallDot ε a d

variable {ε : ℝ} {o z a b c d : V}

theorem TwoSq.small (h : TwoSq ε a b) (ha : UnitSq ε (a-o)) (hb : UnitSq ε (b-o)) :
    SmallDot ε (a-o) (b-o) := by
  have e := norm_sub_sq_real (a-o) (b-o)
  rw [sub_sub_sub_cancel_right] at e
  rw [SmallDot,abs_le]
  constructor <;> linarith only [e,abs_le.mp h,abs_le.mp ha,abs_le.mp hb]

theorem Measured.center (h : Measured ε o z a b c d) :
    Nearly ε (z-o) (a-o) (b-o) (c-o) (d-o) :=
  ⟨⟨h.oz,h.oa,h.ob,h.za.small h.oz h.oa,h.zb.small h.oz h.ob,h.ab.small h.oa h.ob⟩,
    h.oc,h.od,h.zc.small h.oz h.oc,h.zd.small h.oz h.od,h.bc.small h.ob h.oc,
    h.ad.small h.oa h.od⟩

theorem Nearly.mass_bound (h : Nearly ε z a b c d) {t : Fin 3 → ℝ}
    (ht : synth z a b t = c) :
    (1 - 9/2 * ε) * mass t ≤ 1 + 4*ε := by
  have e := h.estimate t
  rw [ht] at e
  linarith only [e,h.uc.dot h.ua,show |⟪c,z⟫_ℝ| ≤ 3/2*ε from h.zc.flip,
    show |⟪c,b⟫_ℝ| ≤ 3/2*ε from h.bc.flip]

theorem Nearly.dot_bound (h : Nearly ε z a b c d) {t : Fin 3 → ℝ}
    (ht : synth z a b t = c) : |⟪c,d⟫_ℝ| ≤ (3/2 + 3 * mass t) * ε := by
  have e := (h.rows t).2.2
  rw [ht] at e
  have r : |⟪c,b⟫_ℝ| ≤ 3/2 * ε := h.bc.flip
  have f : |⟪z,d⟫_ℝ| ≤ 3/2 * ε := h.zd
  have g : |⟪a,d⟫_ℝ| ≤ 3/2 * ε := h.ad
  have k := h.ub.dot h.ud
  rw [← ht]
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul]
  unfold mass at e ⊢
  linarith only [e,r,mul_le_mul_of_nonneg_left f (abs_nonneg (t 0)),
    mul_le_mul_of_nonneg_left g (abs_nonneg (t 1)),
    mul_le_mul_of_nonneg_left k (abs_nonneg (t 2)),mul_nonneg h.uc.nonneg (abs_nonneg (t 2))]

theorem Nearly.contact_bound (h : Nearly ε z a b c d) {t : Fin 3 → ℝ}
    (ht : synth z a b t = c) :
    |‖c-d‖^2 - 2| ≤ (5 + 6 * mass t) * ε := by
  rw [norm_sub_sq_real,abs_le]
  constructor <;> linarith only [abs_le.mp (h.dot_bound ht),abs_le.mp h.uc,abs_le.mp h.ud]

variable [FiniteDimensional ℝ V]

theorem Measured.stable (h : Measured ε o z a b c d) (dim : Module.finrank ℝ V = 3)
    (small : ε ≤ 1/100) : |‖c-d‖^2 - 2| ≤ 12 * ε := by
  let f := h.center
  obtain ⟨t,ht⟩ := f.toFrame.spans dim (by linarith) (c-o)
  have e := f.mass_bound ht
  have hm : mass t ≤ 11/10 := by
    have nn : 0 ≤ mass t := by unfold mass; positivity
    linarith only [e,small,mul_le_mul_of_nonneg_right small nn]
  have k := f.contact_bound ht
  rw [sub_sub_sub_cancel_right] at k
  linarith only [k,mul_le_mul_of_nonneg_right hm h.oc.nonneg,h.oc.nonneg]

theorem Measured.exact (h : Measured 0 o z a b c d) (dim : Module.finrank ℝ V = 3) :
    ‖c-d‖^2 = 2 := by
  simpa [sub_eq_zero] using h.stable dim (by norm_num)

/-- A coarser bound works at every tolerance. For large errors the two
radial constraints alone suffice. -/
theorem Measured.global (h : Measured ε o z a b c d) (dim : Module.finrank ℝ V = 3) :
    |‖c-d‖^2 - 2| ≤ 24 * ε := by
  rcases le_total ε (1/10) with small|large
  · let f := h.center
    obtain ⟨t,ht⟩ := f.toFrame.spans dim small (c-o)
    have e := f.mass_bound ht
    have hm : mass t ≤ 3 := by
      have nn : 0 ≤ mass t := by unfold mass; positivity
      linarith only [e,small,mul_le_mul_of_nonneg_right small nn]
    have k := f.contact_bound ht
    rw [sub_sub_sub_cancel_right] at k
    linarith only [k,mul_le_mul_of_nonneg_right hm h.oc.nonneg,h.oc.nonneg]
  have e := norm_sub_sq_real (c-o) (d-o)
  rw [sub_sub_sub_cancel_right] at e
  rw [abs_le]
  constructor <;> linarith only [large,e,sq_nonneg ‖c-d‖,abs_le.mp h.oc,abs_le.mp h.od,
    abs_le.mp (h.oc.dot h.od)]

assert_kernel_only Measured.center
assert_kernel_only Nearly.mass_bound
assert_kernel_only Nearly.dot_bound
assert_kernel_only Nearly.contact_bound
assert_kernel_only Measured.stable
assert_kernel_only Measured.exact
assert_kernel_only Measured.global

end TetraStereo.Combinatorics.Universal.Choice.Dimension
