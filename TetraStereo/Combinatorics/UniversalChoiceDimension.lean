import TetraStereo.Combinatorics.UniversalChoiceDimensionBound

/-!
# The same twelve observations force a distance in 3D and permit a full interval in 4D

Labels 0,1,2,3,4,5 denote O,Z,A,B,C,D. Every realization constructed
below is injective, including the antipodal endpoint in four dimensions.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Recorded {n : ℕ} (ε : ℝ) (p : Fin 6 → Space n) :=
  Measured ε (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

theorem stable {ε : ℝ} {p : Fin 6 → Space 3} (h : Recorded ε p) (small : ε ≤ 1/100) :
    |‖p 4 - p 5‖^2 - 2| ≤ 12*ε := Measured.stable h finrank_euclideanSpace_fin small

private theorem distinct {n : ℕ} {p : Fin 6 → Space n} (h : Recorded 0 p)
    (ac : p 2 ≠ p 4) (bd : p 3 ≠ p 5) (cd : p 4 ≠ p 5) : Function.Injective p := by
  have rad {x y : Space n} (k : UnitSq 0 (y-x)) : x ≠ y := by
    rintro rfl; norm_num [UnitSq] at k
  have side {x y : Space n} (k : TwoSq 0 x y) : x ≠ y := by
    rintro rfl; norm_num [TwoSq] at k
  rw [← List.nodup_ofFn,show List.ofFn p = [p 0,p 1,p 2,p 3,p 4,p 5] by rfl]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  unfold Recorded at h
  exact ⟨⟨rad h.oz,rad h.oa,rad h.ob,rad h.oc,rad h.od⟩,
    ⟨side h.za,side h.zb,side h.zc,side h.zd⟩,
    ⟨side h.ab,ac,side h.ad⟩,⟨side h.bc,bd⟩,cd⟩

noncomputable def physical : Fin 6 → Space 3 :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[0,1,0],!₂[0,0,1],!₂[0,-1,0],!₂[0,0,-1]]

@[local simp] private theorem physical0 : physical 0 = !₂[0,0,0] := rfl
@[local simp] private theorem physical1 : physical 1 = !₂[1,0,0] := rfl
@[local simp] private theorem physical2 : physical 2 = !₂[0,1,0] := rfl
@[local simp] private theorem physical3 : physical 3 = !₂[0,0,1] := rfl
@[local simp] private theorem physical4 : physical 4 = !₂[0,-1,0] := rfl
@[local simp] private theorem physical5 : physical 5 = !₂[0,0,-1] := rfl

theorem reference : Recorded 0 physical ∧ Function.Injective physical ∧
    ‖physical 4 - physical 5‖^2 = 2 := by
  have h : Recorded 0 physical := by
    constructor <;>
      norm_num [UnitSq,TwoSq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
        Real.norm_eq_abs,sq_abs]
  refine ⟨h,distinct h ?_ ?_ ?_,Measured.exact h finrank_euclideanSpace_fin⟩
  · intro e
    have := congrArg (fun v : Space 3 => v 1) e
    change (1:ℝ) = -1 at this
    norm_num at this
  · intro e
    have := congrArg (fun v : Space 3 => v 2) e
    change (1:ℝ) = -1 at this
    norm_num at this
  intro e
  have := congrArg (fun v : Space 3 => v 1) e
  change (-1:ℝ) = 0 at this
  norm_num at this

/-- Rotate D in the last two coordinates, keeping its B coordinate nonpositive. -/
noncomputable def lift (t : ℝ) : Fin 6 → Space 4 :=
  ![!₂[0,0,0,0],!₂[1,0,0,0],!₂[0,1,0,0],!₂[0,0,1,0],
    !₂[0,0,0,1],!₂[0,0,-Real.sqrt (1-t^2),t]]

@[local simp] private theorem lift0 (t : ℝ) : lift t 0 = !₂[0,0,0,0] := rfl
@[local simp] private theorem lift1 (t : ℝ) : lift t 1 = !₂[1,0,0,0] := rfl
@[local simp] private theorem lift2 (t : ℝ) : lift t 2 = !₂[0,1,0,0] := rfl
@[local simp] private theorem lift3 (t : ℝ) : lift t 3 = !₂[0,0,1,0] := rfl
@[local simp] private theorem lift4 (t : ℝ) : lift t 4 = !₂[0,0,0,1] := rfl
@[local simp] private theorem lift5 (t : ℝ) : lift t 5 = !₂[0,0,-Real.sqrt (1-t^2),t] := rfl

theorem family (t : ℝ) (l : -1 ≤ t) (r : t < 1) :
    Recorded 0 (lift t) ∧ Function.Injective (lift t) ∧
    ‖lift t 4 - lift t 5‖^2 = 2 - 2*t := by
  have hh : 0 ≤ 1-t^2 := by nlinarith
  have h : Recorded 0 (lift t) := by
    constructor <;>
      norm_num [UnitSq,TwoSq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt hh]
  refine ⟨h,distinct h ?_ ?_ ?_,?_⟩
  · intro e
    have := congrArg (fun v : Space 4 => v 1) e
    change (1:ℝ) = 0 at this
    norm_num at this
  · intro e
    have := congrArg (fun v : Space 4 => v 2) e
    change (1:ℝ) = -Real.sqrt (1-t^2) at this
    linarith [Real.sqrt_nonneg (1-t^2)]
  · intro e
    have := congrArg (fun v : Space 4 => v 3) e
    change (1:ℝ) = t at this
    linarith
  norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hh]
  ring

theorem antipodal : Recorded 0 (lift (-1)) ∧ Function.Injective (lift (-1)) ∧
    ‖lift (-1) 4 - lift (-1) 5‖^2 = 4 := by
  rw [show (4:ℝ) = 2 - 2 * (-1) by norm_num]
  exact family (-1) le_rfl (by norm_num)

theorem available (s : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 4) :
    ∃ p : Fin 6 → Space 4, Recorded 0 p ∧ Function.Injective p ∧ ‖p 4 - p 5‖^2 = s := by
  obtain ⟨h,i,d⟩ := family (1-s/2) (by linarith [hs.2]) (by linarith [hs.1])
  exact ⟨_,h,i,d.trans (by ring)⟩

def Attainable (n : ℕ) (s : ℝ) :=
  ∃ p : Fin 6 → Space n, Recorded 0 p ∧ Function.Injective p ∧ ‖p 4 - p 5‖^2 = s

theorem physical_range (s : ℝ) : Attainable 3 s ↔ s = 2 := by
  constructor
  · rintro ⟨p,h,_,rfl⟩
    exact Measured.exact h finrank_euclideanSpace_fin
  rintro rfl
  exact ⟨physical,reference⟩

theorem lifted_range (s : ℝ) : Attainable 4 s ↔ s ∈ Set.Ioc (0:ℝ) 4 := by
  refine ⟨?_,available s⟩
  rintro ⟨p,h,i,rfl⟩
  unfold Recorded at h
  have e := norm_sub_sq_real (p 4-p 0) (p 5-p 0)
  rw [sub_sub_sub_cancel_right] at e
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (i.ne (by decide)))),?_⟩
  linarith only [e,abs_le.mp h.oc,abs_le.mp h.od,abs_le.mp (h.oc.dot h.od)]

assert_kernel_only stable
assert_kernel_only reference
assert_kernel_only family
assert_kernel_only antipodal
assert_kernel_only available
assert_kernel_only physical_range
assert_kernel_only lifted_range

end TetraStereo.Combinatorics.Universal.Choice.Dimension

