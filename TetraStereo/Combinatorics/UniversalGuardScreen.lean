import TetraStereo.Combinatorics.UniversalGuardTurn

/-! # Clearance-scene compilation and the limiting extra angle at A -/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open HexagonStrip UniversalStereo Site
open scoped InnerProductSpace

def freeScene (t : ℚ) : List (Constraint Site) :=
  junction X U ++ (junction Y V' ++
    [.bond U A (.exactly 1),.bond V' A (.above 0),.bend U A V' (.exactly (-t)),
     .nonbond X Y {lower := some 1},
     .bond B A (.exactly 1),.bond C D (.exactly 1),
     .bond U D (.exactly 1),.bond V' D (.exactly 1),
     .hand X B C U .negative,.hand Y B C V' .positive])

private theorem unit (x : V) : ‖x‖^2 = 1 ↔ ‖x‖ = 1 := by
  simpa using sq_eq_sq₀ (norm_nonneg x) (show (0:ℝ) ≤ 1 by norm_num)

theorem free_iff (t : ℚ) {r : ℝ} (hr : 0 < r) (p : Pose) :
    (Realizes (freeScene t) p ∧ ‖p V'-p A‖ = r) ↔ Relaxed p r (t:ℝ) := by
  have angle {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = r) :
      Bend (.exactly (-t)) x y ↔ ⟪x,y⟫_ℝ = -t*r := by
    rw [Bend,hx,hy,one_mul,and_iff_right hr,Band.exactly_iff,Rat.cast_neg,div_eq_iff hr.ne']
  have clearance (z : ℝ) : Band.contains {lower := some 1} z ↔ 1 ≤ z := by
    simp [Band.contains]
  simp only [Realizes,freeScene,List.forall_mem_append,junction_iff]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Constraint.Holds,Band.exactly_iff,Band.above_iff,clearance,Rat.cast_one,Rat.cast_zero,
    Sense.accepts,Relaxed,Turns,Hands,unit]
  constructor
  · rintro ⟨⟨inj,f,g,u,_,a,w,b,c,d,e,h,k⟩,v⟩
    exact ⟨inj,⟨⟨f,g,(unit _).mpr u,by rw [v],(angle u v).mp a⟩,⟨h,k⟩,w⟩,b,c,d,e⟩
  rintro ⟨inj,⟨⟨f,g,us,vs,dot⟩,⟨h,k⟩,w⟩,b,c,d,e⟩
  have u := (unit _).mp us
  have v := (sq_eq_sq₀ (norm_nonneg _) hr.le).mp vs
  exact ⟨⟨inj,f,g,u,hr.trans_eq v.symm,(angle u v).mpr dot,w,b,c,d,e,h,k⟩,v⟩

theorem free_compiled (t : ℚ) {r : ℝ} (hr : 0 < r) (x : UniversalStereo.Coord Site → ℝ) :
    ((UniversalStereo.compile atoms (freeScene t)).Holds x ∧ ‖decode x V'-decode x A‖ = r) ↔
      Relaxed (decode x) r (t:ℝ) := by
  rw [UniversalStereo.compile_iff _ _ _ atoms_all,free_iff t hr]

theorem angleA {p : Pose} {r t : ℝ} (f : Skeleton p r t) (ba : ‖p B-p A‖^2 = 1) :
    2*⟪p B-p A,p V'-p A⟫_ℝ = r^2-1 := by
  have h := norm_sub_sq_real (p B-p Y) (p V'-p Y)
  rw [sub_sub_sub_cancel_right,← real_inner_self_eq_norm_sq (p B-p Y),
    ← real_inner_self_eq_norm_sq (p V'-p Y),f.right.xx,f.right.zz,f.right.xz] at h
  have g := norm_sub_sq_real (p B-p A) (p V'-p A)
  rw [sub_sub_sub_cancel_right,ba,f.va] at g
  linarith only [h,g]

/-- A bound for every pose, independent of the three-sphere construction. -/
theorem lower_bound {n : ℕ} (hn : 20 ≤ n) {p : Pose}
    (f : Skeleton p (1-6*tilt n/5) (tilt n)) (ba : ‖p B-p A‖^2 = 1)
    (a : Bend (.above (-1/60)) (p B-p A) (p V'-p A)) : 73 ≤ n := by
  by_contra! low
  have l : (n:ℝ) ≤ 72 := by exact_mod_cast (show n ≤ 72 by omega)
  have h : (20:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have lower : 0 < 1-6*tilt n/5 := by unfold tilt; field_simp; linarith
  have upper : 1-6*tilt n/5 ≤ 59/60 := by unfold tilt; field_simp; linarith
  have va := (sq_eq_sq₀ (norm_nonneg _) lower.le).mp f.va
  rw [Bend,(unit _).mp ba,va,one_mul,Band.above_iff,lt_div_iff₀ lower] at a
  norm_num at a
  nlinarith only [a,angleA f ba,mul_self_le_mul_self lower.le upper,upper]

assert_kernel_only free_iff
assert_kernel_only free_compiled
assert_kernel_only angleA
assert_kernel_only lower_bound
end TetraStereo.Combinatorics.Universal.Guard.Bridge
