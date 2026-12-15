import TetraStereo.Combinatorics.UniversalChoiceDimensionSharpLift

/-!
# An injective witness exceeding eleven times the measurement error

The construction works for every positive tolerance through 1/100.
The extra quadratic term from the alternating axial offsets dominates
the cubic chord correction.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp

open scoped InnerProductSpace

variable {ε : ℝ}

private theorem separated {p : Fin 6 → Point} (s : ε ≤ 1/100) (h : Recorded ε p)
    (ac : p 2 ≠ p 4) (bd : p 3 ≠ p 5) (cd : p 4 ≠ p 5) : Function.Injective p := by
  have rad {x y : Point} (k : UnitSq ε (y-x)) : x ≠ y := by
    rintro rfl
    norm_num [UnitSq] at k
    linarith
  have side {x y : Point} (k : TwoSq ε x y) : x ≠ y := by
    rintro rfl
    norm_num [TwoSq] at k
    linarith
  rw [← List.nodup_ofFn,show List.ofFn p = [p 0,p 1,p 2,p 3,p 4,p 5] by rfl]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  unfold Recorded at h
  exact ⟨⟨rad h.oz,rad h.oa,rad h.ob,rad h.oc,rad h.od⟩,
    ⟨side h.za,side h.zb,side h.zc,side h.zd⟩,
    ⟨side h.ab,ac,side h.ad⟩,⟨side h.bc,bd⟩,cd⟩

private theorem rim {x : Point} {t : ℝ} (h : 0 ≤ ε) (n : ‖x‖^2 = radius ε)
    (p : ⟪pole,x⟫_ℝ = 0) (ht : t^2 = ε^2/4) : UnitSq ε (put x t - 0) := by
  rw [UnitSq,sub_zero,put_sq n p ht,add_sub_cancel_left,abs_of_nonneg h]

private theorem consecutive {x y : Point} (h : 0 ≤ ε) (k : ‖x-y‖^2 = 2-ε) :
    TwoSq ε x y := by
  rw [TwoSq,k,abs_le]
  constructor <;> linarith

private theorem recorded (h : 0 ≤ ε) (s : ε ≤ 1/100) {a b c d : Point}
    (da : Arc (radius ε) (twiceDot ε) pole d a)
    (ab : Arc (radius ε) (twiceDot ε) pole a b)
    (bc : Arc (radius ε) (twiceDot ε) pole b c) :
    Measured ε 0 (axis ε) (put a (-ε/2)) (put b (ε/2)) (put c (-ε/2)) (put d (ε/2)) := by
  refine ⟨?_,rim h da.right da.second (by ring),rim h ab.right ab.second (by ring),
    rim h bc.right bc.second (by ring),rim h da.left da.first (by ring),
    axis_test h s da.right da.second (.inr rfl),axis_test h s ab.right ab.second (.inl rfl),
    axis_test h s bc.right bc.second (.inr rfl),axis_test h s da.left da.first (.inl rfl),
    consecutive h ab.contact,consecutive h ?_,consecutive h da.reverse.contact⟩
  · rw [UnitSq,sub_zero,axis_sq s,abs_le]
    constructor <;> linarith
  rw [norm_sub_rev]
  exact bc.reverse.contact

theorem lower (h : 0 < ε) (small : ε ≤ 1/100) :
    ∃ p : Fin 6 → Space 3, Recorded ε p ∧ Function.Injective p ∧
      ‖p 4 - p 5‖^2 - 2 = 11*ε + 2*ε^2 - (3*ε + ε^2/2)^3 / (1+ε-ε^2/4)^2 ∧
      11*ε + ε^2 ≤ ‖p 4 - p 5‖^2 - 2 := by
  obtain ⟨hr,ht,h₀,h₁,hk,cap⟩ := factor_spec h.le small
  let d := start (radius ε)
  let a := turn (radius ε) (factor ε)
  let b := advance (factor ε) d a
  let c := advance (factor ε) a b
  have da : Arc (radius ε) (twiceDot ε) pole d a := arc (by linarith) h₀ h₁ hk
  have ab : Arc (radius ε) (twiceDot ε) pole a b := da.step hk
  have bc : Arc (radius ε) (twiceDot ε) pole b c := ab.step hk
  let p : Fin 6 → Point :=
    ![0,axis ε,put a (-ε/2),put b (ε/2),put c (-ε/2),put d (ε/2)]
  have hp : Recorded ε p := recorded h.le small da ab bc
  have eq : ‖put c (-ε/2) - put d (ε/2)‖^2 - 2 =
      11*ε + 2*ε^2 - twiceDot ε * (factor ε)^2 := by
    have dd : ⟪c,d⟫_ℝ = _ := da.third hk
    rw [chord bc.right da.left bc.second da.first,dd,radius,twiceDot]
    ring
  have pos : 11*ε + ε^2 ≤ ‖put c (-ε/2) - put d (ε/2)‖^2 - 2 := by
    linarith only [eq,cap]
  refine ⟨p,hp,separated small hp ?_ ?_ ?_,?_,pos⟩
  · exact fun e => ab.skip hr ht h₀ h₁ (add_right_cancel (show put a (-ε/2) = put c (-ε/2) from e))
  · exact fun e => da.skip hr ht h₀ h₁ (add_right_cancel (show put d (ε/2) = put b (ε/2) from e.symm))
  · intro e
    change put c (-ε/2) = put d (ε/2) at e
    rw [e,sub_self,norm_zero] at pos
    linarith only [pos,h,sq_nonneg ε]
  rw [factor_formula] at eq
  exact eq

assert_kernel_only lower

end TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp
