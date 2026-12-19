import TetraStereo.Combinatorics.UniversalRingNetworkEight
import TetraStereo.Combinatorics.UniversalRingNetworkForkLock

/-!
# The two missing frame diagonals in the eight-site network

The four sites r,s,a,c are mutually bonded. After registering them,
the two remaining frame sites b,d are each at the intersection of
three spheres. Of the two possible choices, one repeats an occupied
site. Thus the unbonded pairs a,b and c,d have forced lengths in every
injective realization. Restriction to the original six-site metric
then gives the exact alternative.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Flex UniversalStereo.Path Site

private theorem squared (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

private theorem second_head {x : V} (ne : x ≠ base a)
    (hr : ‖x-base r‖^2 = ‖base b-base r‖^2)
    (hs : ‖x-base s‖^2 = ‖base b-base s‖^2)
    (hc : ‖x-base c‖^2 = ‖base b-base c‖^2) : x = base b := by
  norm_num [squared,base,Matrix.cons_val_two] at hr hs hc
  have hz : x 2 = 0 := by linarith only [hr,hs]
  have hy : x 1 = 0 := by linarith only [hr,hc,hz]
  rw [hz,hy] at hr
  have f : (x 0-1)*(x 0+1) = 0 := by linarith only [hr]
  rcases mul_eq_zero.mp f with pos|neg
  · exfalso
    apply ne
    ext i
    fin_cases i <;> simp [base,sub_eq_zero.mp pos,hy,hz,Matrix.cons_val_two]
  have hx : x 0 = -1 := by linarith only [neg]
  ext i
  fin_cases i <;> simp [base,hx,hy,hz,Matrix.cons_val_two]

private theorem second_tip {x : V} (ne : x ≠ base c)
    (hr : ‖x-base r‖^2 = ‖base d-base r‖^2)
    (hs : ‖x-base s‖^2 = ‖base d-base s‖^2)
    (ha : ‖x-base a‖^2 = ‖base d-base a‖^2) : x = base d := by
  norm_num [squared,base,Matrix.cons_val_two] at hr hs ha
  have hz : x 2 = 3 := by linarith only [hr,hs]
  have hx : x 0 = 0 := by linarith only [hr,ha,hz]
  rw [hz,hx] at hr
  have f : (x 1-2)*(x 1+2) = 0 := by linarith only [hr]
  rcases mul_eq_zero.mp f with pos|neg
  · exfalso
    apply ne
    ext i
    fin_cases i <;> simp [base,hx,sub_eq_zero.mp pos,hz,Matrix.cons_val_two]
  have hy : x 1 = -2 := by linarith only [neg]
  ext i
  fin_cases i <;> simp [base,hx,hy,hz,Matrix.cons_val_two]

/-- All the bonds except the one between u and v. -/
def released (i j : Site) : Prop :=
  Bond i j ∧ ¬ (i = u ∧ j = v) ∧ ¬ (i = v ∧ j = u)

instance : DecidableRel released := fun i j => by unfold released; infer_instance

/-- A single ambient motion registers the entire six-site braced frame.
Only the noncollisions a ≠ b and c ≠ d are used. The bond between u
and v can be released without affecting this conclusion. -/
theorem frame_registration_released {q : Site → V} (h : Locked released base q)
    (ba : q b ≠ q a) (dc : q d ≠ q c) :
    ∃ T : Motion, ∀ i, i ≠ u → i ≠ v → T (q i) = base i := by
  let frame : Fin 4 → Site := ![r,s,a,c]
  have complete : ∀ i j, i ≠ j → released (frame i) (frame j) := by unfold frame; decide
  have same : ∀ i j, ‖q (frame i)-q (frame j)‖^2 =
      ‖base (frame i)-base (frame j)‖^2 := by
    intro i j
    by_cases e : i = j
    · simp [e]
    exact h _ _ (complete i j e)
  obtain ⟨T,fix⟩ := (motion_iff (p := q ∘ frame) (q := base ∘ frame)).mp same
  have tr : T (q r) = base r := fix 0
  have ts : T (q s) = base s := fix 1
  have ta : T (q a) = base a := fix 2
  have tc : T (q c) = base c := fix 3
  have dist (i j : Site) (e : released i j) (fixj : T (q j) = base j) :
      ‖T (q i)-base j‖^2 = ‖base i-base j‖^2 := by
    calc
      _ = ‖T (q i)-T (q j)‖^2 := by rw [fixj]
      _ = ‖q i-q j‖^2 := by rw [← dist_eq_norm,T.dist_eq,dist_eq_norm]
      _ = _ := h i j e
  have tb : T (q b) = base b := second_head
    (fun e => ba (T.injective (e.trans ta.symm)))
    (dist b r (by decide) tr) (dist b s (by decide) ts) (dist b c (by decide) tc)
  have td : T (q d) = base d := second_tip
    (fun e => dc (T.injective (e.trans tc.symm)))
    (dist d r (by decide) tr) (dist d s (by decide) ts) (dist d a (by decide) ta)
  refine ⟨T,?_⟩
  intro i h₁ h₂
  cases i <;> first | assumption | contradiction

theorem frame_registration {q : Site → V} (h : Locked Bond base q)
    (ba : q b ≠ q a) (dc : q d ≠ q c) :
    ∃ T : Motion, ∀ i, i ≠ u → i ≠ v → T (q i) = base i :=
  frame_registration_released (fun i j e => h i j e.1) ba dc

theorem frame_locked {q : Site → V} (h : Locked Bond base q)
    (ba : q b ≠ q a) (dc : q d ≠ q c) :
    ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → table q (i,j) = table base (i,j) := by
  obtain ⟨T,f⟩ := frame_registration h ba dc
  intro i j iu iv ju jv
  simp only [table,← f i iu iv,← f j ju jv,← dist_eq_norm,T.dist_eq]

private def old : Fork.Site → Site
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .u => u
  | .v => v

private theorem old_locked {q : Site → V} (h : Locked Bond base q) (inj : Function.Injective q) :
    Locked Fork.Bond Fork.base (q ∘ old) := by
  have fixed := frame_locked h (inj.ne (by decide)) (inj.ne (by decide))
  have cases' : ∀ i j, Fork.Bond i j → Bond (old i) (old j) ∨
      (old i ≠ u ∧ old i ≠ v ∧ old j ≠ u ∧ old j ≠ v) := by decide
  have ref : Fork.base = base ∘ old := by funext i; cases i <;> rfl
  rw [ref]
  intro i j e
  change table q (old i,old j) = table base (old i,old j)
  rcases cases' i j e with e'|⟨iu,iv,ju,jv⟩
  · exact h _ _ e'
  exact fixed _ _ iu iv ju jv

theorem fork_lock {q : Site → V} (h : Locked Bond base q) (inj : Function.Injective q) :
    table q (u,a) = table q (u,b) ∨ table q (v,c) = table q (v,d) := by
  simpa only [table,Function.comp_apply,old] using Fork.fork_lock (old_locked h inj)

assert_kernel_only frame_registration_released
assert_kernel_only frame_registration
assert_kernel_only frame_locked
assert_kernel_only fork_lock

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
