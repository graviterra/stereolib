import TetraStereo.Combinatorics.UniversalRecoverDefect
import TetraStereo.Combinatorics.UniversalExchangeUnitCriterion

/-! # Regular spatial ring witnesses for all mixed binary words -/
namespace TetraStereo.Combinatorics.Universal.Recover.Defect

open Function Set UniversalStereo HexagonStrip HexagonCage
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

variable {n p k : ℕ} [NeZero n] {w : ZMod n → Bool}

def altitude (w : ZMod n → Bool) (i : Site n) : ℝ :=
  if i.2 then if w i.1 then 1 else -1 else 0

noncomputable def shape (w : ZMod n → Bool) (u : Circle) (v : XYZ (Site n)) : ℝ :=
  let z : ℂ := (u * ZMod.toCircle v.1.1 : Circle)
  ![z.re,z.im,altitude w v.1] v.2

theorem coords (w : ZMod n → Bool) (u : Circle) (i : Site n) (k : Fin 3) :
    decode (shape w u) i k = ![((u * ZMod.toCircle i.1 : Circle) : ℂ).re,
      ((u * ZMod.toCircle i.1 : Circle) : ℂ).im,altitude w i] k := rfl

theorem injective (w : ZMod n → Bool) (u : Circle) :
    Injective (decode (shape w u)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have f : (u * ZMod.toCircle i : Circle) = u * ZMod.toCircle j := by
    apply Subtype.ext
    exact Complex.ext (congrArg (fun v => v.ofLp 0) e) (congrArg (fun v => v.ofLp 1) e)
  have ij := ZMod.injective_toCircle (mul_left_cancel f)
  subst j
  have h : altitude w (i,b) = altitude w (i,c) := congrArg (fun v => v.ofLp 2) e
  cases b <;> cases c <;> cases s : w i <;> simp [altitude,s] at h ⊢

theorem continuous_shape (w : ZMod n → Bool) : Continuous (shape w) := by
  apply continuous_pi
  rintro ⟨i,k⟩
  have c : Continuous (fun u : Circle => ((u * ZMod.toCircle i.1 : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_id.mul continuous_const)
  fin_cases k
  · exact Complex.continuous_re.comp c
  · exact Complex.continuous_im.comp c
  exact continuous_const

theorem geometry (w : ZMod n → Bool) (u : Circle) : metric (shape w u) := by
  have b (i : ZMod n) : decode (shape w u) (i,false) =
      decode (UnitRing.pose 1 u) (i,false) := rfl
  intro i j
  simp only [base,side,eval_pairSquare,b]
  refine ⟨backbone_same 1 1 u u i j 1,?_⟩
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply]
  cases s : w i <;>
    simp [Fin.sum_univ_succ,coords,UnitRing.pos_at,altitude,UnitRing.height,s] <;>
    ring

theorem oriented (hn : 3 ≤ n) (w : ZMod n → Bool) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ u i, (orientation i).eval (shape w u) = if w i then c else -c := by
  obtain ⟨c,hc,f⟩ := vol_pose hn
  refine ⟨c,hc,fun u i => ?_⟩
  have h : c = vol i (UnitRing.pose 1 u) := by
    rw [f]
    simp [UnitRing.height]
  rw [orientation,eval_anchoredVolume,h]
  cases s : w i <;>
    simp [vol,volumeAt,det,coords,UnitRing.pos_at,altitude,UnitRing.height,s]
  ring

theorem valid (hn : 3 ≤ n) (mix : Mixed w) (u : Circle) :
    shape w u ∈ admissible n := by
  obtain ⟨c,hc,f⟩ := oriented hn w
  obtain ⟨i,j,ne⟩ := mix
  have both : ∃ a b, w a = true ∧ w b = false := by
    cases x : w i <;> cases y : w j
    · exact (ne (x.trans y.symm)).elim
    · exact ⟨j,i,y,x⟩
    · exact ⟨i,j,x,y⟩
    exact (ne (x.trans y.symm)).elim
  obtain ⟨a,b,x,y⟩ := both
  refine (admitted _).mpr ⟨injective _ _,geometry _ _,fun i => ?_,?_⟩
  · rw [f]; split <;> simp [hc]
  rcases lt_or_gt_of_ne hc with h|h
  · exact ⟨⟨b,by simp [f,y,h]⟩,a,by simp [f,x,h]⟩
  exact ⟨⟨a,by simp [f,x,h]⟩,b,by simp [f,y,h]⟩

/-- A specific regular placement admits exactly the cyclic shifts of its word. -/
theorem moves_iff (hn : 3 ≤ n) (mix : Mixed w) (k : ℕ) :
    Moves (marking n) (admissible n) (shape w 1) (step n ^ k) ↔ Periodic w (k : ZMod n) := by
  rw [step_pow]
  constructor
  · intro h i
    obtain ⟨c,hc,s⟩ := oriented hn w
    have iff : 0 < (orientation (i+(k : ZMod n))).eval (shape w 1) ↔
        0 < (orientation (i+(k : ZMod n))).eval (act (shift (k : ZMod n)) (shape w 1)) :=
      ⟨positive h.2 _,positive h.2.symm _⟩
    rw [at_shift,add_sub_cancel_right,s,s] at iff
    cases a : w (i+(k : ZMod n)) <;> cases b : w i <;> try rfl
    all_goals rcases lt_or_gt_of_ne hc with l|l <;>
      simp [a,b,l,not_lt_of_ge l.le] at iff
  intro h
  refine ⟨shift_allowed _,?_⟩
  have eq : act (shift (k : ZMod n)) (shape w 1) =
      shape w (ZMod.toCircle (-(k : ZMod n))) := by
    funext v
    change decode (act (shift (k : ZMod n)) (shape w 1)) v.1 v.2 =
      decode (shape w (ZMod.toCircle (-(k : ZMod n)))) v.1 v.2
    rw [decoded,coords,coords]
    simp only [altitude,h.sub_eq,one_mul]
    simp only [sub_eq_add_neg,add_comm v.1.1,AddChar.map_add_eq_mul]
  rw [eq]
  suffices ∀ u : Circle, JoinedIn (admissible n) (shape w 1) (shape w u) from this _
  intro u
  have l : JoinedIn univ (0:ℝ) (Complex.arg u) :=
    joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
  have e := l.map Circle.exp.continuous
  rw [Circle.exp_zero,Circle.exp_arg] at e
  apply (e.map (continuous_shape w)).mono
  rintro _ ⟨z,_,rfl⟩
  exact valid hn mix z

theorem damaged (hn : 3 ≤ n) (hd : p ∣ n) (a : Periodic w (p : ZMod n))
    (rep : 3 ≤ n/p) (b : ZMod n) :
    shape (flip w b) 1 ∈ admissible n ∧
      ∀ k : ℕ, Moves (marking n) (admissible n) (shape (flip w b) 1) (step n ^ k) ↔ n ∣ k := by
  have mix : Mixed (flip w b) := by
    have ne : (1:ZMod n) ≠ 0 := by
      rw [← Nat.cast_one,ne_eq,ZMod.natCast_eq_zero_iff]
      exact fun h => (by omega : ¬ n ≤ 1) (Nat.le_of_dvd (by decide) h)
    have h := (one_flip hd a rep ne b).2.2
    by_contra! c
    exact h (fun i => by by_contra e; exact c ⟨_,_,e⟩)
  refine ⟨valid hn mix _,fun k => ?_⟩
  rw [moves_iff hn mix,← ZMod.natCast_eq_zero_iff]
  exact ⟨fun u => by by_contra ne; exact (one_flip hd a rep ne b).2.2 u,
    fun z => by rw [z]; exact fun i => by simp⟩

/-- Binary path tests on the altered shape lose every nonidentity move.
The mismatch statistic still answers every path test on the original shape. -/
theorem recover_motion (hn : 3 ≤ n) (hd : p ∣ n) (a : Periodic w (p : ZMod n))
    (mix : Mixed w) (rep : 3 ≤ n/p) (b : ZMod n) (k : ℕ) :
    Moves (marking n) (admissible n) (shape w 1) (step n ^ k) ↔
      mismatch (flip w b) (k : ZMod n) ≤ 2 := by
  rw [moves_iff hn mix]
  exact (recover hd a {b} (v := flip w b)
    (fun i u => (if_neg (show i ≠ b from mt Finset.mem_singleton.mpr u)).symm)
    (show ({b} : Finset _).card ≤ 1 by simp) (by omega) (k : ZMod n)).symm

assert_kernel_only moves_iff
assert_kernel_only damaged
assert_kernel_only recover_motion
assert_kernel_only injective
assert_kernel_only continuous_shape
assert_kernel_only geometry
assert_kernel_only oriented
assert_kernel_only valid
end TetraStereo.Combinatorics.Universal.Recover.Defect
