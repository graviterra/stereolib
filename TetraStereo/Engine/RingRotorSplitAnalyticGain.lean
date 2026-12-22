import TetraStereo.Engine.RingRotorSplitAnalytic

/-!
# A single fixed amplitude reduction determines the information curve

The squared reduction factor d can be any number greater than one.
Halving the noise amplitude is d = 4. Only the first damping coefficient
is needed to remove the arbitrary scale of the curve.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Filter Set
open scoped Topology

def gain (d : ℝ) (K : Curve) : Curve := fun x => K (x/d) / K x

def finiteMass (K : Curve) := ∃ M : ℝ, ∀ x : ℝ, 0 < x → x*K x ≤ M

theorem trial_bound (p : Pair) {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    x*step p.v x p.u a ≤ total p ^ 2 + p.v^2*(x*a) := by
  have h := (step_minimum p.v p.u 1 hx ha).2 (Set.mem_range_self p.v)
  simp only [cost,one_pow,mul_one,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  apply (mul_le_mul_of_nonneg_left h hx.le).trans
  rw [mul_add,mul_div_cancel₀ _ hx.ne']
  unfold total
  exact le_of_eq (by ring)

theorem record_mass (l : List Pair) : finiteMass (record l) := by
  induction l with
  | nil => exact ⟨0,fun x _ => by simp [record]⟩
  | cons p l ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨total p ^ 2 + p.v^2*M,fun x hx => ?_⟩
    exact (trial_bound p hx ((record_regular l).1 x hx)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM _ hx) (sq_nonneg _)))

theorem info_mass {S : ℕ → Pair} {α B : ℝ} (hα : α < 1) (hv : ∀ i, (S i).v ≤ α)
    (hu : ∀ i, (S i).u ≤ B) (i : ℕ) : finiteMass (infoAt S i) := by
  have hv' := (S 0).hv.trans_le (hv 0)
  have hd : 0 < 1-α^2 := by nlinarith
  let M := (B+α)^2/(1-α^2)
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M,fun x hx => ?_⟩
  have he (n : ℕ) : x*window S i n x ≤ M := by
    induction n generalizing i with
    | zero => simpa [window] using hm
    | succ n ih =>
      have h := trial_bound (S i) hx ((window_regular S (i+1) n).1 x hx)
      have hs : total (S i)^2 ≤ (B+α)^2 :=
        pow_le_pow_left₀ (add_nonneg (S i).hu.le (S i).hv.le) (add_le_add (hu i) (hv i)) _
      have ht := pow_le_pow_left₀ (S i).hv.le (hv i) 2
      have hw : M*(1-α^2) = (B+α)^2 := div_mul_cancel₀ _ hd.ne'
      apply h.trans
      linarith only [hs,hw,mul_le_mul_of_nonneg_left (ih (i+1)) (sq_nonneg (S i).v),
        mul_le_mul_of_nonneg_right ht hm]
  exact le_of_tendsto ((converges S i hx).const_mul x) (Eventually.of_forall he)

theorem mass_limit {K : Curve} (hk : Regular K) (hp : Pos K) (hm : finiteMass K) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun x => x*K x) atTop (𝓝 a) := by
  let g : Curve := fun x => max 1 x * K (max 1 x)
  have hpos (x : ℝ) : 0 < max 1 x := zero_lt_one.trans_le (le_max_left _ _)
  have hmono : Monotone g := fun x y h =>
    (hk.2 _ _ (hpos x) (max_le_max le_rfl h)).2
  obtain ⟨M,hM⟩ := hm
  have hbd : BddAbove (range g) := ⟨M,by rintro _ ⟨x,rfl⟩; exact hM _ (hpos x)⟩
  refine ⟨⨆ x, g x,lt_of_lt_of_le (mul_pos (hpos 1) (hp _ (hpos 1))) (le_ciSup hbd 1),?_⟩
  apply (tendsto_atTop_ciSup hmono hbd).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp [g,max_eq_right hx]

structure Calibrated (α : ℝ) (K : Curve) : Prop where
  reg : Regular K
  pos : Pos K
  hol : AnalyticOnNhd ℝ K (Ioi 0)
  mass : finiteMass K
  first : ∃ (p : Pair) (W : Curve), p.v = α ∧ Pos W ∧ Agree K (add p W)

variable {α d : ℝ} {K L : Curve} {D : Set ℝ}

theorem Calibrated.analytic_gain (h : Calibrated α K) (hd : 1 < d) :
    AnalyticOnNhd ℝ (gain d K) (Ioi 0) := by
  intro x hx
  have he : 0 < x/d := div_pos hx (zero_lt_one.trans hd)
  have hf : AnalyticAt ℝ (fun y => y/d) x :=
    analyticAt_id.div analyticAt_const (zero_lt_one.trans hd).ne'
  exact ((h.hol (x/d) he).comp' (f := fun y => y/d) hf).div (h.hol x hx) (h.pos x hx).ne'

theorem proportional (hk : Calibrated α K) (hl : Calibrated α L)
    (hd : 1 < d) (hs : Samples D) (h : EqOn (gain d K) (gain d L) D) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, 0 < x → K x = R*L x := by
  have he := agree_samples hs (hk.analytic_gain hd) (hl.analytic_gain hd) h
  have hd' := zero_lt_one.trans hd
  obtain ⟨a,ha,h₁⟩ := mass_limit hk.reg hk.pos hk.mass
  obtain ⟨b,hb,h₂⟩ := mass_limit hl.reg hl.pos hl.mass
  have ht : Tendsto (fun x => K x / L x) atTop (𝓝 (a/b)) := by
    apply (h₁.div h₂ hb.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_div_mul_left _ _ hx.ne'
  refine ⟨a/b,div_pos ha hb,fun x hx => ?_⟩
  have hstep (t : ℝ) (ht : 0 < t) : K (d*t) / L (d*t) = K t / L t := by
    have ht' := mul_pos hd' ht
    have hu := he (d*t) ht'
    unfold gain at hu
    rw [mul_div_cancel_left₀ _ hd'.ne',
      div_eq_div_iff (hk.pos _ ht').ne' (hl.pos _ ht').ne'] at hu
    rw [div_eq_div_iff (hl.pos _ ht').ne' (hl.pos _ ht).ne']
    linarith only [hu]
  have hit (n : ℕ) : K (d^n*x) / L (d^n*x) = K x / L x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,hstep _ (by positivity),ih]
  have ht' : Tendsto (fun n : ℕ => K (d^n*x) / L (d^n*x)) atTop (𝓝 (a/b)) :=
    ht.comp ((tendsto_pow_atTop_atTop_of_one_lt hd).atTop_mul_const hx)
  simp only [hit] at ht'
  exact (div_eq_iff (hl.pos _ hx).ne').mp (tendsto_nhds_unique tendsto_const_nhds ht')

theorem Calibrated.rigidity (hk : Calibrated α K) (hl : Calibrated α L)
    (hd : 1 < d) (hs : Samples D) (h : EqOn (gain d K) (gain d L) D) : Agree K L := by
  obtain ⟨R,hr,he⟩ := proportional hk hl hd hs h
  obtain ⟨p,A,hp,ha,ha'⟩ := hk.first
  obtain ⟨q,B,hq,hb,hb'⟩ := hl.first
  have he' (x : ℝ) (hx : 0 < x) :
      (1+x)*step p.v x p.u (A x) = R*((1+x)*step q.v x q.u (B x)) := by
    change (1+x)*add p A x = R*((1+x)*add q B x)
    rw [← ha' x hx,← hb' x hx,he x hx]
    ring
  have cp := critical_pos p
  have cq := critical_pos q
  have h₁ := he' _ cp
  have h₂ := he' _ cq
  rw [loss p (ha _ cp).le] at h₁
  rw [loss q (hb _ cq).le] at h₂
  have hu := (unique_min p cq (ha _ cq)).1
  have hv := unique_min q cp (hb _ cp)
  have ht : critical p = critical q := by
    apply hv.2.mp
    exact le_antisymm (le_of_mul_le_mul_left (by linarith only [h₁,h₂,hu]) hr) hv.1
  have heq : p = q := by
    have hv' := hp.trans hq.symm
    unfold critical at ht
    rw [hv'] at ht
    exact Pair.ext (div_left_inj' q.hv.ne' |>.mp ht) hv'
  subst q
  rw [loss p (hb _ cp).le] at h₁
  have hpos : 0 < total p ^ 2 := pow_pos (_root_.add_pos p.hu p.hv) _
  have hr' : R = 1 := mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact h₁.symm)
  exact fun x hx => by rw [he x hx,hr',one_mul]


theorem calibrated_record (l : List Pair) (hl : 2 ≤ l.length)
    (hv : ∀ p ∈ l, p.v = α) : Calibrated α (record l) := by
  match l with
  | [] => simp at hl
  | [p] => simp at hl
  | p :: q :: t =>
    exact ⟨record_regular _,record_pos _ _,analytic_record _,record_mass _,
      p,record (q::t),hv _ (by simp),record_pos _ _,fun _ _ => rfl⟩

theorem calibrated_info {S : ℕ → Pair} {B : ℝ} (hα : α < 1)
    (hv : ∀ i, (S i).v = α) (hu : ∀ i, (S i).u ≤ B) :
    Calibrated α (infoAt S 0) :=
  ⟨info_regular _ _,info_pos _ _,analytic_info _ _,info_mass hα (fun i => (hv i).le) hu 0,
    S 0,infoAt S 1,hv 0,info_pos S 1,unfold_infoAt S 0⟩

theorem known_code {l m : List Pair} (hl : ∀ p ∈ l, p.v = α)
    (hm : ∀ p ∈ m, p.v = α) (h : code l = code m) : l = m := by
  have hlen : l.length = m.length := by simpa only [code_length] using congrArg List.length h
  induction l generalizing m with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons p l ih =>
    cases m with
    | nil => simp at hlen
    | cons q m =>
      have hv := (hl p (by simp)).trans (hm q (by simp)).symm
      have hl' : ∀ p ∈ l, p.v = α := fun _ ht => hl _ (List.mem_cons_of_mem _ ht)
      have hm' : ∀ p ∈ m, p.v = α := fun _ ht => hm _ (List.mem_cons_of_mem _ ht)
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      cases l with
      | nil =>
        cases m with
        | nil =>
          simp only [code,List.cons.injEq,Prod.mk.injEq,total,hv,add_left_inj,and_true] at h
          rw [Pair.ext h hv]
        | cons s m => simp at hlen
      | cons r l =>
        cases m with
        | nil => simp at hlen
        | cons s m =>
          rw [code,code,List.cons.injEq] at h
          rw [Pair.ext (Prod.mk.inj h.1).1 hv,ih hl' hm' h.2 hlen]

theorem finite_gain {l m : List Pair} (hl : 2 ≤ l.length) (hm : 2 ≤ m.length)
    (hv : ∀ p ∈ l, p.v = α) (hw : ∀ p ∈ m, p.v = α)
    (hd : 1 < d) (hs : Samples D) :
    EqOn (gain d (record l)) (gain d (record m)) D ↔ l = m :=
  ⟨fun h => known_code hv hw ((finite_iff l m).mp
    ((calibrated_record l hl hv).rigidity (calibrated_record m hm hw) hd hs h)),
   by rintro rfl; exact fun _ _ => rfl⟩

theorem infinite_gain {S T : ℕ → Pair} {B B' : ℝ} (hα : α < 1)
    (hv : ∀ i, (S i).v = α) (hu : ∀ i, (S i).u ≤ B)
    (hw : ∀ i, (T i).v = α) (hr : ∀ i, (T i).u ≤ B')
    (hd : 1 < d) (hs : Samples D) :
    EqOn (gain d (infoAt S 0)) (gain d (infoAt T 0)) D ↔ S = T :=
  ⟨fun h => (infinite_iff S T).mp
    ((calibrated_info hα hv hu).rigidity (calibrated_info hα hw hr) hd hs h),
   by rintro rfl; exact fun _ _ => rfl⟩

theorem distinct_gain {l : List Pair} {S : ℕ → Pair} {B : ℝ} (hα : α < 1)
    (hl : 2 ≤ l.length) (hw : ∀ p ∈ l, p.v = α)
    (hv : ∀ i, (S i).v = α) (hu : ∀ i, (S i).u ≤ B)
    (hd : 1 < d) (hs : Samples D) :
    ¬ EqOn (gain d (record l)) (gain d (infoAt S 0)) D :=
  fun h => finite_ne_infinite l S 0
    ((calibrated_record l hl hw).rigidity (calibrated_info hα hv hu) hd hs h)

theorem singleton_gain (p : Pair) (d x : ℝ) :
    gain d (record [p]) x = (1+x)/(1+x/d) := by
  have ht : (p.u+p.v)^2 ≠ 0 := (pow_pos (_root_.add_pos p.hu p.hv) _).ne'
  simp only [gain,record,add,step,mul_zero,add_zero]
  rw [div_div_div_cancel_left' _ _ ht]

assert_kernel_only calibrated_record
assert_kernel_only calibrated_info
assert_kernel_only known_code
assert_kernel_only finite_gain
assert_kernel_only infinite_gain
assert_kernel_only distinct_gain
assert_kernel_only singleton_gain

assert_kernel_only trial_bound
assert_kernel_only record_mass
assert_kernel_only info_mass
assert_kernel_only mass_limit
assert_kernel_only Calibrated.analytic_gain
assert_kernel_only proportional
assert_kernel_only Calibrated.rigidity

end TetraStereo.Engine.RingSaddle.Inverse
end
