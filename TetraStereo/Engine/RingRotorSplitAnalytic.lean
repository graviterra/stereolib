import TetraStereo.Engine.RingRotorSplitAnalyticNormal

/-!
# Analyticity and identification from an accumulating family of readings

For a finite schedule the complex recursion has nonnegative real part on
the right half-plane. Applying a bounded transform allows compactness
without any size assumptions on the infinite schedule.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Filter Set
open scoped Topology

def half : Set ℂ := {z | 0 < z.re}
theorem half_open : IsOpen half := isOpen_lt continuous_const Complex.continuous_re

def update (p : Pair) (y w : ℂ) :=
  (((p.u:ℂ)+p.v)^2*y + ((p.u:ℂ)^2*y+(p.v:ℂ)^2)*w)/(1+y+w)

theorem update_re (p : Pair) {y w : ℂ} (hy : 0 ≤ y.re) (hw : 0 ≤ w.re) :
    0 ≤ (update p y w).re := by
  unfold update
  rw [Complex.div_re,← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h : 0 ≤ ((p.u+p.v)^2*y.re + p.v^2*w.re + p.u^2*y.re*w.re)*(1+y.re+w.re)
      + ((p.u+p.v)*y.im+p.v*w.im)^2 + p.u^2*(w.re*y.im^2 + y.re*w.im^2) := by positivity
  simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  convert h using 1
  ring

theorem update_real (p : Pair) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    update p (x:ℂ)⁻¹ a = ↑(step p.v x p.u a) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold update step
  push_cast
  rw [show 1+(x:ℂ)⁻¹+a = (1+x+(x:ℂ)*a)/x by field_simp; ring,
    show ((p.u:ℂ)+p.v)^2*(x:ℂ)⁻¹ + ((p.u:ℂ)^2*(x:ℂ)⁻¹+(p.v:ℂ)^2)*a =
      (((p.u:ℂ)+p.v)^2+((p.u:ℂ)^2+x*(p.v:ℂ)^2)*a)/x by field_simp,
    div_div_div_cancel_right₀ hn]

def extension (l : List Pair) : ℂ → ℂ :=
  match l with
  | [] => fun _ => 0
  | p :: t => fun z => update p z⁻¹ (extension t z)

theorem extension_real (l : List Pair) {x : ℝ} (hx : 0 < x) :
    extension l x = ↑(record l x) := by
  induction l with
  | nil => simp [extension,record]
  | cons p l ih => simp only [extension,ih,update_real p hx,record,add]

theorem ext_good (l : List Pair) {z : ℂ} (hz : z ∈ half) :
    0 ≤ (extension l z).re ∧ DifferentiableAt ℂ (extension l) z := by
  have h : 0 < z.re := hz
  have hn : z ≠ 0 := by intro he; simp [he] at h
  have hi : 0 ≤ z⁻¹.re := by rw [Complex.inv_re]; exact div_nonneg h.le (Complex.normSq_nonneg _)
  induction l with
  | nil => simp [extension]
  | cons p l ih =>
    have hd : 1+z⁻¹+extension l z ≠ 0 := by
      have he : 0 < (1+z⁻¹+extension l z).re := by
        simp only [Complex.add_re,Complex.one_re]
        linarith [ih.1]
      intro he'
      simp [he'] at he
    refine ⟨update_re p hi ih.1,?_⟩
    have hw := ih.2
    have hy : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := differentiableAt_id.inv hn
    rw [extension]
    unfold update
    exact ((hy.const_mul _).add (((hy.const_mul _).add_const _).mul hw)).div
      ((hy.const_add _).add hw) hd

def bounded (l : List Pair) (z : ℂ) := (1 + extension l z)⁻¹

theorem bounded_good (l : List Pair) {z : ℂ} (hz : z ∈ half) :
    DifferentiableAt ℂ (bounded l) z ∧ ‖bounded l z‖ ≤ 1 := by
  obtain ⟨hr,hd⟩ := ext_good l hz
  have hn : 1 ≤ ‖1+extension l z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simpa using hr
  have he : 1+extension l z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  unfold bounded
  rw [norm_inv]
  exact ⟨(hd.const_add _).inv he,inv_le_one_of_one_le₀ hn⟩

theorem analytic_limit {K : Curve} (hK : Regular K) (L : ℕ → List Pair)
    (h : ∀ x : ℝ, 0 < x → Tendsto (fun n => record (L n) x) atTop (𝓝 (K x))) :
    AnalyticOnNhd ℝ K (Ioi 0) := by
  obtain ⟨F,hF,hlim⟩ := bounded_limit half_open (fun n => bounded (L n))
    (fun n z hz => (bounded_good _ hz).1.differentiableWithinAt)
    (fun n z hz => (bounded_good _ hz).2)
  have he (x : ℝ) (hx : 0 < x) : (F x).re = (1+K x)⁻¹ := by
    have hk := hK.1 x hx
    have hn : (1:ℂ) + ↑(K x) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+K x ≠ 0)
    have ht : Tendsto (fun n => bounded (L n) (x:ℂ)) atTop (𝓝 ((1:ℂ) + ↑(K x))⁻¹) := by
      simp only [bounded,extension_real _ hx]
      exact (tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp (h x hx))).inv₀ hn
    rw [hlim _ hx _ ht]
    norm_cast
  intro x hx
  have hf : AnalyticAt ℝ (fun t : ℝ => (F t).re) x :=
    (hF (x:ℂ) hx).re_ofReal
  have hn : (F x).re ≠ 0 := by
    rw [he x hx]
    have hh := hK.1 x hx
    positivity
  apply ((hf.inv hn).sub (analyticAt_const (v := (1:ℝ)))).congr
  filter_upwards [Ioi_mem_nhds hx] with t ht
  simp [he t ht]

theorem analytic_record (l : List Pair) : AnalyticOnNhd ℝ (record l) (Ioi 0) :=
  analytic_limit (record_regular l) (fun _ => l) (fun _ _ => tendsto_const_nhds)

def segment (S : ℕ → Pair) : ℕ → ℕ → List Pair
  | _,0 => []
  | i,n+1 => S i :: segment S (i+1) n

theorem segment_record (S : ℕ → Pair) (i n : ℕ) :
    record (segment S i n) = window S i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [segment,record,ih,window]

theorem analytic_info (S : ℕ → Pair) (i : ℕ) :
    AnalyticOnNhd ℝ (infoAt S i) (Ioi 0) := by
  apply analytic_limit (info_regular S i) (segment S i)
  intro x hx
  simp only [segment_record]
  exact converges S i hx

/-- Readings are exact and accumulate at an interior positive variance. -/
def Samples (D : Set ℝ) := D ⊆ Ioi 0 ∧ ∃ a : ℝ, 0 < a ∧ AccPt a (𝓟 D)

theorem agree_samples {D : Set ℝ} {K L : Curve} (hd : Samples D)
    (hK : AnalyticOnNhd ℝ K (Ioi 0)) (hL : AnalyticOnNhd ℝ L (Ioi 0)) (he : EqOn K L D) :
    Agree K L := by
  obtain ⟨_,a,ha,hd'⟩ := hd
  exact fun _ hx => hK.eqOn_of_preconnected_of_frequently_eq hL isPreconnected_Ioi ha
    ((accPt_iff_frequently_nhdsNE.mp hd').mono fun _ h => he h) hx

theorem finite_samples {D : Set ℝ} (hd : Samples D) (l m : List Pair) :
    EqOn (record l) (record m) D ↔ code l = code m :=
  ⟨fun h => (finite_iff l m).mp (agree_samples hd (analytic_record l) (analytic_record m) h),
   fun h _ hx => (finite_iff l m).mpr h _ (hd.1 hx)⟩

theorem infinite_samples {D : Set ℝ} (hd : Samples D) (S T : ℕ → Pair) :
    EqOn (infoAt S 0) (infoAt T 0) D ↔ S = T :=
  ⟨fun h => (infinite_iff S T).mp (agree_samples hd (analytic_info S 0) (analytic_info T 0) h),
   by rintro rfl; exact fun _ _ => rfl⟩

theorem distinct_samples {D : Set ℝ} (hd : Samples D) (l : List Pair) (S : ℕ → Pair) :
    ¬ EqOn (record l) (infoAt S 0) D :=
  fun h => finite_ne_infinite l S 0 (agree_samples hd (analytic_record l) (analytic_info S 0) h)

assert_kernel_only update_re
assert_kernel_only extension_real
assert_kernel_only ext_good
assert_kernel_only bounded_good
assert_kernel_only analytic_limit
assert_kernel_only analytic_record
assert_kernel_only analytic_info
assert_kernel_only agree_samples
assert_kernel_only finite_samples
assert_kernel_only infinite_samples
assert_kernel_only distinct_samples

end TetraStereo.Engine.RingSaddle.Inverse
end
