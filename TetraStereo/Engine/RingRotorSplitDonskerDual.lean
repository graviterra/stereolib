import TetraStereo.Engine.RingRotorSplitDonskerPhysical
import TetraStereo.Engine.RingRotorSplitDonskerSpin

/-! # Reciprocal clock ratios identify the storage exponent pathwise -/
set_option autoImplicit false
noncomputable section
open Real Set Filter
open scoped NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {ι : Type*} [Fintype ι] [Unique ι]
  {α K s c C v : ℝ} {L : ℝ≥0} {x : ℕ → ℝ}

/-- No random-clock hypothesis is needed. Replacing x by -x interchanges
the two drift lengths if their sum is fixed. -/
theorem reverse_storage (D : Device ι) (ha : 0 ≤ α)
    (hc : 0 < c) (hL : 0 < (L:ℝ)) (hs : 0 ≤ s)
    (hδ : Power.Size (fun n => D.mesh (n-1)) s) :
    ∃ M : ℕ, ∃ A : ℝ, ∀ (S : Schedule ι) (H : CompactSteps S),
      c ≤ H.lo → H.hi ≤ C → (∀ j, AntilipschitzWith L (frame S j)) →
    ∀ x : ℕ → ℝ, (∀ j, S.a j / S.b j = exp (x j)) → (∀ j, |x j| ≤ K) →
    ∀ n : ℕ, M ≤ n+1 →
      |log (∑ i, storage D H n i) - log (∑ i, information α n (-x) i)/2| ≤
        budget A (s+3/2) n := by
  obtain ⟨M,A,_,hp⟩ := physical (K := K) (C := C) D ha one_pos hc hL hs hδ
  refine ⟨M,A+allowance K α/2,?_⟩
  intro S H hlo hhi hi y hy hk n hn
  have hf := polygon_nodes y n 1
  have hr := (hp S H hlo hhi hi y hy hk n hn _ hf).2
  have hk' (j : ℕ) : |(-y) j| ≤ K := by simpa using hk j
  have hi' := information_panel hf.neg one_pos hk' ha le_rfl
  have hu : 0 < level 1 n := by unfold level; positivity
  have ha' := hr.finite_bound hu
  have hb' := hi'.finite_bound (mul_pos two_pos hu)
  rw [scaled,div_sub' hu.ne',abs_div,abs_of_pos hu,div_le_div_iff_of_pos_right hu,abs_le] at ha'
  have hw := mul_pos two_pos hu
  rw [scaled,div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_div_iff_of_pos_right hw,abs_le] at hb'
  unfold budget at *
  rw [abs_le]
  constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]

theorem opposite_surface (D : Device ι) (ha : 0 ≤ α) (hv : 0 < v)
    (hs : 0 ≤ s) (hδ : Power.Size (fun n => D.mesh (n-1)) s)
    {S : Schedule ι} (H : CompactSteps S)
    (hL : 0 < (L:ℝ)) (hi : ∀ j, AntilipschitzWith L (frame S j))
    (hx : ∀ j, S.a j / S.b j = exp (x j)) (hk : ∀ j, |x j| ≤ K) :
    Tendsto (fun n => log ((∑ i, storage D H n i) * surface α n (-x)) / level v n)
      atTop (𝓝 0) := by
  obtain ⟨M,A,h⟩ := reverse_storage (K := K) (C := H.hi) D ha H.hlo hL hs hδ
  let B := log (exp ((-x) 0)+α)
  have hbound := h S H le_rfl le_rfl hi _ hx hk
  obtain ⟨N,_,_,hp⟩ := physical (K := K) (C := H.hi) D ha hv H.hlo hL hs hδ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (error_limit (a := A+|B|) (b := s+3/2) (v := v))
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N] with n hm hn
  have hr := (hp S H le_rfl le_rfl hi x hx hk n (Nat.le_succ_of_le hn) _
    (polygon_nodes x n v)).2
  obtain ⟨i,hi'⟩ := hr.one
  have hw : 0 < ∑ j, storage D H n j := (exp_pos _).trans_le (hi'.trans
    (Finset.single_le_sum (f := storage D H n) (fun j _ => (hr.all j).1) (Finset.mem_univ i)))
  have hj : 0 < ∑ j, information α n (-x) j :=
    Finset.sum_pos (fun j _ => by unfold information; positivity) Finset.univ_nonempty
  rw [Function.comp_apply,surface_identity _ ha,log_mul hw.ne' (by positivity),log_div (by positivity)
    (by positivity),log_sqrt hj.le,abs_div,abs_of_pos (show 0 < level v n by unfold level; positivity)]
  refine div_le_div_of_nonneg_right ?_ (by unfold level; positivity)
  have hz := hbound n (Nat.le_succ_of_le hm)
  change |log _ + (B - _)| ≤ _
  rw [show ∀ r t : ℝ, r+(B-t) = r-t+B by intros; ring]
  exact (abs_add_le _ _).trans (by unfold budget at hz; linarith)

assert_kernel_only reverse_storage
assert_kernel_only opposite_surface
end TetraStereo.Engine.RingSaddle.Width
