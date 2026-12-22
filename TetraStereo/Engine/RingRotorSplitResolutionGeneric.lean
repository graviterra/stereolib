import TetraStereo.Engine.RingRotorSplitAnalyticCount
import TetraStereo.Engine.RingRotorSplitInverseBinary

/-! # One generic log reading identifies every finite binary clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Inverse

variable {p q : Pair} {x : ℝ}

def energyReading (L c : ℝ) (l : List Pair) : ℝ :=
  log (record l (exp (-(2*L)*c))) / (2*L)

theorem coincidence_finite (I : Channel p q x) {l m : List Pair}
    (hl : ∀ r ∈ l, symbol p q r) (hm : ∀ r ∈ m, symbol p q r)
    (hne : l ≠ m) (hlen : m.length = l.length) (h : l ≠ [])
    {L : ℝ} (hL : 0 < L) :
    {c | energyReading L c l = energyReading L c m}.Finite := by
  classical
  let f : ℝ → ℝ := fun c => exp (-(2*L)*c)
  have hf : Function.Injective f := fun _ _ e =>
    mul_left_cancel₀ (show -(2*L) ≠ 0 from neg_ne_zero.mpr (by positivity)) (Real.exp_injective e)
  by_contra hi
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi (2*l.length-1)
  have he : code l = code m := by
    refine (Count.samples h hlen (s := s.image f) ?_ ?_).mp ?_
    · rintro y hy
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
      exact exp_pos _
    · rwa [Finset.card_image_of_injective _ hf]
    intro y hy
    obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hy
    have eq : log (record l (f c)) / (2*L) = log (record m (f c)) / (2*L) := hs hc'
    have pos (a : List Pair) (ha : a ≠ []) : 0 < record a (f c) := by
      cases a with
      | nil => contradiction
      | cons r a => exact record_pos r a _ (exp_pos _)
    exact Real.log_injOn_pos (pos l h) (pos m (by
      intro em
      rw [em,List.length_nil] at hlen
      exact h (List.length_eq_zero_iff.mp hlen.symm))) (div_left_inj' (by positivity : 2*L ≠ 0) |>.mp eq)
  exact hne (I.single_finite hl hm ((finite_iff l m).mpr he x I.pos))

/-- The same null set works simultaneously for a countable sequence
of known lengths and any countable families of clocks. -/
theorem generic_reading (I : Channel p q x) {ι : ℕ → Type} [∀ n, Countable (ι n)]
    (l : (n : ℕ) → ι n → List Pair) (hl : ∀ n i r, r ∈ l n i → symbol p q r)
    (ht : ∀ n, Function.Injective (l n)) (hne : ∀ n i, l n i ≠ [])
    (hlen : ∀ n i j, (l n j).length = (l n i).length)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ c ∉ S, ∀ n,
      Function.Injective (fun i => energyReading (L n) c (l n i)) := by
  let bad (n : ℕ) (i j : ι n) :=
    {c | i ≠ j ∧ energyReading (L n) c (l n i) = energyReading (L n) c (l n j)}
  refine ⟨⋃ n, ⋃ i, ⋃ j, bad n i j, countable_iUnion (fun n =>
    countable_iUnion (fun i => countable_iUnion (fun j => ?_))), ?_⟩
  · by_cases hij : i = j
    · simp [bad,hij]
    exact (coincidence_finite I (hl n i) (hl n j) ((ht n).ne hij)
      (hlen n i j) (hne n i) (hL n)).countable.mono (fun _ h => h.2)
  · intro c hc n i j heq
    by_contra hn
    exact hc (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hn,heq⟩⟩⟩)

assert_kernel_only coincidence_finite
assert_kernel_only generic_reading
end TetraStereo.Engine.RingSaddle.Inverse
