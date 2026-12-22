import TetraStereo.Engine.RingRotorSplitArcBlocks

/-! # Two independent half-intensity counts on every finite range partition -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Wiener
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {B : ℝ → Ω → ℝ} {c : ℕ → ℝ} {E : Set Ω}

def cells (B : ℝ → Ω → ℝ) (c : ℕ → ℝ) (E : Set Ω) (n : ℕ → ℕ) (l : ℕ) :=
  {w | w ∈ E ∧ ∀ i < l, turnsSeen B (c i) (c (i+1)) w = n i}

omit mΩ in
lemma cells_succ (B : ℝ → Ω → ℝ) (c : ℕ → ℝ) (E : Set Ω) (n : ℕ → ℕ) (l : ℕ) :
    cells B c E n (l+1) = cells B c E n l ∩
      {w | turnsSeen B (c l) (c (l+1)) w = n l} := by
  ext
  simp only [cells,mem_setOf_eq,mem_inter_iff,Nat.forall_lt_succ_right,and_assoc]

lemma cell_mass (P : Process μ ℱ B) (hp : 0 < c 0) (hc : StrictMono c)
    (he : MeasurableSet[P.history (c 0)] E) (n : ℕ → ℕ) (l : ℕ) :
    MeasurableSet[P.history (c l)] (cells B c E n l) ∧
    μ.real (cells B c E n l) = μ.real E *
      ∏ i ∈ Finset.range l, Switch.mass (log (c (i+1)/c i)) (n i) := by
  induction l with
  | zero => simpa [cells] using he
  | succ l ih =>
    have hl := hc (Nat.lt_succ_self l)
    have ht := hp.trans_le (hc.monotone (Nat.zero_le l))
    rw [cells_succ]
    refine ⟨(P.history_mono hl.le _ ih.1).inter (measurableSet_eq_fun
      (P.sign_chain.count_meas ht hl) measurable_const),?_⟩
    rw [P.poisson ht hl _ ih.1,ih.2, Finset.prod_range_succ,mul_assoc]
    rfl

def selected (c : ℕ → ℝ) (B : ℝ → Ω → ℝ) (w : Ω) (z : ℕ → ℝ) (i : ℕ) :=
  let n := fun j => turnsSeen B (c j) (c (j+1)) w
  (ones (label (lengthBefore n i) (n i) z)).card

def colours (c : ℕ → ℝ) (B : ℝ → Ω → ℝ) (E : Set Ω) (k m : ℕ → ℕ) (l : ℕ) :=
  {q : Ω × (ℕ → ℝ) | q.1 ∈ E ∧ ∀ i < l, turnsSeen B (c i) (c (i+1)) q.1 = m i+k i ∧
    selected c B q.1 q.2 i = k i}

omit mΩ in
theorem colours_eq (k m : ℕ → ℕ) (l : ℕ) :
    colours c B E k m l = cells B c E (m+k) l ×ˢ outcome (m+k) k l := by
  ext q
  let n := fun j => turnsSeen B (c j) (c (j+1)) q.1
  have hi (h : ∀ j < l, n j = (m+k) j) (i : ℕ) (h' : i < l) :
      selected c B q.1 q.2 i = (ones (label (lengthBefore (m+k) i) ((m+k) i) q.2)).card := by
    have hf : lengthBefore n i = lengthBefore (m+k) i :=
      Finset.sum_congr rfl fun j hj => h j ((Finset.mem_range.mp hj).trans h')
    change (ones (label (lengthBefore n i) (n i) q.2)).card = _
    rw [hf,h i h']
  constructor
  · rintro ⟨he,ha⟩
    have h : ∀ j < l, n j = (m+k) j := fun j hj => (ha j hj).1
    exact ⟨⟨he,h⟩,fun j hj => (hi h j hj).symm.trans (ha j hj).2⟩
  · rintro ⟨⟨he,h⟩,ha⟩
    exact ⟨he,fun j hj => ⟨h j hj,(hi h j hj).trans (ha j hj)⟩⟩

theorem partition_law (P : Process μ ℱ B) (hp : 0 < c 0) (hc : StrictMono c)
    (he : MeasurableSet[P.history (c 0)] E) (k m : ℕ → ℕ) (l : ℕ) :
    (μ.prod noiseLaw).real (colours c B E k m l) = μ.real E *
      ∏ i ∈ Finset.range l, (Switch.mass (log (c (i+1)/c i)/2) (k i) *
        Switch.mass (log (c (i+1)/c i)/2) (m i)) := by
  rw [colours_eq,measureReal_prod_prod,(cell_mass P hp hc he _ _).2,blocks,mul_assoc,
    ← Finset.prod_mul_distrib]
  exact congrArg (μ.real E * ·) (Finset.prod_congr rfl fun i _ => split_mass _ _ _)

assert_kernel_only partition_law
end TetraStereo.Engine.RingSaddle.Spectral.Arc
