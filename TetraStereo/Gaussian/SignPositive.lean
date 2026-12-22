import TetraStereo.Gaussian.SignRows

/-!
# Positivity for zero, one or two misses

The input here is the mixed-orthant representation (3). A modular dimension
function suffices for its pointwise sign. The strict integral inequality
uses a single box in the region of low hit and high miss thresholds.
-/

noncomputable section
open MeasureTheory Real
namespace GaussianNoise.Sign

variable {ι : Type*} [DecidableEq ι] {N : Finset ι} {f : Finset ι → ℝ}
variable {L : Type*} [Lattice L] {ρ : L → ℝ}

/-- Data on just the intersections used in the first two differences. U is
the intersection of the positive cuts. Y i is its meet with the i-th cut. -/
def CutData (ρ : L → ℝ) (N : Finset ι) (f : Finset ι → ℝ) :=
  ∃ (U : L) (Y : ι → L), f ∅ = ρ U ∧
    (∀ i ∈ N, Y i ≤ U ∧ f {i} = ρ (Y i)) ∧
    (∀ i ∈ N, ∀ j ∈ N, i ≠ j → f {i, j} = ρ (Y i ⊓ Y j))

theorem one_miss (i : ι) : hitsMisses {i} f = f ∅ - f {i} := by
  unfold hitsMisses
  rw [show ({i} : Finset ι) = insert i ∅ by rfl, Finset.sum_powerset_insert (Finset.notMem_empty _)]
  simp [sub_eq_add_neg]

#print axioms one_miss

theorem two_misses {i j : ι} (hij : i ≠ j) :
    hitsMisses {i, j} f = f ∅ - f {i} - f {j} + f {i, j} := by
  unfold hitsMisses
  rw [Finset.sum_powerset_insert (show i ∉ ({j} : Finset ι) by simp [hij]),
    show ({j} : Finset ι) = insert j ∅ by rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty _),
    Finset.sum_powerset_insert (Finset.notMem_empty _)]
  simp [hij]
  ring

#print axioms two_misses

theorem modular_nonnegative (hN : N.card ≤ 2)
    (hn : ∀ U, 0 ≤ ρ U) (hm : Monotone ρ)
    (hmod : ∀ A B, ρ (A ⊔ B) + ρ (A ⊓ B) = ρ A + ρ B)
    (hc : CutData ρ N f) : 0 ≤ hitsMisses N f := by
  obtain ⟨U, Y, h0, h1, h2⟩ := hc
  rcases show N.card = 0 ∨ N.card = 1 ∨ N.card = 2 by omega with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    simpa [hitsMisses, h0] using hn U
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨hi, ei⟩ := h1 i (by simp)
    rw [one_miss, h0, ei]
    exact sub_nonneg.mpr (hm hi)
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨hi, ei⟩ := h1 i (by simp)
  obtain ⟨hj, ej⟩ := h1 j (by simp)
  rw [two_misses hij, h0, ei, ej, h2 i (by simp) j (by simp) hij]
  linarith [hmod (Y i) (Y j), hm (sup_le hi hj)]

#print axioms modular_nonnegative

theorem extreme_positive (hN : N.card ≤ 2) (hn : ∀ U, 0 ≤ ρ U)
    (hc : CutData ρ N f) (h0 : 3 / 4 ≤ f ∅) (h1 : ∀ i ∈ N, f {i} ≤ 1 / 8) :
    0 < hitsMisses N f := by
  rcases show N.card = 0 ∨ N.card = 1 ∨ N.card = 2 by omega with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    simpa [hitsMisses] using (by linarith : 0 < f ∅)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    rw [one_miss]; linarith [h1 i (by simp)]
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨_, Y, _, _, h2⟩ := hc
  rw [two_misses hij, h2 i (by simp) j (by simp) hij]
  linarith [h1 i (by simp), h1 j (by simp), hn (Y i ⊓ Y j)]

#print axioms extreme_positive

variable [Fintype ι] {G : (ι → ℝ) → Finset ι → ℝ} {u : ι → ℝ}

/-- Equation (3) using the active coordinates. -/
def mixedTransform (u : ι → ℝ) (N : Finset ι) (G : (ι → ℝ) → Finset ι → ℝ) :=
  (∏ i, |u i|) * ∫ x, exp (load u x) * hitsMisses N (G x)

/-- The first two misses. The one-sided estimates imply convergence.
For strict positivity only the base row and singleton estimates at the
favorable extremes are needed, with no limit-interchange assumption. -/
theorem first_two_positive (hN : N.card ≤ 2) (hu : ∀ i, u i ≠ 0)
    (hs : ∀ i, i ∈ N ↔ u i < 0)
    (hn : ∀ U, 0 ≤ ρ U) (hm : Monotone ρ)
    (hmod : ∀ A B, ρ (A ⊔ B) + ρ (A ⊓ B) = ρ A + ρ B)
    (hc : ∀ x, CutData ρ N (G x))
    (hmeas : ∀ T ⊆ N, Measurable (fun x => G x T))
    (hr : ∀ x T, T ⊆ N → |G x T| ≤ 1)
    {A : ℝ} (hA : 1 ≤ A)
    (hhit : ∀ x i, i ∉ N → ∀ T ⊆ N, |G x T| ≤ A * tail u x i)
    (hloss : ∀ x i, i ∈ N → ∀ T ⊆ N.erase i,
      |G x T - G x (insert i T)| ≤ A * tail u x i)
    {h : ℝ}
    (hfar : ∀ x, (∀ i, 0 < u i → x i ≤ -h) → (∀ i, u i < 0 → h ≤ x i) →
      3 / 4 ≤ G x ∅ ∧ ∀ i ∈ N, G x {i} ≤ 1 / 8) :
    0 < mixedTransform u N G := by
  unfold mixedTransform
  apply mul_pos (Finset.prod_pos fun i _ => abs_pos.mpr (hu i))
  have hnonneg (x : ι → ℝ) : 0 ≤ exp (load u x) * hitsMisses N (G x) :=
    mul_nonneg (exp_pos _).le (modular_nonnegative hN hn hm hmod (hc x))
  apply (integral_pos_iff_support_of_nonneg hnonneg
    (weighted_integrable hA hu hmeas hr hhit hloss)).mpr
  let a := fun i => if i ∈ N then h else -h - 1
  let b := fun i => a i + 1
  have hv : 0 < volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi]
    simp [b]
  apply hv.trans_le
  apply measure_mono
  intro x hx
  have happly : ∀ i, 0 < u i → x i ≤ -h := by
    intro i hi
    have hi' : i ∉ N := mt (hs i).mp (not_lt.mpr hi.le)
    have hb : x i ≤ b i := hx.2 i
    simpa [b, a, hi'] using hb
  have hmiss : ∀ i, u i < 0 → h ≤ x i := by
    intro i hi
    have ha : a i ≤ x i := hx.1 i
    simpa [a, (hs i).mpr hi] using ha
  obtain ⟨h0, h1⟩ := hfar x happly hmiss
  exact (mul_pos (exp_pos _) (extreme_positive hN hn (hc x) h0 h1)).ne'

#print axioms first_two_positive

end GaussianNoise.Sign
