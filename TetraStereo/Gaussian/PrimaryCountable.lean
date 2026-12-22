import TetraStereo.Gaussian.PrimaryEvents

/-!
# Graviterra — countable event reconstruction and error transfer

Approximation in measure suffices. In particular no choice of measurable
representatives on the completion of a generating algebra is needed.
For dominated kernel measures, a uniform additive bound on the dense
tests transfers to all events with no increase. At zero error this
recovers the local law almost everywhere.
-/

noncomputable section
namespace Graviterra.Primary.Events
open MeasureTheory Set Filter
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

structure Panel (μ : Measure X) where
  cell : ℕ → Set X
  meas : ∀ n, MeasurableSet (cell n)
  dense : ∀ s, MeasurableSet s → ∀ ε : ℝ, 0 < ε →
    ∃ n, μ.real (s \ cell n) + μ.real (cell n \ s) < ε

theorem back {ν : Measure X} (h : ν ≤ μ) (s t : Set X) :
    ν.real s ≤ ν.real t + μ.real (s \ t) := by
  have fin : ∀ u, ν u ≠ ⊤ := fun u => ne_of_lt ((h u).trans_lt (measure_lt_top μ u))
  have inc : s ⊆ t ∪ (s \ t) := fun x hx => by
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    exact Or.inr ⟨hx,hxt⟩
  exact (measureReal_mono inc (fin _)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (ENNReal.toReal_mono (measure_ne_top μ _) (h _))))

namespace Panel
variable (P : Panel μ)

theorem transfer {ν ξ : Measure X} (hν : ν ≤ μ) (hξ : ξ ≤ μ) {δ : ℝ}
    (tests : ∀ n, ν.real (P.cell n) ≤ ξ.real (P.cell n) + δ)
    (s : Set X) (hs : MeasurableSet s) : ν.real s ≤ ξ.real s + δ := by
  by_contra! h
  obtain ⟨n,hn⟩ := P.dense s hs _ (sub_pos.mpr h)
  linarith only [hn,tests n,back hν s (P.cell n),back hξ (P.cell n) s]

theorem bound (E F : Events μ ι) (i : ι) (k : ℕ) {δ : ℝ}
    (h : ∀ n, |(E.kernel i k).real (P.cell n) - (F.kernel i k).real (P.cell n)| ≤ δ)
    (s : Set X) (hs : MeasurableSet s) :
    |(E.kernel i k).real s - (F.kernel i k).real s| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · have z := P.transfer (E.dominated i k) (F.dominated i k) (δ := δ)
      (fun n => by linarith only [(abs_sub_le_iff.mp (h n)).1]) s hs
    linarith
  have z := P.transfer (F.dominated i k) (E.dominated i k) (δ := δ)
    (fun n => by linarith only [(abs_sub_le_iff.mp (h n)).2]) s hs
  linarith

theorem reconstruct [Countable ι] (E F : Events μ ι)
    (h : ∀ i k n, (E.kernel i (k+1)).real (P.cell n) = (F.kernel i (k+1)).real (P.cell n)) :
    E.family.atPoint =ᵐ[μ] F.family.atPoint := by
  apply F.unique
  intro s hs i k
  rw [E.represents s hs i k,← E.value s hs,← F.value s hs]
  cases k with
  | zero => rw [E.value s hs,F.value s hs,Profile.zero,Profile.zero]
  | succ k =>
    have z := P.bound E F i (k+1) (δ := 0) (fun n => by rw [h,sub_self,abs_zero]) s hs
    exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

end Panel
end Graviterra.Primary.Events

#print axioms Graviterra.Primary.Events.Panel.transfer
#print axioms Graviterra.Primary.Events.Panel.bound
#print axioms Graviterra.Primary.Events.Panel.reconstruct
