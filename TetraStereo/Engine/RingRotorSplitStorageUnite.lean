import TetraStereo.Engine.RingRotorSplitStorageContinuation

/-! # Two finite changes of position and reporting randomness give one common trace -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)

theorem matching_errors {p q : Record ι} (m : ℕ)
    (h : ∀ n < m, p n = q n ∨ ∃ r, p n ∈ D.cell n r ∧ q n ∈ D.cell n r)
    (he : ∀ n ≥ m, p n = q n) :
    Match (draws ι) (fun x y => D.sensor.report (p,x) = D.sensor.report (q,y)) := by
  let E := Finset.univ (α := ι) ×ˢ Finset.range m
  let R := fun j : ι × ℕ => fun x y : ℝ =>
    D.reading j.2 j.1 (p j.2 j.1) x = D.reading j.2 j.1 (q j.2 j.1) y
  have hr : ∀ j ∈ E, Match unitLaw (R j) := by
    intro j hj
    rcases h j.2 (Finset.mem_range.mp (Finset.mem_product.mp hj).2) with ht|⟨r,hu,hv⟩
    · exact diagonal _ (fun _ => by simp only [R,ht])
    · exact D.noise_pair hu hv j.1
  intro P Q hP hQ
  obtain ⟨x,y,hx,hy,hu,hv⟩ := match_errors E R hr P Q hP hQ
  refine ⟨x,y,hx,hy,?_⟩
  funext n i
  by_cases hn : n < m
  · exact hu (i,n) (by simp [hn,E])
  · have hy' := hv (i,n) (by simp [hn,E])
    simp only [sensor,hy',he n (le_of_not_gt hn)]

def reportPrefix (S : Schedule ι) (u : Phase ι) (m : ℕ) (x : Kicks ι × Kicks ι) :=
  D.sensor.report (trace S u (m+1) x.1,x.2)

theorem matching_reports (H : CompactSteps S) (hi : Invertible S) (u v : Phase ι)
    (hd : mid S 0 v - mid S 0 u ∈ (D.cells H.opened).differences) :
    ∃ m, Match (Sensor.bath (draws ι) ι) (fun x y =>
      D.reportPrefix S u m x = D.reportPrefix S v m y) := by
  obtain ⟨m,d,hm,he⟩ := hd
  refine ⟨m,?_⟩
  intro P Q hP hQ
  have hr (j) (hj : j ∈ Finset.range m) := D.frame_match H hi (hm j (Finset.mem_range.mp hj))
  obtain ⟨w,z,hw,hz,ht,hc⟩ := match_rows (Finset.range m) (fun j => D.related S j (d j))
    hr _ _ (Measure.ae_ae_of_ae_prod hP) (Measure.ae_ae_of_ae_prod hQ)
  have h₁ : mid S 0 v - mid S 0 u =
      ∑ j ∈ Finset.range m, (term S j (unpack w j) - term S j (unpack z j)) :=
    he.trans (Finset.sum_congr rfl (fun j hj => (ht j hj).1.symm))
  have h₂ := level_match (S := S) (fun n => (H.step n).ne') u v m w z h₁
    (fun n hn => hc n (by simpa using hn))
  have hm' := D.matching_errors m (he := h₂) (fun n hn => by
    have hn' := Nat.lt_succ_of_lt hn
    rw [trace_head S u _ _ hn',trace_head S v _ _ hn']
    exact (ht n (Finset.mem_range.mpr hn)).2)
  obtain ⟨x,y,hx,hy,hxy⟩ := hm' _ _ hw hz
  exact ⟨(w,x),(z,y),hx,hy,hxy⟩

assert_kernel_only matching_errors
assert_kernel_only matching_reports
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
