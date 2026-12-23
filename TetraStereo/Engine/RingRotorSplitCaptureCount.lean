import TetraStereo.Engine.RingRotorSplitCaptureBinomial

/-! # Binomial count law conditional on every tracking sequence of clocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open Launch (Bath)
def countMass (ha : 0 < α) (X : ℕ → ℝ) (M : Option ℕ) (l r : ℝ) (m : ℕ) :=
  (source M).real {ω | Mesh.roots (fun t => trajectory ha X M t ω) l r = m}

theorem count_covered (X : ℕ → ℝ) {M : Option ℕ} (hm : covers 1 M)
    (H : Partition f b d a) {x : ℝ} (hx : 0 < x) {ω : Bath}
    (hg : (actual ha X hm).covered (b*x) (d*x) (leftProbes a x) (rightProbes a x) ω) :
    Mesh.roots (fun t => trajectory ha X M t ω) (b*x) (d*x) =
      ((actual ha X hm).opposite (leftProbes a x) (rightProbes a x) ω).card :=
  le_antisymm ((H.test hx (fun t => trajectory ha X M t ω) ((actual ha X hm).opposite (leftProbes a x) (rightProbes a x) ω)).mp hg).1 ((actual ha X hm).detect (H.probes hx) ω).1

include hn in
theorem Partition.mass (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b < d) (hs : strictOn f b d) (m : ℕ) :
    Tendsto (fun n => countMass ha (S n) (N n) (b*L n) (d*L n) m)
      atTop (𝓝 ((k.choose m:ℝ)*(1/2)^k)) := by
  unfold countMass
  refine same_limit (G := fun n => {ω | (actual ha (S n) (hn n)).covered
      (b*L n) (d*L n) (leftProbes a (L n)) (rightProbes a (L n)) ω})
    ?_ (H.capture ha hn h hf hN hd hs) (H.binomial ha hn h hf hN m)
  intro n w hw
  simp only [mem_setOf_eq,count_covered ha (S n) (hn n) H (h.scale n) hw, Nat.cast_inj]

include hn in
theorem conditional_binomial (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (m : ℕ) :
    Tendsto (fun n => countMass ha (S n) (N n) (b*L n) (d*L n) m)
      atTop (𝓝 (((marks f b d).1.choose m:ℝ)*(1/2)^(marks f b d).1)) :=
  (numbered_partition hd hs).mass ha hn h hf hN hd hs m

assert_kernel_only conditional_binomial
end TetraStereo.Engine.RingSaddle.Vary.Anchor
