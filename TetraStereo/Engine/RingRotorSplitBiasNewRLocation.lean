import TetraStereo.Engine.RingRotorSplitBiasNewRUnified

/-! # Joint law of the rescaled reported zero positions and marks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width
open Vary.Anchor
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r : ℕ → ℝ} {q C : ℝ}

local instance velocityFamilyRLocationMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance velocityFamilyRLocationBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {k : ℕ}

def position (r : ℝ) (p : Packet) (Y : Display k) (i : Fin k) :=
  (Y i).2.1 * ((p.2.1 i.val).1 + r * (Y i).2.2)

abbrev Located (k : ℕ) := Packet × Display k × (Fin k → ℝ)
abbrev LocatedTest (k : ℕ) := BoundedContinuousFunction (Located k) ℝ

def attachPositions (k : ℕ) : C(ℝ × Packet × Display k,Located k) :=
  ⟨fun z => (z.2.1,z.2.2,position z.1 z.2.1 z.2.2),by
    refine continuous_snd.fst.prodMk (continuous_snd.snd.prodMk (continuous_pi fun i => ?_))
    unfold position
    fun_prop⟩

def positionTest (r : ℝ) (φ : LocatedTest k) :=
  sliceTest (φ.compContinuous (attachPositions k)) r

theorem positionTest_apply (r : ℝ) (φ : LocatedTest k) (p : Packet) (Y : Display k) :
    positionTest r φ (p,Y) = φ (p,Y,position r p Y) := rfl

theorem limit_position (p : Packet) (z : Fin (k+1) → ℝ) (i : Fin k) :
    position 0 p (Vary.Anchor.limiting z) i =
      if z i.castSucc * z i.succ < 0 then (p.2.1 i.val).1 else 0 := by
  simp only [position,Vary.Anchor.limiting]
  split <;> simp

theorem displayed_position (p : Packet) (A : Fin (k+1) → ℝ) {x : ℝ} (hx : 0 < x)
    (g : C(ℝ,ℝ)) (i : Fin k) :
    position x⁻¹ p (displayed A x (atScale k x p) g) i =
      if g (leftProbes A x i) * g (rightProbes A x i) < 0 then
        firstZero (leftProbes A x i) (rightProbes A x i) g / x else 0 := by
  simp only [position,displayed,atScale]
  split
  · simp only [one_mul]
    field_simp
    ring
  simp

theorem Process.iid_marked_locations
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ)
    (φ : ∀ k, LocatedTest k) (hφ : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, fitFamily ha (hp n) b d (L n) (u n)
      (fun k => positionTest (L n)⁻¹ (φ k))
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, familyLimit (fun k => positionTest 0 (φ k)) (marks (track B ω) b d) ∂ν)) :=
  H.iid_marked_tagged ha A hl hs hn hp hb hd u hl.inv_tendsto_atTop
    (fun k => (φ k).compContinuous (attachPositions k))
    (fun k => ((φ k).norm_compContinuous_le _).trans (hφ k))

assert_kernel_only limit_position
assert_kernel_only displayed_position
assert_kernel_only Process.iid_marked_locations
end TetraStereo.Engine.RingSaddle.Wiener
