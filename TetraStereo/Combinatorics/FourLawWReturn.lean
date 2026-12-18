import TetraStereo.Combinatorics.FourLawWOrbit

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

theorem contracts (s : Safe x b t) (ht : 0 ≤ t) (f : Scalar n)
    (sf : scoreAt x b f ≤ 0) (sg : scoreAt x b (advance K b t f) ≤ 0) :
    mass x (advance K b t f) ≤ mass x f := by
  have h := second_sq K s f 1
  rw [rate_eq,rate_eq] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos ht sf,mul_nonpos_of_nonneg_of_nonpos ht sg]

theorem bounded (s : Safe x b t) (ht : 0 ≤ t) (f : Scalar n)
    (no : ∀ j, scoreAt x b (walk K b t f j) ≤ 0) (j : ℕ) :
    mass x (walk K b t f j) ≤ mass x f := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (contracts K s ht _ (no j) (no (j+1))).trans ih

def Forced (x b : Word n) := ∃ f, Order raw 2 f ∧ 0 < scoreAt x b f

theorem return_criterion (hb : b ∈ blocks x) (s : Safe x b t) (ht : 0 < t) :
    Forced x b ↔ ∃ j, mass x (K.P b) < mass x (walk K b t (K.P b) j) := by
  constructor
  · rintro ⟨f,o,pos⟩
    exact escape K hb s ht o pos _
  rintro ⟨j,high⟩
  by_contra no
  exact high.not_ge (bounded K s ht.le (K.P b)
    (fun i => le_of_not_gt fun h => no ⟨_,walk_cost K _ _ (K.cost b) i,h⟩) j)

theorem fixed_seed (hb : b ∈ blocks x) (s : Safe x b t) (ht : 0 < t) :
    Forced x b ↔ ∃ j, 0 < scoreAt x b (walk K b t (K.P b) j) := by
  constructor
  · intro win0
    obtain ⟨j,high⟩ := (return_criterion K hb s ht).mp win0
    by_contra! no
    exact high.not_ge (bounded K s ht.le _ no j)
  rintro ⟨j,h⟩
  exact ⟨_,walk_cost K _ _ (K.cost b) j,h⟩

theorem add_time (b : Word n) (t : ℝ) (f : Scalar n) (i j : ℕ) :
    walk K b t f (i+j) = walk K b t (walk K b t f i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (advance K b t) ih

theorem return_mass (hb : b ∈ blocks x) (t : ℝ) (j : ℕ) :
    walk K b t (K.P b) (2*j) b = mass x (walk K b t (K.P b) j) := by
  rw [two_mul,add_time,← K.rep b hb _ (walk_cost K _ _ (walk_cost K _ _ (K.cost b) j) j),
    ← reflect K _ _ (K.cost b) (walk_cost K _ _ (K.cost b) j),dot_self]

/-- A single prescribed scalar sequence for a target is bounded
exactly in the absence of a certificate for that target. -/
theorem unbounded_iff (hb : b ∈ blocks x) (s : Safe x b t) (ht : 0 < t) :
    Forced x b ↔ ∀ R : ℝ, ∃ j, R < walk K b t (K.P b) (2*j) b := by
  simp_rw [return_mass K hb]
  constructor
  · rintro ⟨f,o,pos⟩
    exact escape K hb s ht o pos
  intro h
  exact (return_criterion K hb s ht).mpr (h _)

assert_kernel_only fixed_seed
assert_kernel_only unbounded_iff
#print axioms unbounded_iff

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
