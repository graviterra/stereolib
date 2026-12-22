import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TetraStereo.Gaussian.Witness

/-! A tensor obstruction valid over every field.  The local hypotheses are
asymmetric and allow arbitrary ranks.  No inner product is needed. -/
open TensorProduct Submodule Module MeasureTheory
noncomputable section
namespace GaussianNoise.TensorWindow

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def rectangle (A : Submodule K V) (B : Submodule K W) : Submodule K (V ⊗[K] W) :=
  span K {t | ∃ x ∈ A, ∃ y ∈ B, x ⊗ₜ[K] y = t}

/-- First cut is bounded on the left, second on the right. The third cut
has only to contain a single escaping tensor. -/
theorem escape (A : Submodule K V) (B : Submodule K W)
    {x : V} {y : W} (hx : x ∉ A) (hy : y ∉ B) :
    x ⊗ₜ[K] y ∉ rectangle A ⊤ ⊔ rectangle ⊤ B := by
  obtain ⟨f,hf,hA⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨g,hg,hB⟩ := Submodule.exists_le_ker_of_notMem hy
  let L : (V ⊗[K] W) →ₗ[K] K := TensorProduct.lift (f.smulRight g)
  have eval (v : V) (w : W) : L (v ⊗ₜ[K] w) = f v * g w := by
    simp [L]
  have h : rectangle A ⊤ ⊔ rectangle ⊤ B ≤ LinearMap.ker L := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨v,hv,w,_,rfl⟩
      change L (v ⊗ₜ[K] w) = 0
      rw [eval, LinearMap.mem_ker.mp (hA hv), zero_mul]
    · apply span_le.mpr
      rintro _ ⟨v,_,w,hw,rfl⟩
      change L (v ⊗ₜ[K] w) = 0
      rw [eval, LinearMap.mem_ker.mp (hB hw), mul_zero]
  intro hm
  exact mul_ne_zero hf hg ((eval x y).symm.trans (LinearMap.mem_ker.mp (h hm)))

theorem escape_rectangles (A U X : Submodule K V) (D B Y : Submodule K W)
    (left : ¬ X ≤ A) (right : ¬ Y ≤ B) :
    ¬ rectangle X Y ≤ rectangle A D ⊔ rectangle U B := by
  obtain ⟨x,hx,ha⟩ := Set.not_subset.mp (show ¬ (X : Set V) ⊆ A from left)
  obtain ⟨y,hy,hb⟩ := Set.not_subset.mp (show ¬ (Y : Set W) ⊆ B from right)
  intro h
  have h1 : rectangle A D ≤ rectangle A (⊤ : Submodule K W) := by
    apply span_mono
    rintro _ ⟨v,hv,w,_,rfl⟩
    exact ⟨v,hv,w,Submodule.mem_top,rfl⟩
  have h2 : rectangle U B ≤ rectangle (⊤ : Submodule K V) B := by
    apply span_mono
    rintro _ ⟨v,_,w,hw,rfl⟩
    exact ⟨v,Submodule.mem_top,w,hw,rfl⟩
  exact escape A B ha hb ((h.trans (sup_le_sup h1 h2)) (subset_span ⟨x,hx,y,hy,rfl⟩))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

def rank (A : Submodule K M) : ℝ := finrank K A

/-- Equality for the two replicated joins forces pointwise inclusion
outside a null set, even without measurability of the subspace maps. -/
theorem containment (A B C : Ω → Submodule K M)
    (hp : Integrable (fun w => rank (A w ⊔ B w)) μ)
    (ht : Integrable (fun w => rank (A w ⊔ B w ⊔ C w)) μ)
    {s : ℝ} (pair : ∫ w, rank (A w ⊔ B w) ∂μ = s)
    (triple : ∫ w, rank (A w ⊔ B w ⊔ C w) ∂μ = s) :
    ∀ᵐ w ∂μ, C w ≤ A w ⊔ B w := by
  have eq := Witness.replication_ae _ _ hp ht (Filter.Eventually.of_forall fun w => by
    unfold rank
    exact_mod_cast (Submodule.finrank_mono
      (le_sup_left : A w ⊔ B w ≤ A w ⊔ B w ⊔ C w))) pair triple
  filter_upwards [eq] with w hw
  have e : A w ⊔ B w = A w ⊔ B w ⊔ C w :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left (by unfold rank at hw; exact_mod_cast hw.symm)
  exact le_sup_right.trans e.ge

/-- The single-copy common join rank cannot be preserved on both joins
if the tensor arrangement has this window of positive probability. -/
theorem no_replication [FiniteDimensional K (V ⊗[K] W)]
    (P Q R : Ω → Submodule K (V ⊗[K] W))
    (hp : Integrable (fun w => rank (P w ⊔ Q w)) μ)
    (ht : Integrable (fun w => rank (P w ⊔ Q w ⊔ R w)) μ)
    {S : Set Ω} (positive : μ S ≠ 0)
    (window : ∀ w ∈ S, ∃ (A : Submodule K V) (B : Submodule K W) (x : V) (y : W),
      x ∉ A ∧ y ∉ B ∧ P w ≤ rectangle A ⊤ ∧ Q w ≤ rectangle ⊤ B ∧ x ⊗ₜ[K] y ∈ R w) :
    (∫ w, rank (P w ⊔ Q w) ∂μ) ≠ ∫ w, rank (P w ⊔ Q w ⊔ R w) ∂μ := by
  intro eq
  have h := containment P Q R hp ht eq rfl
  apply positive
  apply measure_mono_null _ (ae_iff.mp h)
  intro w hw
  obtain ⟨A,B,x,y,hx,hy,hP,hQ,hr⟩ := window w hw
  intro hc
  exact escape A B hx hy ((sup_le_sup hP hQ) (hc hr))


/-- Rigidity on a common rectangle of independent draws. It is the SAME
containing observer almost surely across the whole window. -/
theorem common_side [SFinite μ] [FiniteDimensional K (V ⊗[K] V)]
    (A B C : Ω → Submodule K V) (T : Set Ω)
    (P Q R : Ω × Ω → Submodule K (V ⊗[K] V))
    (hp : Integrable (fun w => rank (P w ⊔ Q w)) (μ.prod μ))
    (ht : Integrable (fun w => rank (P w ⊔ Q w ⊔ R w)) (μ.prod μ))
    (eq : (∫ w, rank (P w ⊔ Q w) ∂μ.prod μ) = ∫ w, rank (P w ⊔ Q w ⊔ R w) ∂μ.prod μ)
    (window : ∀ u ∈ T, ∀ v ∈ T, P (u,v) ≤ rectangle (A u) ⊤ ∧
       Q (u,v) ≤ rectangle ⊤ (B v) ∧ rectangle (C u) (C v) ≤ R (u,v)) :
    (∀ᵐ u ∂μ, u ∈ T → C u ≤ A u) ∨ (∀ᵐ u ∂μ, u ∈ T → C u ≤ B u) := by
  by_contra hfail
  have fail := not_or.mp hfail
  let S := {u | ¬(u ∈ T → C u ≤ A u)}
  let U := {v | ¬(v ∈ T → C v ≤ B v)}
  have hs : μ S ≠ 0 := fun h => fail.1 (ae_iff.mpr h)
  have hu : μ U ≠ 0 := fun h => fail.2 (ae_iff.mpr h)
  have pos : μ.prod μ (S ×ˢ U) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hs hu
  refine no_replication P Q R hp ht pos ?_ eq
  rintro ⟨u,v⟩ ⟨hu',hv'⟩
  obtain ⟨ut,cu⟩ := Classical.not_imp.mp hu'
  obtain ⟨vt,cv⟩ := Classical.not_imp.mp hv'
  obtain ⟨x,hx,hA⟩ := Set.not_subset.mp (show ¬ (C u : Set V) ⊆ A u from cu)
  obtain ⟨y,hy,hB⟩ := Set.not_subset.mp (show ¬ (C v : Set V) ⊆ B v from cv)
  obtain ⟨hP,hQ,hR⟩ := window u ut v vt
  exact ⟨A u,B v,x,y,hA,hB,hP,hQ,hR (subset_span ⟨x,hx,y,hy,rfl⟩)⟩

#print axioms escape
#print axioms escape_rectangles
#print axioms containment
#print axioms no_replication
#print axioms common_side
end GaussianNoise.TensorWindow
