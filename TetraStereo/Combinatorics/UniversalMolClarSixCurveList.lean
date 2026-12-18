import TetraStereo.Combinatorics.UniversalMolClarSixCurveReal

/-! # Fixed menus after all real product probabilities on a qubit code
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Menu Inertia Quantum
variable {J H : Type*} [Fintype J] [Fintype H]
  {F : (J → ℂ) →ₗ[ℂ] Vector H} {f g : Vector H} {k d : ℕ}

def event (w : Rows H) (f : Vector H) := Complex.normSq (response H f w)

def RealProducts (f g : Vector H) : Prop :=
  ∀ w : Rows H, (∀ i b, conj (w i b) = w i b) → event w f = event w g

theorem real_agree (r : Rivals f g) : RealProducts f g := by
  intro w h
  have t : conj (response H f w) = response H g w := by
    simp only [response_at,map_sum,map_mul,map_prod,h,r.conjugate]
  rw [event,event,←t,Complex.normSq_conj]

def RecoversWith (F : (J → ℂ) →ₗ[ℂ] Vector H) (L : Fin k → Reading (Word H)) :=
  ∀ x y, energy (vector (F x)) = 1 → energy (vector (F y)) = 1 →
    RealProducts (F x) (F y) →
    (∀ i, L i (gram (vector (F x))) = L i (gram (vector (F y)))) →
      gram (vector (F x)) = gram (vector (F y))

def Supplement (F : (J → ℂ) →ₗ[ℂ] Vector H) (k : ℕ) : Prop :=
  ∃ L : Fin k → Reading (Word H), RecoversWith F L

def product_readout (w : Rows H) : Reading (Word H) :=
  Menu.readout (fun s => ∏ i, w i (s i))

theorem product_score (w : Rows H) (f : Vector H) :
    product_readout w (gram (vector f)) = event w f := by
  rw [product_readout,readout_score]
  rfl

def LocalSupplement (F : (J → ℂ) →ₗ[ℂ] Vector H) (k : ℕ) : Prop :=
  ∃ B : Fin k → Word H → Rows H,
    (∀ t x i, B t x i = B t (fun _ => x i) i) ∧
    (∀ t i x y, ∑ b, conj (B t (fun _ => x) i b) * B t (fun _ => y) i b =
      if x = y then 1 else 0) ∧
    RecoversWith F (fun i => product_readout (B i (fun _ => false)))

omit [Fintype J] in
theorem LocalSupplement.scalar (h : LocalSupplement F k) : Supplement F k := by
  obtain ⟨B,_,_,v⟩ := h
  exact ⟨_,v⟩

theorem Supplement.lower (h : Supplement F k) (b : RealBasis F) (i : Function.Injective F)
    (u : 2^d < Fintype.card J) (v : Fintype.card J ≤ 2^(d+1)) :
    2^(d+1)-1 ≤ k := by
  by_contra! t
  obtain ⟨L,m⟩ := h
  obtain ⟨x,y,r,e⟩ := real_rivals b i u v L (by simpa using t)
  exact r.different (m x y r.left r.right (real_agree r) e)

assert_kernel_only real_agree
assert_kernel_only Supplement.lower
end
end TetraStereo.Clar.Six.Curve
