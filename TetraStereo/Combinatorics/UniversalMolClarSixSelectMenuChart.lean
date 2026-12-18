import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuSplit

/-! # Transfer to every honeycomb matching span
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support

variable {I : Type*} [Fintype I] {E : I → I → Prop}

def embed (E : I → I → Prop) : RVec (Drawing E) →ₗ[ℝ] RVec (Bits I) where
  toFun a := fun s => ∑ P, a P * (Bonds.bond P.val s).re
  map_add' a b := by
    funext s
    simp [add_mul,sum_add_distrib]
  map_smul' r a := by
    funext s
    simp [mul_sum,mul_assoc]

theorem embed_eq (a : RVec (Drawing E)) (s : Bits I) :
    (embed E a s : ℂ) = synthesize (E := E) (fun i => a i) s := by
  change ((∑ P, a P * (Bonds.bond P.val s).re : ℝ) : ℂ) = _
  rw [Complex.ofReal_sum,synthesize]
  exact sum_congr rfl fun _ _ => by
    rw [Complex.ofReal_mul,Complex.conj_eq_iff_re.mp (Star.bond_real _ _)]

variable [DecidableEq I]

omit [DecidableEq I] in
theorem embed_inj (c : Chart E) : Function.Injective (embed E) := by
  intro x y h
  have p : synthesize (E := E) (fun i => x i) = synthesize (E := E) (fun i => y i) := by
    funext s
    rw [←embed_eq,←embed_eq,h]
  exact funext fun i => Complex.ofReal_injective (congrFun (synthesize_inj c p) i)

theorem wave_drawn (x y : RVec (Drawing E)) :
    Drawn E (vector (wave (embed E x) (embed E y))) := by
  apply drawn_vector.mpr
  refine ⟨wave x y,?_⟩
  funext s
  rw [wave_eq,embed_eq,embed_eq]
  simp only [synthesize,wave_eq,add_mul,sum_add_distrib,mul_sum,mul_assoc]

variable {S T : Type*} [Fintype S] [Fintype T]

theorem matching (c : Chart E) (A : S → Bits I → ℂ) (L : T → Reading (Bits I))
    (h : Fintype.card S + Fintype.card T < charge (Fintype.card (Drawing E)) (Fintype.card S)) :
    ∃ f g : Bits I → ℂ, Drawn E (vector f) ∧ Drawn E (vector g) ∧
      Rivals f g ∧ SameZ (vector f) (vector g) ∧ Six.Products (vector f) (vector g) ∧
      (∀ j, score (A j) f = score (A j) g) ∧
      (∀ j, L j (gram (vector f)) = L j (gram (vector g))) := by
  obtain ⟨x,y,r,a,b⟩ := mixed (embed_inj c) A L h
  exact ⟨_,_,wave_drawn x y,by rw [←map_neg]; exact wave_drawn x (-y),r,r.corner,r.products,a,b⟩

assert_kernel_only matching
end
end TetraStereo.Clar.Six.Menu
