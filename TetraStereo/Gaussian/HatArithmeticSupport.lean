import TetraStereo.Gaussian.HatArithmeticContent
import Mathlib.Algebra.Module.End
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Graviterra — converting content into rank and support

The argument only uses divisibility detected by rank, nilpotence of
nonunits, and a leading-unit test. It does not require a field of
coefficients or a choice of representatives of a residue field.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Content

open Function Set

variable {R V : Type} [CommRing R] [AddCommGroup V]
  (f : R →+* AddMonoid.End V) (U : AddMonoid.End V) (ρ : (V → V) → ℝ)

def Law : Prop :=
  ∀ (m : ℕ) (a : Fin (m+1) → R),
    let T := evaluate f U a
    (∃ i, ρ T = ρ (f (a i)) ∧ ∀ j, ρ (f (a j)) ≤ ρ (f (a i))) ∧
    (∀ x, x ∈ range T ↔ ∃ i, x ∈ range (f (a i))) ∧
    (∀ x, T x = 0 ↔ ∀ i, f (a i) x = 0) ∧
    (Bijective T ↔ ∃ i, IsUnit (a i))

variable (commutes : ∀ x, Commute (f x) U)
  (nil : ∀ x : R, ¬ IsUnit x → IsNilpotent x)
  (reflects : ∀ x : R, Bijective (f x) → IsUnit x)
  (bij : ∀ v : AddMonoid.End V, IsUnit v → Bijective v)
  (divides : ∀ x y, ρ (f y) ≤ ρ (f x) → x ∣ y)
  (measure : ∀ a b : V → V, range a = range b → ρ a = ρ b)
  (h : Leading f U)

include commutes nil reflects bij divides measure h

theorem law : Law f U ρ := by
  intro m a
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image
    (fun j : Fin (m+1) => ρ (f (a j))) Finset.univ_nonempty
  have hmax (j) : ρ (f (a j)) ≤ ρ (f (a i)) := hi j (Finset.mem_univ _)
  have hd (j) : a i ∣ a j := divides _ _ (hmax j)
  obtain ⟨v,hv,hc,he⟩ := factor f U commutes nil h a i hd
  have hb := bij v hv
  have hr : range (evaluate (E := AddMonoid.End V) f U a) = range (f (a i)) := by
    rw [he]
    exact hb.2.range_comp (f (a i))
  refine ⟨⟨i,measure _ _ hr,hmax⟩,?_,?_,?_⟩
  · intro x
    rw [hr]
    refine ⟨fun hx => ⟨i,hx⟩,?_⟩
    rintro ⟨j,y,rfl⟩
    obtain ⟨c,hj⟩ := hd j
    rw [hj,map_mul]
    exact ⟨f c y,rfl⟩
  · intro x
    have hk : evaluate (E := AddMonoid.End V) f U a x = 0 ↔ f (a i) x = 0 := by
      rw [he,hc.eq]
      exact ⟨fun e => hb.1 (e.trans (map_zero v).symm),fun e =>
        (congrArg v e).trans (map_zero v)⟩
    rw [hk]
    refine ⟨fun hx j => ?_,fun hall => hall i⟩
    obtain ⟨c,hj⟩ := hd j
    rw [hj,mul_comm,map_mul]
    exact (congrArg (f c) hx).trans (map_zero (f c))
  refine ⟨fun ht => ⟨i,reflects _ ⟨?_,?_⟩⟩,
    fun h' => bij _ (primitive f U commutes nil h a h')⟩
  · intro x y hxy
    apply ht.1
    rw [he,hc.eq]
    exact congrArg v hxy
  intro y
  obtain ⟨x,hx⟩ := ht.2 y
  exact hr.subset ⟨x,hx⟩

#print axioms law

end Graviterra.Hat.Arithmetic.Content
