import TetraStereo.Gaussian.ScalarCorners
import TetraStereo.Gaussian.ScalarRaw
import TetraStereo.Gaussian.HatDouble

/-!
# Graviterra — involutions recover the graph algebra on the arithmetic space

Self-doubling of the full table supplies the two opposite square-zero
maps for every subdiagram at once. We characterize the reduced subrings
normalized by the involutions. Their operators need not be preservers.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Set Function Hat ScalarTerms Normalizer
variable {S : Hat.System} [Module ℚ (Space S)]
  {D : Old (Space S)} (inc : InAmbient (ambient S) D)

abbrev End (S : Hat.System) [Module ℚ (Space S)] := Module.End ℚ (Space S)

include inc

def endRing (inc : InAmbient (ambient S) D) : Subring (End S) where
  carrier := {T | EndPreserves D T}
  zero_mem' := fun {_} [_] {_} hp _ _ => (ambient S).zero (inc hp)
  one_mem' := fun {_} [_] {_} _ _ hx => hx
  mul_mem' := fun {_ _} hf hg {_} [_] {_} hp x hx => hf hp _ (hg hp x hx)
  add_mem' := by
    intro f g hf hg K _ P hp x hx
    have H := inc hp
    have h := (ambient S).diff H (hf hp x hx)
      ((ambient S).diff H ((ambient S).zero H) (hg hp x hx))
    rw [zero_sub,sub_neg_eq_add] at h
    exact h
  neg_mem' := by
    intro f hf K _ P hp x hx
    have H := inc hp
    have h := (ambient S).diff H ((ambient S).zero H) (hf hp x hx)
    rw [zero_sub] at h
    exact h

omit inc in
def pass (e : Space S ≃ₗ[ℚ] Space S × Space S) (b : Bool) : End S where
  toFun x := e.symm (if b then (0,(e x).1) else ((e x).2,0))
  map_add' x y := by
    cases b <;> simp [map_add e,← map_add e.symm,Prod.mk_add_mk]
  map_smul' k x := by
    cases b <;> simp [map_smul e,← map_smul e.symm,Prod.smul_mk] <;>
      exact (smul_zero (A := Space S) k).symm

theorem doubling : ∃ u v : End S, Pair (endRing inc) u v := by
  obtain ⟨e,h⟩ := Hat.double S
  have keeps (b : Bool) : pass e b ∈ endRing inc := by
    intro K _ P hp x hx
    have h₁ := h (inc hp)
    have h₂ := (h₁ _).mp hx
    apply (h₁ _).mpr
    have h₀ := (ambient S).zero (inc hp)
    cases b
    · have he : e ∘ (pass e false ∘ x) = fun i => ((e (x i)).2,0) :=
        funext fun _ => e.apply_symm_apply _
      rw [he]
      exact ⟨h₂.2,h₀⟩
    have he : e ∘ (pass e true ∘ x) = fun i => (0,(e (x i)).1) :=
      funext fun _ => e.apply_symm_apply _
    rw [he]
    exact ⟨h₀,h₂.1⟩
  refine ⟨_,_,keeps false,keeps true,?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    apply e.injective
    simp [pass]
  · apply LinearMap.ext
    intro x
    apply e.injective
    simp [pass]
  apply LinearMap.ext
  intro x
  apply e.injective
  simp [pass,Prod.mk_add_mk]

omit inc in
theorem no_two (S : Hat.System) [Module ℚ (Space S)] : NoTwo (End S) := by
  intro X h
  apply LinearMap.ext
  intro x
  have hz : X x + X x = 0 := DFunLike.congr_fun h x
  rw [← two_smul (R := ℚ)] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
theorem centralizer (Y : End S) :
    (∀ g ∈ endRing inc, g*g = 1 → Commute Y g) ↔ CommutesWith D ℚ Y := by
  obtain ⟨_,_,h⟩ := doubling inc
  rw [h.central_iff]
  exact ⟨fun hh T he x => (DFunLike.congr_fun (hh T he).eq x).symm,
    fun hh T he => LinearMap.ext fun x => (hh T he x).symm⟩

theorem normalized {A : Subring (End S)} (h : Reduced A) :
    Stable (endRing inc) A ↔ ∀ Y ∈ A, CommutesWith D ℚ Y := by
  obtain ⟨_,_,p⟩ := doubling inc
  rw [p.normal_iff (no_two S) h]
  exact ⟨fun hh Y hy T ht x => (DFunLike.congr_fun (hh Y hy T ht).eq x).symm,
    fun hh Y hy T ht => LinearMap.ext fun x => (hh Y hy T ht x).symm⟩

theorem normalized_fixed {A : Subring (End S)} (h : Reduced A) (st : Stable (endRing inc) A)
    (Y : End S) (hy : Y ∈ A) (g : End S) (hg : g ∈ endRing inc) (e : g*g = 1) :
    g * Y * g = Y := by
  have c := (centralizer inc Y).mpr ((normalized inc h).mp st Y hy) g hg e
  rw [← c.eq,mul_assoc,e,mul_one]

variable (lin : WithLinear D ℚ) (cl : ScalarGenerated.Closed (ambient S) D)
include lin cl

theorem fixed_iff (Y : End S) :
    (∀ g ∈ endRing inc, g*g = 1 → Commute Y g) ↔ D.has (ScalarTerms.graph Y) :=
  (centralizer inc Y).trans (commutant inc cl lin Y)

theorem normalized_iff {A : Subring (End S)} (h : Reduced A) :
    Stable (endRing inc) A ↔ ∀ Y ∈ A, D.has (ScalarTerms.graph Y) := by
  rw [normalized inc h]
  simp only [commutant inc cl lin]

#print axioms doubling
#print axioms centralizer
#print axioms normalized
#print axioms normalized_fixed
#print axioms fixed_iff
#print axioms normalized_iff

end Graviterra.Reconstruction
end
