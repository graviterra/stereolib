import TetraStereo.Gaussian.ShearDyadicOrbit
import TetraStereo.Gaussian.ScalarRows

/-!
# Graviterra — transporting the exchange hypotheses to a rational function

The cubing orbit for the generator induces a separate infinite orbit for
every nonconstant function of that generator. It uses the same ordinary
scalars, old parameters, and conjugators.
-/

noncomputable section
namespace Graviterra.Shear.CubicFunction
open Function ScalarMeets ScalarTable ScalarTerms

variable {V K : Type} [AddCommGroup V] [Field K]
  {κ : Cardinal.{0}} {S : Space V κ} {H : Ambient S} {D : Old V}
  {C : K → V →+ V} {q : ℕ → K} {U : ℕ → V →+ V}

def symbol (q : ℕ → K) (z : RatFunc K) : ℕ ⊕ ℕ → RatFunc K
  | .inl n => RatFunc.C (q n)
  | .inr i => variablePower i z

theorem symbol_inj (hq : Injective q) {z : RatFunc K} (hz : Nonconstant z) :
    Injective (symbol q z) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hq (RatFunc.C_injective h))
  · exact (nonconstant_orbit hz j (q i) h.symm).elim
  · exact (nonconstant_orbit hz i (q j) h).elim
  exact congrArg Sum.inr (orbit_injective hz h)

variable (ρ : RatFunc K →+* AddMonoid.End V)

def orbit (z : RatFunc K) (i : ℕ) : V →+ V := ρ (variablePower i z)

lemma orbit_zero (z : RatFunc K) : orbit ρ z 0 = ρ z := by
  unfold orbit
  rw [variablePower_zero]

theorem lifted (M : Setup H D C q U) (F : Family H (fun z => ρ z))
    (hc : ∀ a, ρ (RatFunc.C a) = C a)
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i)
    (keep : ∀ z, Preserves D (ρ z)) (z : RatFunc K) (hz : Nonconstant z) :
    Setup H D C q (orbit ρ z) := by
  have eq (a : ℕ ⊕ ℕ) : mix C q (orbit ρ z) a = ρ (symbol q z a) := by
    cases a with
    | inl i => exact (hc (q i)).symm
    | inr i => rfl
  have hf : Family H (mix C q (orbit ρ z)) := by
    rw [funext eq]
    exact ⟨fun i => F.has (symbol q z i),fun i j => F.commute (symbol q z i) (symbol q z j),
      fun i j h => F.sep (symbol q z i) (symbol q z j) ((symbol_inj M.inj hz).ne h)⟩
  refine ⟨M.ranks,M.old,M.inj,M.ordinary,hf,?_,M.keepC,
    fun i => keep (variablePower i z),?_⟩
  · intro a i
    rw [← hc]
    exact F.commute _ _
  intro i
  obtain ⟨L,hl,ho,hu,hL⟩ := M.orbit i
  refine ⟨L,hl,ho,?_,hL⟩
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have comm (a : K) : Z * ρ (RatFunc.C a) = ρ (RatFunc.C a) * Z := by
    rw [hc]
    exact AddMonoidHom.ext (hL a)
  have step : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    have e : ρ RatFunc.X = U 0 := by simpa using hx 0
    rw [hx i,e]
    exact AddMonoidHom.ext hu
  rw [orbit_zero]
  exact fun x => DFunLike.congr_fun (transport ρ i Z comm step z) x

#print axioms symbol_inj
#print axioms lifted

end Graviterra.Shear.CubicFunction
end
