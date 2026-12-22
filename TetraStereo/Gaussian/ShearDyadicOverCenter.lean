import TetraStereo.Gaussian.ShearDyadicArbitrary
import TetraStereo.Gaussian.ShearDyadicOrbit

/-!
# Graviterra — full separation over an arbitrary central field

Every nonconstant rational function in the cubing generator has a full
rank difference from every old or central operator. Coefficients may come
from any field represented centrally in the arithmetic table, even when
their graphs have no given finite-stage representatives.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms CubicFunction

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (M : Setup H D C q U) (ρ : RatFunc K →+* AddMonoid.End V)

private def endOf {Y : V → V} (h : H.alg.has (ScalarTerms.graph Y)) : AddMonoid.End V where
  toFun := Y
  map_zero' := H.zero h
  map_add' x y := by
    have neg : Y (-y) = -Y y := by
      simpa only [zero_sub,show Y 0 = 0 from H.zero h] using graph_sub h 0 y
    simpa only [sub_neg_eq_add,neg] using graph_sub h x (-y)

private theorem constants (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (L : AddMonoid.End V) (hl : H.alg.has (ScalarTerms.graph L)) (a : K) :
    L * ρ (RatFunc.C a) = ρ (RatFunc.C a) * L :=
  AddMonoidHom.ext (fun x => ((hc a).2 L hl x).symm)

include M in
theorem separation (hρ : Family H (fun z => ρ z)) (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i)
    {z : RatFunc K} (hz : Nonconstant z)
    {Y : V → V} (h : D.has (ScalarTerms.graph Y) ∨ Central H Y) : Gap S Y (ρ z) := by
  have hy : H.alg.has (ScalarTerms.graph Y) := h.elim M.old (fun h => h.1)
  let B := endOf hy
  have b : Coefficient H D B := admissible M.old h
  have x0 : ρ RatFunc.X = U 0 := by simpa using hx 0
  have step : B * ρ RatFunc.X = ρ RatFunc.X ^ (3^0) * B := by
    rw [hx 0,x0]
    exact AddMonoidHom.ext (b.stable _ (M.joint.has (.inr 0)) (M.keepU 0))
  have stable : Stable (fun z => ρ z) (ScalarTerms.graph Y) := by
    intro w v hv
    have e := CubicFunction.transport ρ 0 B (constants ρ hc B hy) step w
    rw [variablePower_zero] at e
    exact (DFunLike.congr_fun e (v false)).trans (congrArg (ρ w) hv)
  apply full_gap M.ranks hy (X := ρ z) (hρ.has z)
  apply no_agreement M.ranks hρ hy stable (graph_vertical hy)
    (fun i => variablePower i z) (orbit_injective hz) z
  intro i
  obtain ⟨L,hl,ho,hu,_⟩ := M.orbit i
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have s : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    rw [hx i,x0]
    exact AddMonoidHom.ext hu
  have eq := CubicFunction.transport ρ i Z (constants ρ hc Z hl) s z
  exact move_agreement M.ranks hl hy
    (fun v hv => (b.stable Z hl ho (v false)).trans (congrArg L hv))
    (X := ρ z) (Y := ρ (variablePower i z)) (hρ.has z) (DFunLike.congr_fun eq)

def cubeTower (X : AddMonoid.End V) (i : ℕ) : AddMonoid.End V := X ^ (3^i)

include M in
theorem over_center (f : K →+* AddMonoid.End V) (hf : ∀ a, Central H (f a))
    (powers : ∀ i, cubeTower (U 0) i = U i) :
    ∃ r : RatFunc K →+* AddMonoid.End V, r RatFunc.X = U 0 ∧
      (∀ a, r (RatFunc.C a) = f a) ∧ Family H (fun z => r z) ∧
      ∀ z, Nonconstant z → ∀ Y : V → V,
        D.has (ScalarTerms.graph Y) ∨ Central H Y → Gap S Y (r z) := by
  obtain ⟨r,rx,rc,F⟩ := extension M f (fun a => admissible M.old (.inr (hf a)))
  have c (a : K) : Central H (r (RatFunc.C a)) := by rw [rc]; exact hf a
  have x (i : ℕ) : r RatFunc.X ^ (3^i) = U i := by rw [rx]; exact powers i
  exact ⟨r,rx,rc,F,fun _ hz _ h => separation M r F c x hz h⟩

#print axioms separation
#print axioms over_center

end Graviterra.Shear.OrbitTest
end
