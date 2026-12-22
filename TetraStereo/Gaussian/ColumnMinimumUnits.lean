import TetraStereo.Gaussian.ColumnMinimumDiagram
import TetraStereo.Gaussian.ColumnMinimumDecay
import TetraStereo.Gaussian.ColumnMinimumGraph

/-!
# Graviterra — every old graph map is a sum of two old automorphisms

This requires only a rank-closed rational old diagram in the arithmetic
space. A rank Fitting split supplies the two injective additive maps,
each defined by an old graph on each summand. Rank-nullity forces their
surjectivity. Their inverse graphs are old by coordinate exchange.
The same two maps work simultaneously in every arithmetic centralizer
containing the original map.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Function Hat ScalarTerms
variable {S : Hat.System} {D : Old (Space S)} {T : Space S →+ Space S}

def contract (u : (Unit → Space S) →+ (Unit → Space S)) : Space S →+ Space S where
  toFun x := u (fun _ => x) ()
  map_zero' := congrFun u.map_zero ()
  map_add' x y := congrFun (map_add u (fun _ : Unit => x) (fun _ => y)) ()

lemma contract_injective {u : (Unit → Space S) →+ (Unit → Space S)}
    (hu : Injective u) : Injective (contract u) := by
  intro x y h
  have e : u (fun _ => x) = u (fun _ => y) := funext fun | () => h
  exact congrFun (hu e) ()

lemma contract_apply (u : (Unit → Space S) →+ (Unit → Space S)) (x y : Unit → Space S) :
    contract u (x () + y ()) = u (x+y) () := by
  have e : (fun _ : Unit => x () + y ()) = x+y := funext (fun | () => rfl)
  change u (fun _ => x () + y ()) () = _
  rw [e]

theorem onto (ht : (ambient S).alg.has (ScalarTerms.graph T))
    (inj : Injective T) : Surjective T := by
  let t := ScalarTable.act T Unit
  have hf := ScalarTable.act_has (J := Unit) ht
  have hz : ScalarTable.part t univ = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_univ _,t.map_zero⟩)
    intro x h
    exact funext fun i => inj ((congrFun h.2 i).trans T.map_zero.symm)
  have r : rank (univ : Set (Unit → Space S)) =
      rank (t '' univ) + rank (ScalarTable.part t univ) :=
    ScalarTable.nullity (Hat.ranks S) hf (ambient S).alg.full
  rw [hz,zero_rank,add_zero] at r
  have full : t '' univ = univ := by
    by_contra ne
    exact (strict (ScalarMatrixRules.map_image hf (ambient S).alg.full)
      (ambient S).alg.full (subset_univ _) ne).ne r.symm
  intro y
  obtain ⟨x,_,e⟩ := full.symm.subset (mem_univ (fun _ : Unit => y))
  exact ⟨x (),congrFun e ()⟩

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (lin : WithLinear D ℚ)

theorem fitting (ht : D.has (ScalarTerms.graph T)) :
    Iteration (arity hd cl lin Unit) (ScalarTable.act T Unit) := by
  refine ⟨transport hd cl lin ht,ScalarTable.bot_has D,?_⟩
  have e : {v : Unit → Space S | ScalarTable.act T Unit v = v} =
      {v : Unit → Space S | v ∘ (fun _ : Bool => ()) ∈ ScalarTerms.graph T} := by
    ext v
    exact ⟨fun h => congrFun h (),fun h => funext (fun | () => h)⟩
  rw [e]
  exact (ambient S).alg.pull (fun _ : Bool => ()) (hd ht)

include hd cl lin

theorem two_units_central (ht : D.has (ScalarTerms.graph T)) :
    ∃ U V : Space S →+ Space S, D.has (ScalarTerms.graph U) ∧
      D.has (ScalarTerms.graph V) ∧ Bijective U ∧ Bijective V ∧ U + V = T ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        (∀ x, X (T x) = T (X x)) → ∀ x, X (U x) = U (X x) ∧ X (V x) = V (X x) := by
  let H := fitting hd cl lin ht
  obtain ⟨u,v,iu,iv,eu,ev,e⟩ := H.pieces
  have hu : D.has (ScalarTerms.graph (contract u)) := by
    apply Graph.patch (F := id) (G := fun x => T x + T x) lin H.transient.old
      H.permanent.old H.decompose D.diag (Graph.twice lin ht)
    intro x hx y hy
    exact (contract_apply u x y).trans (congrFun (eu x hx y hy) ())
  have hv : D.has (ScalarTerms.graph (contract v)) := by
    apply Graph.patch (F := fun x => T x - x) (G := fun x => -T x) lin H.transient.old
      H.permanent.old H.decompose (Graph.shift lin ht) (Graph.negate lin ht)
    intro x hx y hy
    exact (contract_apply v x y).trans (congrFun (ev x hx y hy) ())
  have eq : contract u + contract v = T := by
    apply AddMonoidHom.ext
    intro x
    exact congrFun (congrArg (fun a : (Unit → Space S) →+ (Unit → Space S) =>
      a (fun _ => x)) e) ()
  refine ⟨_,_,hu,hv,⟨contract_injective iu,onto (hd hu) (contract_injective iu)⟩,
    ⟨contract_injective iv,onto (hd hv) (contract_injective iv)⟩,eq,?_⟩
  intro X hx comm x
  let s := ScalarTable.act X Unit
  have c (w : Unit → Space S) : s (ScalarTable.act T Unit w) = ScalarTable.act T Unit (s w) :=
    funext fun i => comm (w i)
  obtain ⟨kn,kl⟩ := H.simultaneous s
    (fun hp => ScalarMatrixRules.map_preimage (ScalarTable.act_has hx) hp) c
  have E (w : Unit → Space S) : s (u w) = u (s w) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := H.decompose w
    rw [eu a ha b hb,map_add s,map_add s,c,map_add s,eu _ (kn ha) _ (kl hb)]
  have f : X (contract u x) = contract u (X x) := congrFun (E (fun _ => x)) ()
  refine ⟨f,?_⟩
  have d := comm x
  rw [← eq,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add X,f] at d
  exact add_left_cancel d

theorem two_units (ht : D.has (ScalarTerms.graph T)) :
    ∃ U V : Space S →+ Space S, D.has (ScalarTerms.graph U) ∧
      D.has (ScalarTerms.graph V) ∧ Bijective U ∧ Bijective V ∧ U + V = T := by
  obtain ⟨U,V,hu,hv,iu,iv,e,_⟩ := two_units_central hd cl lin ht
  exact ⟨U,V,hu,hv,iu,iv,e⟩

theorem stable_of_units {I : Type} [Fintype I] {P : Set (I → Space S)}
    (hp : Named P)
    (keep : ∀ U : Space S →+ Space S, D.has (ScalarTerms.graph U) →
      Bijective U → ∀ v ∈ P, U ∘ v ∈ P)
    (ht : D.has (ScalarTerms.graph T)) (v) (h : v ∈ P) : T ∘ v ∈ P := by
  obtain ⟨U,V,hu,hv,iu,iv,e⟩ := two_units hd cl lin ht
  rw [← e]
  exact add hp (keep U hu iu v h) (keep V hv iv v h)

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.onto
#print axioms Graviterra.ColumnMinimum.fitting
#print axioms Graviterra.ColumnMinimum.two_units_central
#print axioms Graviterra.ColumnMinimum.two_units
#print axioms Graviterra.ColumnMinimum.stable_of_units
