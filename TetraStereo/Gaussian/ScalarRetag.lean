import TetraStereo.Gaussian.ScalarRaw
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — transporting a generated diagram through an arithmetic basis change

A change of coordinates with an arithmetic graph preserves rank
and sends all rational constructions to their counterparts. The
tests may be indexed by any set.
-/

noncomputable section
namespace Graviterra.Retag

open Set Function Hat ScalarWitness ScalarTerms ScalarTable
variable {S : Hat.System} {J : Type} [Fintype J] {D : Old (Space S)}
  {P Q : Set (J → Space S)}
  (T : Space S ≃+ Space S)

def pull (P : Set (J → Space S)) := {v : J → Space S | T ∘ v ∈ P}

omit [Fintype J] in
theorem undo (P : Set (J → Space S)) : pull T.symm (pull T P) = P := by
  ext v
  have e : T ∘ (T.symm ∘ v) = v := funext fun _ => T.apply_symm_apply _
  exact iff_of_eq (congrArg (· ∈ P) e)

omit [Fintype J] in
theorem backwards (P : Set (J → Space S)) :
    ScalarTable.act T.toAddMonoidHom J '' pull T P = P := by
  apply Subset.antisymm (by rintro _ ⟨v,h,rfl⟩; exact h)
  intro v hv
  have e : T ∘ (T.symm ∘ v) = v := funext fun _ => T.apply_symm_apply _
  exact ⟨T.symm ∘ v,by change T ∘ (T.symm ∘ v) ∈ P; rwa [e],e⟩

def transported (D : Old (Space S)) : Old (Space S) where
  has := fun P => D.has (pull T P)
  full := D.full
  cap := fun h g => D.cap h g
  sub := by
    intro I K _ _ f P h
    have e (v : K → Space S) : plug (T ∘ v) 0 ∘ f = T ∘ (plug v 0 ∘ f) := by
      funext i
      change plug (T ∘ v) 0 (f i) = T (plug v 0 (f i))
      cases f i with
      | none => exact T.map_zero.symm
      | some => rfl
    convert D.sub f h using 1
    ext v
    exact iff_of_eq (congrArg (· ∈ P) (e v))
  drop := by
    intro I _ P h
    have e (v : I → Space S) (x : Space S) : T ∘ plug v x = plug (T ∘ v) (T x) := by
      funext i
      cases i <;> rfl
    convert D.drop h using 1
    ext v
    change (∃ x, plug (T ∘ v) x ∈ P) ↔ (∃ x, T ∘ plug v x ∈ P)
    simp only [e]
    exact T.surjective.exists
  diag := by
    convert D.diag using 1
    ext v
    exact T.injective.eq_iff

variable {T}
theorem linear [Module ℚ (Space S)] (h : WithLinear D ℚ) : WithLinear (transported T D) ℚ := by
  constructor
  · intro q
    change D.has (pull T (ScalarTerms.graph (fun v => q • v)))
    convert h.scalar q using 1
    ext v
    change q • T (v false) = T (v true) ↔ _
    rw [← map_rat_smul T,T.injective.eq_iff]
    rfl
  change D.has (pull T {u : Option Bool → Space S | u (some false) + u (some true) = u none})
  convert h.sum using 1
  ext v
  change T (v (some false)) + T (v (some true)) = T (v none) ↔ _
  rw [← map_add,T.injective.eq_iff]
  rfl

variable (g : (ambient S).alg.has (ScalarTerms.graph T))
include g

theorem has (hp : (ambient S).alg.has P) : (ambient S).alg.has (pull T P) :=
  ScalarMatrixRules.map_preimage (act_has (X := T.toAddMonoidHom) g) hp

theorem rank_eq (hp : (ambient S).alg.has P) : rank (pull T P) = rank P := by
  have a : rank (ScalarTable.act T.toAddMonoidHom J '' pull T P) = rank (pull T P) :=
    rank_act (ranks S) g (has g hp)
  rw [backwards] at a
  exact a.symm

theorem dist_eq (hp : (ambient S).alg.has P) (hq : (ambient S).alg.has Q) :
    ScalarTable.dist (ranked S) (pull T P) (pull T Q) = ScalarTable.dist (ranked S) P Q := by
  change rank (pull T P) + rank (pull T Q) - 2 * rank (pull T (P ∩ Q)) =
    rank P + rank Q - 2 * rank (P ∩ Q)
  rw [rank_eq g hp,rank_eq g hq,rank_eq g ((ambient S).alg.cap hp hq)]

theorem closed (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D) :
    ScalarGenerated.Closed (ambient S) (transported T D) := by
  intro K _ P hp app
  apply cl (has g hp)
  intro ε hε
  obtain ⟨Q,hq,d⟩ := app ε hε
  have a : (ambient S).alg.has Q := (backwards T Q) ▸
    ScalarMatrixRules.map_image (act_has (X := T.toAddMonoidHom) g) (hd hq)
  exact ⟨pull T Q,hq,(dist_eq g hp a).trans_lt d⟩

theorem generated [Module ℚ (Space S)] (R : Reconstruction.Raw S)
    (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (l : WithLinear D ℚ) (h : ∀ Q ∈ R.tests, D.has (pull T Q))
    (hp : R.completed.has P) : D.has (pull T P) :=
  R.minimal (D := transported T D) (P := P) (linear (T := T) l) (closed g hd cl) h hp

#print axioms undo
#print axioms linear
#print axioms rank_eq
#print axioms closed
#print axioms generated

end Graviterra.Retag
end
