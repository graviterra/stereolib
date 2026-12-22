import TetraStereo.Gaussian.ColumnCompanionMap

/-!
# Graviterra — substitution and projection in the repeated signature

A substituted zero remains zero in each copy. Existential projection
keeps precisely the selected coordinates in all copies. Both operations
intertwine the basis column, including repetitions and empty sorts.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ScalarWitness ColumnInvariant
variable {V I J K E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {Q : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {e : I → E} [Fintype I] [Fintype J] [Fintype K]

def along (I : Type) (p : J → Option K) : I × J → Option (I × K) :=
  fun x => (p x.2).map (Prod.mk x.1)

def across (I : Type) (p : K → J) : I × K → I × J :=
  fun x => (x.1,p x.2)

theorem substitute (p : J → Option K) :
    Intertwines H D f e (fun x => plug x 0 ∘ p) (fun y => plug y 0 ∘ along I p) := by
  refine ⟨sub_graph H.alg p,sub_graph D _,fun x => ?_⟩
  funext y
  cases h : p y.2 <;> simp [along,col,h,plug]

theorem project (p : K → J) :
    Intertwines H D f e (select p) (select (across I p)) :=
  ⟨select_has H.alg p,select_has D _,fun _ => rfl⟩

variable [Module ℚ V] (C : Context H D f e)
include C

theorem Match.sub (a : Match H D f e P Q) (p : J → Option K) :
    Match H D f e (ScalarSyntax.sub p P) (ScalarSyntax.sub (along I p) Q) :=
  (substitute p).preimage C a

theorem Match.project (a : Match H D f e P Q) (p : K → J) :
    Match H D f e (select p '' P) (select (across I p) '' Q) :=
  ((ColumnCompanion.project p).exact_ranks C a).1

theorem Match.drop {A : Set (Option J → V)} {B : Set (I × Option J → V)}
    (a : Match H D f e A B) :
    Match H D f e (ScalarSyntax.drop A) (select (across I some) '' B) := by
  rw [drop_eq]
  exact a.project C some

#print axioms substitute
#print axioms project
#print axioms Match.sub
#print axioms Match.project
#print axioms Match.drop

end Graviterra.ColumnCompanion
end
