import TetraStereo.Gaussian.ProbeMeasure
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.HatOperatorRank
import TetraStereo.Gaussian.ScalarArithmetic

/-!
# Graviterra — the graph probe and its images have arithmetic labels

An injective additive map with an arithmetic graph preserves the unary
rank and distance of arithmetic labels. The kernel of one lifted stage
equation realizes the probe inside the original space.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Function Set

variable {S : System} {X Y : Set (Space S)} {f : AddMonoid.End (Space S)}

theorem window_label (S : System) (A B : Operators S) :
    un (zeroSet S (1-A-B)) = window (liftEnd S A) (liftEnd S B) := by
  rw [kernel_hat,map_sub,map_sub,map_one]
  ext x
  change x - liftEnd S A x - liftEnd S B x = 0 ↔ _
  exact sub_eq_zero

lemma unary_map : unary (f '' X) = ScalarTable.act f Unit '' unary X := by
  ext u
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨fun _ => x,hx,funext fun i => by cases i; exact he⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x (),hx,rfl⟩

def Labeled (f : AddMonoid.End (Space S)) :=
  (ambient S).alg.has (ScalarTerms.graph f)

lemma mapped (hf : Labeled f) (hx : Hat.Single X) : Hat.Single (f '' X) := by
  rw [single,unary_map]
  exact ScalarTable.image_has (H := ambient S) (ScalarTable.act_has hf) (single.mp hx)

lemma same_weight (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X) :
    weight (f '' X) = weight X := by
  have h : ScalarTable.part (ScalarTable.act f Unit) (unary X) = {0} := by
    refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨(ambient S).zero (single.mp hx),map_zero _⟩)
    intro x hx'
    exact funext fun i => hi ((congrFun hx'.2 i).trans (map_zero f).symm)
  have g : (ambient S).alg.has (ScalarTable.plot (ScalarTable.act f Unit)) :=
    ScalarTable.act_has hf
  have eq := ScalarTable.nullity (ranks S) g (single.mp hx)
  rw [h,(ranks S).empty,add_zero,← unary_map] at eq
  exact eq.symm

theorem same_distance (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X) (hy : Hat.Single Y) :
    dist (f '' X) (f '' Y) = dist X Y := by
  rw [dist,dist,← Set.image_inter hi,same_weight hf hi hx,same_weight hf hi hy,
    same_weight hf hi (single_cap hx hy)]

theorem away (hf : Labeled f) (hi : Injective f) (hx : Hat.Single X)
    (hc : Complements (f '' X) X) (hy : Hat.Single Y) (he : f '' Y = Y) :
    1/2 ≤ dist X Y := by
  have h := triangle (mapped hf hx) hy hx
  have e := same_distance hf hi hx hy
  rw [he] at e
  rw [maximal (mapped hf hx) hx hc,e,symmetry Y X] at h
  linarith only [h]

theorem is_subspace [Module ℚ (Space S)] (hx : Hat.Single X) :
    ∃ L : Submodule ℚ (Space S), (L : Set (Space S)) = X := by
  obtain ⟨P,rfl⟩ := hx
  exact ⟨{ carrier := un P
           zero_mem' := hat_zero P
           add_mem' := fun h k => hat_add P h k
           smul_mem' := fun q _ h => hat_smul S P q h }, rfl⟩

#print axioms window_label
#print axioms mapped
#print axioms same_weight
#print axioms same_distance
#print axioms away
#print axioms is_subspace

end Graviterra.Probe
