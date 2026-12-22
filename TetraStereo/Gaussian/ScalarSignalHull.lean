import TetraStereo.Gaussian.ScalarSignalBound

/-!
# Graviterra — the intrinsic histories of a readout

Consider the entire response as a function of the operator. Keep the
histories of its possible outputs under every preserving assignment.
Their least old envelope depends only on this function, irrespective
of how the equations and internal variables were presented.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain Reconstruction

abbrev Readout (S : Hat.System) (K : Type) :=
  (Space S →+ Space S) → Set (K → Space S)

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {F : Readout S K}

def hull (D : Old (Space S)) (F : Readout S K) (n : ℕ) :=
  meetsOf D {w | ∃ (T : Space S →+ Space S), Preserves D T ∧ ∃ v ∈ F T, column T v n = w}

omit [Fintype K] in
theorem realized (keep : Preserves D X) {v} (hv : v ∈ F X) :
    column X v n ∈ hull D F n := fun _ _ h => h ⟨X,keep,v,hv,rfl⟩

omit [Fintype K] in
theorem least_hull {R : Set (Index n K → Space S)} (hr : D.has R)
    (h : ∀ T : Space S →+ Space S, Preserves D T → ∀ v ∈ F T, column T v n ∈ R) : hull D F n ⊆ R := by
  refine fun _ a => a R hr ?_
  rintro _ ⟨T,p,v,e,rfl⟩
  exact h _ p _ e

omit [Fintype K] in
theorem identical {G : Readout S K} (h : ∀ T : Space S →+ Space S, Preserves D T → F T = G T) :
    hull D F n = hull D G n := by
  unfold hull
  congr 1
  ext w
  exact ⟨by rintro ⟨T,p,x,g,rfl⟩; exact ⟨T,p,x,h T p ▸ g,rfl⟩,
         by rintro ⟨T,p,x,g,rfl⟩; exact ⟨T,p,x,(h T p).symm ▸ g,rfl⟩⟩

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
include hd cl

theorem named (F : Readout S K) (n : ℕ) : D.has (hull D F n) := least hd cl _

theorem prefix_eq : select prev '' hull D F (n+1) = hull D F n := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (least_hull (D.pull prev (named hd cl F n))
      fun _ p _ h => realized p h)
  refine least_hull (ScalarMatrixRules.map_image (select_has D prev) (named hd cl F _)) ?_
  exact fun _ p _ h => ⟨_,realized p h,rfl⟩

theorem suffix_le : select next '' hull D F (n+1) ⊆ hull D F n := by
  refine image_subset_iff.mpr (least_hull (D.pull next (named hd cl F n)) ?_)
  intro T p x h
  have e : select next (column T x (n+1)) = T ∘ column T x n :=
    funext fun j => iterate_succ_apply' T j.1.val _
  rw [mem_preimage,e]
  exact p (named hd cl F n) _ (realized p h)

def width (D : Old (Space S)) (F : Readout S K) (n : ℕ) := rank (hull D F n)
def increment (D : Old (Space S)) (F : Readout S K) (n : ℕ) := rank (fibre (hull D F n))

theorem add_one (n : ℕ) : width D F (n+1) = width D F n + increment D F (n+1) := by
  have e : rank (hull D F (n+1)) = rank (select prev '' hull D F (n+1)) +
      rank (fibre (hull D F (n+1))) :=
    nullity (ranks S) (select_has (ambient S).alg prev) (hd (named hd cl F _))
  rwa [prefix_eq hd cl] at e

theorem declining : Antitone (increment D F) := by
  apply antitone_nat_of_succ_le
  intro m
  have a := named hd cl F
  refine le_trans ?_ (smaller_fibre (hd (a m)))
  apply mono (ranks S) (fibre_has (hd (a _))) (fibre_has (hd (old_window (a m))))
  intro v hv
  refine ⟨⟨?_,suffix_le hd cl ⟨v,hv.1,rfl⟩⟩,hv.2⟩
  change select prev v ∈ hull D F m
  rw [← prefix_eq hd cl]
  exact ⟨_,hv.1,rfl⟩

theorem supporting (n j : ℕ) :
    width D F j ≤ width D F n + ((j:ℝ)-n)*increment D F (n+1) :=
  History.tangent (add_one hd cl) (declining hd cl) n j

#print axioms identical
#print axioms prefix_eq
#print axioms suffix_le
#print axioms add_one
#print axioms declining
#print axioms supporting

end Graviterra.ScalarIteration.Signal
end
