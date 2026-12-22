import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — the chain of outputs reachable from zero

At every finite step of an old linear relation, the possible outputs
are unchanged when subtracting the value of any old-preserving map
at the input. The correction is supplied by the preceding step.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarMeets ScalarTerms ScalarTable
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} [Fintype I] [Fintype J] {P : Set (I → V)}
  {X : V →+ V} {Y Z : Set (J → V)}
  (i o : J → I)

def restrictInput (P : Set (I → V)) (i : J → I) (Z : Set (J → V)) :=
  P ∩ (select i ⁻¹' Z)

def reach (P : Set (I → V)) (i o : J → I) : ℕ → Set (J → V)
  | 0 => {0}
  | n+1 => select o '' restrictInput P i (reach P i o n)

omit [Fintype I] [Fintype J] in
theorem reach_succ (P : Set (I → V)) (i o : J → I) (n : ℕ) :
    reach P i o (n+1) = select o '' restrictInput P i (reach P i o n) := rfl

omit [Fintype I] [Fintype J] in
theorem restrict_mono (h : Y ⊆ Z) : restrictInput P i Y ⊆ restrictInput P i Z :=
  fun _ hv => ⟨hv.1,h hv.2⟩

theorem restrict_has (hp : D.has P) (hz : D.has Z) : D.has (restrictInput P i Z) :=
  D.cap hp (D.pull i hz)

theorem reach_has (hp : D.has P) (n : ℕ) : D.has (reach P i o n) := by
  induction n with
  | zero => exact bot_has D
  | succ n ih => exact ScalarMatrixRules.map_image (select_has D o) (restrict_has i hp ih)

omit [Fintype I] [Fintype J] in
theorem reach_mono (h : (0 : I → V) ∈ P) : Monotone (reach P i o) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr ⟨0,⟨h,rfl⟩,rfl⟩
  | succ n ih => exact image_mono (restrict_mono i ih)

omit [Fintype I] [Fintype J] in
theorem residual_eq (X : V →+ V) (v : I → V) :
    residual i o X v = select o v - X ∘ select i v := rfl

variable (hd : InAmbient H D) (hp : D.has P) (hx : Preserves D X)
include hd hp hx

theorem step_image (n : ℕ) :
    residual i o X '' restrictInput P i (reach P i o n) = reach P i o (n+1) := by
  have mon (j) : reach P i o j ⊆ reach P i o (j+1) :=
    reach_mono i o (H.zero (hd hp)) (Nat.le_succ j)
  have step (j) := reach_has i o hp j
  have inner (j) : reach P i o j ⊆ residual i o X '' restrictInput P i (reach P i o j) →
      reach P i o (j+1) ⊆ residual i o X '' restrictInput P i (reach P i o j) := by
    rintro ih _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,eq⟩ := ih (hx (step j) (select i v) hv.2)
    have h := hd (restrict_has i hp (step j))
    refine ⟨v+w,?_,?_⟩
    · simpa only [zero_sub,sub_neg_eq_add] using H.diff h hv (H.diff h (H.zero h) hw)
    rw [map_add,eq,residual_eq,sub_add_cancel]
  have incl (j) : reach P i o j ⊆ residual i o X '' restrictInput P i (reach P i o j) := by
    induction j with
    | zero =>
      exact singleton_subset_iff.mpr ⟨0,H.zero (hd (restrict_has i hp (step 0))),
        (residual i o X).map_zero⟩
    | succ j ih => exact (inner j ih).trans (image_mono (restrict_mono i (mon j)))
  apply Subset.antisymm _ (inner n (incl n))
  rintro _ ⟨v,hv,rfl⟩
  rw [residual_eq]
  exact H.diff (hd (step (n+1))) ⟨v,hv,rfl⟩ (mon n (hx (step n) _ hv.2))

#print axioms reach_has
#print axioms reach_mono
#print axioms step_image

end Graviterra.ScalarChain
end
