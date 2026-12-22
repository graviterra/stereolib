import TetraStereo.Gaussian.ScalarNested
import TetraStereo.Gaussian.ScalarSeparation

/-!
# Graviterra — sharp variation for an arbitrary projected kernel

Any output map with a labeled graph is permitted as long as both
domains are stable. The error is bounded by the actual input rank,
not just the number of input coordinates. At each point choose the
larger of the two excess nullities. Nesting still permits this choice.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V I J K E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] [Fintype K] {P Q : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}
  {L : (I → V) → (K → V)} (T : Ranks H)

include T in
theorem mixed_budget (r : Residual H P A B) (t : Residual H Q A B)
    (le : Q ⊆ P) (s : Finset E) :
    (∑ a ∈ s, max (excess S A P a) (excess S A Q a)) ≤ S.G.d (B '' P) := by
  let X (a) := if excess S A P a ≤ excess S A Q a then Q else P
  have hx (a) : X a = P ∨ X a = Q := by unfold X; split <;> simp
  have he (a) : max (excess S A P a) (excess S A Q a) = excess S A (X a) a := by
    unfold X
    split
    · exact max_eq_right ‹_›
    exact max_eq_left (le_of_not_ge ‹_›)
  simp only [he]
  refine nested_budget T X ?_ s ?_ r.dom ?_ r.head
  · intro a
    rcases hx a with h|h <;> rw [h]
    · exact r
    exact t
  · intro a _ b _
    rcases hx a with h|h <;> rcases hx b with k|k <;> rw [h,k] <;> simp [le]
  intro a _
  rcases hx a with h|h <;> rw [h]
  exact le

def start (S : Space V κ) (A : E → (I → V) →+ (J → V))
    (P : Set (I → V)) (L : (I → V) → (K → V)) :=
  baseline S A P - baseline S A (part L P)

include T in
theorem sharp (r : Residual H P A B) (hL : H.alg.has (plot L))
    (t : Residual H (part L P) A B) (s : Finset E) :
    (∑ a ∈ s, |S.G.d (L '' part (A a) P) - start S A P L|) ≤ S.G.d (B '' P) := by
  refine le_trans ?_ (mixed_budget T r t (fun _ h => h.1) s)
  refine Finset.sum_le_sum fun a _ => ?_
  have h := nullity T hL (part_has (r.eqns a) r.dom)
  have e : part L (part (A a) P) = part (A a) (part L P) := by
    ext
    exact and_right_comm
  rw [e] at h
  have hp := excess_nonneg T r a
  have hq := excess_nonneg T t a
  have eq : S.G.d (L '' part (A a) P) - start S A P L =
      excess S A P a - excess S A (part L P) a := by
    unfold start excess
    linarith only [h]
  rw [eq,abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr
    ((le_max_right _ _).trans (le_add_of_nonneg_left hp)),
    (sub_le_self _ hq).trans (le_max_left _ _)⟩
variable {F : E → V →+ V} (f : Family H F)

include T f in
theorem sharp_family (i o : J → I) (hp : H.alg.has P) (hs : Stable F P)
    (hL : H.alg.has (plot L)) (hl : Stable F (part L P)) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.d (L '' part (residual i o (F a)) P) - g|) ≤
        S.G.d (select i '' P) :=
  ⟨_,sharp T (separated T f i o hp hs) hL
    (separated T f i o (part_has hL hp) hl)⟩

include T f in
theorem sharp_selection (i o : J → I) (k : K → I)
    (hp : H.alg.has P) (hs : Stable F P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.d (select k '' part (residual i o (F a)) P) - g|) ≤
        S.G.d (select i '' P) := by
  apply sharp_family T f i o hp hs (select_has H.alg k)
  intro a u hu
  refine ⟨hs a u hu.1,?_⟩
  funext j
  have e : u (k j) = 0 := congrFun hu.2 j
  exact (congrArg (F a) e).trans (F a).map_zero

include T f in
theorem sharp_projected (i o : J → I) (q : I) (hp : H.alg.has P) (hs : Stable F P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.r (read (seen P i o q (F a))) - g|) ≤ (Fintype.card J : ℝ) := by
  obtain ⟨g,hg⟩ := sharp_selection T f i o (fun _ : Unit => q) hp hs
  refine ⟨g,fun s => ?_⟩
  have e (a) : S.G.r (read (seen P i o q (F a))) =
      S.G.d (select (fun _ : Unit => q) '' part (residual i o (F a)) P) :=
    (T.one (image_has (select_has H.alg _) (part_has (res_has T f i o a) hp))).symm
  simp only [e]
  exact (hg s).trans (bound T (image_has (select_has H.alg i) hp))

#print axioms mixed_budget
#print axioms sharp
#print axioms sharp_family
#print axioms sharp_selection
#print axioms sharp_projected

end Graviterra.ScalarTable
end
