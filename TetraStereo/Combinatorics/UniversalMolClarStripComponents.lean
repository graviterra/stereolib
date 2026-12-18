import TetraStereo.Combinatorics.UniversalMolClarStripSites

/-! # Connected components of the active union

These definitions take only the set of supported matchings.
The connectedness relation is the equivalence closure of the
bonds, oriented from right to left for the generating relation.
An alternating perimeter connects every site of a straight chain.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual Relation
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I} {A : Finset (Perm I)}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)} {T : Finset (Sites I)}
  {v : Sites I}

def unionEdge (A : Finset (Perm I)) (v w : Sites I) :=
  ∃ Q ∈ A, ∃ r, v = .inr r ∧ w = .inl (Q r)

theorem Used.same {e : Edge E} (u : Used A e)
    (c : ∀ Q ∈ A, internal Q T) : Sum.inl (L e) ∈ T ↔ Sum.inr (R e) ∈ T := by
  obtain ⟨Q,m,k⟩ := u
  rw [← k]
  exact c Q m _

variable [Fintype I]

def cluster (A : Finset (Perm I)) (v : Sites I) :=
  univ.filter fun w => EqvGen (unionEdge A) v w

theorem cluster_self (A : Finset (Perm I)) (v : Sites I) : v ∈ cluster A v :=
  mem_filter.mpr ⟨mem_univ _,.refl _⟩

theorem cluster_closed (A : Finset (Perm I)) (v : Sites I) :
    ∀ Q ∈ A, internal Q (cluster A v) := by
  intro Q m r
  have edge : EqvGen (unionEdge A) (.inr r) (.inl (Q r)) :=
    .rel _ _ ⟨Q,m,r,rfl,rfl⟩
  simp only [cluster,mem_filter,mem_univ,true_and]
  exact ⟨fun h => .trans _ _ _ h (.symm _ _ edge), fun h => .trans _ _ _ h edge⟩

theorem cluster_sub (c : ∀ Q ∈ A, internal Q T) (hv : v ∈ T) :
    cluster A v ⊆ T := by
  intro w hw
  have e := (mem_filter.mp hw).2
  have h : v ∈ T ↔ w ∈ T := by
    clear hv hw
    induction e with
    | rel v w k =>
      obtain ⟨Q,m,r,rfl,rfl⟩ := k
      exact (c Q m r).symm
    | refl => exact Iff.rfl
    | symm _ _ _ k => exact k.symm
    | trans _ _ _ _ _ k j => exact k.trans j
  exact h.mp hv

theorem cluster_pair (base : P ∈ A) {r : I} (fixed : ∀ Q ∈ A, Q r = P r) :
    cluster A (.inr r) = {.inr r,.inl (P r)} := by
  have ok : ∀ Q ∈ A, internal Q ({.inr r,.inl (P r)} : Finset (Sites I)) := by
    intro Q m s
    simp [← fixed Q m]
  have mem := cluster_self A (.inr r)
  exact Subset.antisymm (cluster_sub ok (by simp)) (insert_subset mem
    (singleton_subset_iff.mpr ((cluster_closed _ _ _ base r).mpr mem)))

theorem Region.unified (H : Region a P Q S) (G : Solid a B) (seg : Segment S)
    (wall : ∀ e, Wall (net a B) S e → Used A e)
    (c : ∀ W ∈ A, internal W T) (v : Sites I) (hv : v ∈ sites a S) (m : v ∈ T) :
    sites a S ⊆ T := by
  let p (r) := Sum.inr r ∈ T
  have one (r) (n : Moves P Q r) : Sum.inl (P r) ∈ T ↔ p r :=
    (wall _ (.inl (H.start n))).same c
  have two (r) (n : Moves P Q r) : Sum.inl (Q r) ∈ T ↔ p r :=
    (wall _ (.inr (H.stop n))).same c
  have sync (r) (n : Moves P Q r) : p (step P Q r) ↔ p r := by
    rw [← one _ ((step_moves ..).mpr n),follow]
    exact two _ n
  rw [H.sites_eq G seg] at hv ⊢
  obtain ⟨r,hr,k⟩ : ∃ r, Moves P Q r ∧ p r := by
    cases v with
    | inr s => exact ⟨s,(in_block ..).mp hv,m⟩
    | inl l =>
      have h := (in_left ..).mp hv
      exact ⟨_,h,(one _ h).mp (by rw [P.apply_symm_apply];exact m)⟩
  rintro (l|s) hs
  · have h := (in_left ..).mp hs
    have g := (one _ h).mpr ((H.one.sync p sync _ _ hr h).mp k)
    rwa [P.apply_symm_apply] at g
  exact (H.one.sync p sync _ _ hr ((in_block ..).mp hs)).mp k

theorem Region.cluster (H : Region a P Q S) (G : Solid a B) (seg : Segment S)
    (wall : ∀ e, Wall (net a B) S e → Used A e)
    (closed : ∀ W ∈ A, internal W (sites a S)) (v : Sites I) (hv : v ∈ sites a S) :
    Strip.cluster A v = sites a S :=
  Subset.antisymm (cluster_sub closed hv)
    (H.unified G seg wall (cluster_closed A v) v hv (cluster_self A v))

assert_kernel_only cluster_pair
assert_kernel_only Region.cluster
end
end TetraStereo.Clar.Hex.Strip
