import TetraStereo.Replication.TangentGrid
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
Graviterra. Exact tradeoff between auxiliary count and the number of wrong
individual membership queries. The lower bound even drops disjointness.
-/
noncomputable section
namespace Replication.Tangent
open Finset

variable {k m : ℕ}

/-- All answers outside E have the prescribed truth values. -/
def exceptAt (B : Finset (Cell k m)) (Q : Finset (Pt k)) (E : Finset (Idx k)) : Prop :=
  ∀ u, legal m u → u ∉ E → (hit u (Q : Set (Pt k)) ↔ ∃ a ∈ B, u = level a)

def near (a : Cell k m) (u : Idx k) : Prop :=
  ∀ i, u i ≤ level a i + 1 ∧ level a i ≤ u i + 1

theorem near_unique {a b : Cell k m} {u : Idx k} (ha : near a u) (hb : near b u) : a = b := by
  funext i
  apply Fin.ext
  specialize ha i
  specialize hb i
  unfold level at ha hb
  omega

private theorem guard_up (a : Cell k m) (i : Fin k) :
    legal m (up (level a) i) ∧ near a (up (level a) i) ∧
      ∀ b : Cell k m, up (level a) i ≠ level b := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp only [up, Function.update_self]
      have := bounds a i
      omega
    · simpa [up, e] using valid a j
  · intro j
    by_cases e : j = i
    · subst j
      simp only [up, Function.update_self]
      omega
    · simp [up, e]
  · intro b he
    have hi := congrFun he i
    rw [up, Function.update_self] at hi
    unfold level at hi
    omega

private theorem guard_dn (a : Cell k m) (i : Fin k) :
    legal m (dn (level a) i) ∧ near a (dn (level a) i) ∧
      ∀ b : Cell k m, dn (level a) i ≠ level b := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp only [dn, Function.update_self]
      have := bounds a i
      omega
    · simpa [dn, e] using valid a j
  · intro j
    by_cases e : j = i
    · subst j
      simp only [dn, Function.update_self]
      omega
    · simp [dn, e]
  · intro b he
    have hi := congrFun he i
    rw [dn, Function.update_self] at hi
    unfold level at hi
    omega

def owned (a : Cell k m) (x : Pt k ⊕ Idx k) : Prop :=
  Sum.elim (peak (level a)) (near a) x

theorem error_bound {B : Finset (Cell k m)} {Q : Finset (Pt k)} {E : Finset (Idx k)}
    (h : exceptAt B Q E) : B.card ≤ Q.card + E.card := by
  classical
  have token (a : B) :
      ∃ x : Q ⊕ E, owned a.val (Sum.map Subtype.val Subtype.val x) := by
    by_cases bad : ∃ u ∈ E, near a.val u
    · obtain ⟨u,hu,hnear⟩ := bad
      exact ⟨.inr ⟨u,hu⟩,hnear⟩
    have clean (u : Idx k) (n : near a.val u) : u ∉ E := fun hm => bad ⟨u,hm,n⟩
    have ok : hit (level a.val) (Q : Set (Pt k)) :=
      (h _ (valid _) (clean _ (fun i => by omega))).mpr ⟨a.val,a.property,rfl⟩
    have absent (u : Idx k) (hh : legal m u ∧ near a.val u ∧
        ∀ b : Cell k m, u ≠ level b) : ¬ hit u (Q : Set (Pt k)) := by
      intro yes
      obtain ⟨b,_,eq⟩ := (h u hh.1 (clean _ hh.2.1)).mp yes
      exact hh.2.2 b eq
    obtain ⟨q,hq,hp⟩ := isolated (fun i => (bounds a.val i).1) ok
      (fun i => absent _ (guard_up a.val i)) (fun i => absent _ (guard_dn a.val i))
    exact ⟨.inl ⟨q,hq⟩,hp⟩
  choose f hf using token
  have inj : Function.Injective f := by
    intro a b eq
    have ha := hf a
    rw [eq] at ha
    have hb := hf b
    apply Subtype.ext
    generalize f b = t at ha hb
    cases t with
    | inl q => exact level_injective (peak_unique ha hb)
    | inr u => exact near_unique ha hb
  simpa using Fintype.card_le_of_injective f inj

/-- A separated optimal solution still attains the cost when errors are allowed. -/
theorem error_cost (hk : 0 < k) (B : Finset (Cell k m)) (s : ℕ) :
    IsLeast {r : ℕ | ∃ Q : Finset (Pt k), Q.card = r ∧
      Disjoint (convexHull ℝ (labels k m : Set (Pt k))) (convexHull ℝ (Q : Set (Pt k))) ∧
      ∃ E : Finset (Idx k), E.card ≤ s ∧ exceptAt B Q E} (B.card - s) := by
  classical
  constructor
  · obtain ⟨C, hsub, hc⟩ := exists_subset_card_eq (Nat.sub_le B.card s)
    let E := (B \ C).image level
    have he : E.card ≤ s := by
      have eq := card_sdiff_add_card_eq_card hsub
      exact card_image_le.trans (by omega)
    refine ⟨supplied C, (supplied_card C).trans hc, hulls_disjoint hk C, E, he, ?_⟩
    intro u hu hn
    rw [supplied_hit C u hu]
    constructor
    · rintro ⟨a,ha,hua⟩
      exact ⟨a, hsub ha, hua⟩
    · rintro ⟨a,ha,rfl⟩
      refine ⟨a, ?_, rfl⟩
      by_contra hna
      exact hn (mem_image.mpr ⟨a, mem_sdiff.mpr ⟨ha,hna⟩,rfl⟩)
  · rintro r ⟨Q, rfl, _, E, hE, he⟩
    have h := error_bound he
    omega

def shell (k m : ℕ) (Q : Finset (Pt k)) (A : Set (Pt k)) :=
  (labels k m : Set (Pt k)) ∩ convexHull ℝ (A ∪ (Q : Set (Pt k)))

theorem same_tests {B : Finset (Cell k m)} {Q : Finset (Pt k)}
    (h : ∀ A ⊆ (labels k m : Set (Pt k)), shell k m Q A = shell k m (supplied B) A) :
    exceptAt B Q ∅ := by
  intro u hu _
  have he := Set.ext_iff.mp (h (basis u) (basis_subset hu)) (target u)
  have hm : target u ∈ (labels k m : Set (Pt k)) := target_mem hu
  simp only [shell, Set.mem_inter_iff, hm, true_and] at he
  exact he.trans (supplied_hit B u hu)

/-- Moving any auxiliary points, without a separation requirement, cannot improve B.card. -/
theorem full_cost (hk : 0 < k) (B : Finset (Cell k m)) :
    IsLeast {r : ℕ | ∃ Q : Finset (Pt k), Q.card = r ∧
      Disjoint (labels k m : Set (Pt k)) (convexHull ℝ (Q : Set (Pt k))) ∧
      ∀ A ⊆ (labels k m : Set (Pt k)), shell k m Q A = shell k m (supplied B) A} B.card := by
  constructor
  · exact ⟨supplied B, supplied_card B, (hulls_disjoint hk B).mono_left
      (subset_convexHull ℝ _), fun _ _ => rfl⟩
  · rintro r ⟨Q,rfl,_,hh⟩
    simpa using error_bound (same_tests hh)

theorem shell_injective :
    Function.Injective (fun B : Finset (Cell k m) => shell k m (supplied B)) := by
  intro B C h
  have hc := same_tests (B := C) (Q := supplied B) (fun A _ => congrFun h A)
  ext a
  have he := (supplied_hit B _ (valid a)).symm.trans
    (hc _ (valid a) (notMem_empty _))
  simp only [level_injective.eq_iff, ← exists_prop] at he
  simpa using he

theorem family_size (k m : ℕ) :
    (Set.range (fun B : Finset (Cell k m) => shell k m (supplied B))).ncard =
      2 ^ (m ^ k) := by
  rw [Set.ncard_range_of_injective shell_injective]
  simp [Cell, Fintype.card_finset]

#print axioms near_unique
#print axioms error_bound
#print axioms error_cost
#print axioms same_tests
#print axioms full_cost
#print axioms shell_injective
#print axioms family_size

end Replication.Tangent
