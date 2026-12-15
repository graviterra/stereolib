import TetraStereo.Combinatorics.UniversalHingeToleranceBiclique
import TetraStereo.Combinatorics.UniversalHingeFiveRigid
import Mathlib.Data.Fintype.EquivFin

/-!
# The five-colour cutoff is strict

Take two junctions in each of five classes and bridge all pairs from
different classes. Every transversal is a five-site extremizer at the
putative endpoint. Replacing one pole by its classmate leaves the three
rim sites and the other pole fixed. The replacement must be another pole,
giving three different sites equidistant to the entire rim. The equal-span
biclique obstruction rules this out.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonStrip Finset

abbrev Twin := Fin 5 × Bool

noncomputable def twins : List (Twin × Twin) :=
  ((univ : Finset (Twin × Twin)).filter fun e => e.1.1 < e.2.1).toList

theorem twins_mem (a b : Twin) : (a,b) ∈ twins ↔ a.1 < b.1 := by simp [twins]

theorem twins_proper : ∀ e ∈ twins, e.1.1 ≠ e.2.1 := by
  rintro ⟨a,b⟩ m
  exact ((twins_mem a b).mp m).ne

private theorem transversal {δ : ℚ} {p : Twin → V}
    (d : Linkage.Drawing (twins.map (tol δ)) p) (narrow : δ ≤ 20/57)
    (s : Fin 5 → Bool) :
    ∃ P : Finset (Fin 5), P.card = 2 ∧
      ∀ i j, i ≠ j → ‖p (i,s i)-p (j,s j)‖^2 =
        if i ∈ P ↔ j ∈ P then 12*(16/57) else 7*(16/57) := by
  have le : (δ:ℝ) ≤ ((20/57:ℚ):ℝ) := Rat.cast_le.mpr narrow
  push_cast at le
  have bound (i j : Fin 5) (lt : i < j) :
      7*(16/57) ≤ ‖p (i,s i)-p (j,s j)‖^2 ∧ ‖p (i,s i)-p (j,s j)‖^2 ≤ 12*(16/57) := by
    have m := (twins_mem (i,s i) (j,s j)).mpr lt
    have w := ((Linkage.drawing_iff _ _).mp d).2 (tol δ ((i,s i),(j,s j)))
      (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨_,_,a,b⟩ := (span_iff _ _ _).mp w
    constructor <;> linarith only [a,b,le]
  apply Five.rigid (t:=16/57) (by norm_num) (fun i => p (i,s i))
  intro i j ne
  rcases ne.lt_or_gt with a|a
  · exact bound i j a
  rw [norm_sub_rev]
  exact bound j i a

private theorem stable_poles {P Q : Finset (Fin 5)} (c : P.card = 2) (d : Q.card = 2)
    (b : Fin 5) (sep : ∀ k ∉ P, ¬ (b ∈ Q ↔ k ∈ Q)) : Q = P := by
  have hb : b ∈ Q := by
    by_contra n
    have sub : Pᶜ ⊆ Q := by
      intro k m
      by_contra t
      exact sep k (mem_compl.mp m) (iff_of_false n t)
    have h := card_le_card sub
    norm_num [card_compl,c,d] at h
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro k m
  by_contra t
  exact sep k t (iff_of_true hb m)

theorem twins_positive {δ : ℚ} {p : Twin → V}
    (d : Linkage.Drawing (twins.map (tol δ)) p) : 20/57 < δ := by
  by_contra! narrow
  obtain ⟨P,c,f⟩ := transversal d narrow (fun _ => false)
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp c
  have ha : a ∈ P := by simp [eq]
  have hb : b ∈ P := by simp [eq]
  let s (i : Fin 5) := decide (i = a)
  obtain ⟨Q,n,g⟩ := transversal d narrow s
  have dist (i : Fin 5) (hi : i ∈ P) (k : Fin 5) (hk : k ∉ P) :
      ‖p (i,false)-p (k,false)‖^2 = 7*(16/57) := by
    simpa [hi,hk] using f i k (fun e => hk (e ▸ hi))
  have qs : Q = P := by
    apply stable_poles c n b
    intro k hk same
    have ka : k ≠ a := fun e => hk (e ▸ ha)
    have h := g b k (fun e => hk (e ▸ hb))
    rw [if_pos same] at h
    simp only [s,ne.symm,ka,decide_false,dist b hb k hk] at h
    norm_num at h
  subst Q
  have extra (k : Fin 5) (hk : k ∉ P) :
      ‖p (a,true)-p (k,false)‖^2 = 7*(16/57) := by
    have ka : k ≠ a := fun e => hk (e ▸ ha)
    simpa [s,ka,ha,hk] using g a k ka.symm
  let poles : Fin 3 → Twin := ![(a,false),(b,false),(a,true)]
  have hp : Function.Injective poles := by
    intro i j m
    fin_cases i <;> fin_cases j <;> simp [poles,ne,ne.symm] at m ⊢
  have size : Pᶜ.card = 3 := by simp [card_compl,c]
  let rim := (Finset.equivFinOfCardEq size).symm
  let labels (j : Fin 3) : Twin := ((rim j).1,false)
  have hr : Function.Injective labels := by
    intro i j h
    exact rim.injective (Subtype.ext (congrArg Prod.fst h))
  have inj := d.1
  apply biclique_impossible (p ∘ poles) (p ∘ labels) (7*(16/57)) (inj.comp hp) (inj.comp hr)
  intro i j
  have out := mem_compl.mp (rim j).2
  fin_cases i
  · exact dist a ha _ out
  · exact dist b hb _ out
  exact extra _ out

theorem twins_iff (δ : ℚ) :
    (∃ p, Linkage.Drawing (twins.map (tol δ)) p) ↔ 20/57 < δ :=
  ⟨fun ⟨_,d⟩ => twins_positive d,five Prod.fst twins_proper⟩

theorem all_five_iff (δ : ℚ) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (E : List (I × I)) (c : I → Fin 5),
      (∀ e ∈ E, c e.1 ≠ c e.2) → ∃ p, Linkage.Drawing (E.map (tol δ)) p) ↔ 20/57 < δ :=
  ⟨fun all => (twins_iff δ).mp (all Twin twins Prod.fst twins_proper),
    fun wide _ _ _ _ colour ok => five colour ok wide⟩

assert_kernel_only twins_mem
assert_kernel_only twins_proper
assert_kernel_only twins_positive
assert_kernel_only twins_iff
assert_kernel_only all_five_iff
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance
