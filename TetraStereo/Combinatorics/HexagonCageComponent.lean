import TetraStereo.Combinatorics.HexagonCageAlgorithm
import TetraStereo.Combinatorics.HexagonCageMotion
import TetraStereo.Combinatorics.HexagonCageShell
import TetraStereo.Combinatorics.HexagonFrameComponent

/-!
# Decision and uniqueness on a connected covering component

The carbon graph and a complete vertex list are the only structural
inputs. No traversal or initial coordinates need to be supplied.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame HexagonHydrogen
open scoped InnerProductSpace

variable {I : Type} {G : I → I → Prop} {t : Plan I} {atoms : List I}
  {p q : I → V} {hands hands' : List (Hand I)} {H K : V → V → Prop}

private theorem carry_hydrogen (R : V ≃ₗᵢ[ℝ] V) (b : V)
    (e : ∀ i, R (p i) + b = q i) (u x : V) (h : Hydrogen p u x) :
    Hydrogen q (R u + b) (R x + b) := by
  obtain ⟨i,r,⟨⟨j,k,h⟩,ne⟩,rfl,rfl⟩ := h
  refine ⟨i,R r,⟨⟨j,k,?_⟩,?_⟩,e i,?_⟩
  · rw [← e i,← e j,← e k,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← map_sub,← map_sub]
    constructor <;> simp only [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]
    all_goals first | exact h.aa | exact h.bb | exact h.cc | exact h.ab | exact h.ac | exact h.bc
  · intro l he
    apply ne l
    apply R.injective
    rw [map_add]
    rw [← e l,← e i] at he
    exact add_right_cancel (show R (p l) + b = R (p i) + R r + b by rw [he]; abel)
  simp only [tip,map_add,map_smul]
  abel

theorem Completion.move (m : Model G hands p) (m' : Model G hands' q)
    (c : Cover G t) (hp : Completion G p H) (hq : Completion G q K)
    (R : V ≃ₗᵢ[ℝ] V) (b : V) (e : ∀ i, R (p i)+b = q i) (u x : V) :
    H u x ↔ K (R u + b) (R x + b) := by
  rw [hp.unique m c,hq.unique m' c]
  refine ⟨carry_hydrogen R b e u x,?_⟩
  intro h
  have inv : ∀ i, R.symm (q i) + (-R.symm b) = p i := by
    intro i
    simp [← e i]
  simpa using carry_hydrogen R.symm _ inv _ _ h

variable [Fintype I] [DecidableEq I] [DecidableRel G]

theorem run_component (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms)
    (c : Component G) (sat : Bool) :
    ∃ yes, run G atoms hands sat = some yes ∧ (yes = true ↔ Realizes G hands sat) := by
  cases e : run G atoms hands sat with
  | some b => exact ⟨b,rfl,run_correct hs e⟩
  | none =>
    obtain ⟨hg,no⟩ := (outside_iff hs all).mp e
    obtain ⟨t,h⟩ := findCover_component hs all hg c
    exact (no ⟨t,findCover_sound hs h⟩).elim

theorem run_carbon (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms)
    (c : Component G) :
    run G atoms hands false = some true ↔ ∃ p, Model G hands p := by
  obtain ⟨yes,h,k⟩ := run_component (hands := hands) hs all c false
  rw [h,Option.some.injEq,k]
  simp [Realizes]

theorem run_hydrogen (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms)
    (c : Component G) :
    run G atoms hands true = some true ↔
      ∃ p, Model G hands p ∧ ∃! H : V → V → Prop, Completion G p H := by
  obtain ⟨yes,h,k⟩ := run_component (hands := hands) hs all c true
  rw [h,Option.some.injEq,k]
  refine exists_congr (fun p => and_congr_right fun m => ?_)
  obtain ⟨t,ht⟩ := findCover_component hs all (m.girth hs) c
  simpa using capped_iff_completion m (findCover_sound hs ht)

/-- One congruence carries both the carbon labels and every cap with
its parent. We quantify over all points, including unoccupied sites. -/
theorem saturated_unique (c : Cover G t) (m : Model G hands p) (m' : Model G hands' q)
    (hp : Completion G p H) (hq : Completion G q K) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∃ b : V, (∀ i, R (p i) + b = q i) ∧
      ∀ u x, H u x ↔ K (R u + b) (R x + b) := by
  have h := hp.capped m
  have h' := hq.capped m'
  have hb : SameBoats t p q := fun r hr =>
    (c.forced_bits m h.graph (h.base m) r hr).symm.trans
      (c.forced_bits m' h'.graph (h'.base m') r hr)
  obtain ⟨R,b,e⟩ := (c.congruent_iff m m').mpr hb
  exact ⟨R,b,e,hp.move m m' c hq R b e⟩

assert_kernel_only Completion.move
assert_kernel_only run_component
assert_kernel_only run_carbon
assert_kernel_only run_hydrogen
assert_kernel_only saturated_unique
end TetraStereo.Combinatorics.HexagonCage
