import TetraStereo.Combinatorics.ProjectedConnectivity

/-! # Separating every pair of lifts in every view

The base graph fixes a fibre of possible depths by absolute differences
from the original placement. An augmented graph supplies additional
measurements. We compare arbitrary members of the fibre with each other.

Record one anchor height as well as the signed base increments. The
unsigned incidence map with that anchor is injective, so pulling back
the signed image of a subspace cannot increase dimension. This preserves
the connectivity threshold even though the first lift in a comparison
may differ from the original depths.
-/

namespace TetraStereo.Combinatorics.ProjectedPairs

open Finset Module ProjectedTurns TwoColourSeparation ProjectedConnectivity

noncomputable section

variable {V : Type*} {d : ℕ} {X : V → Fin d → ℝ} {B H : V → V → Prop}
  {colour : V → V → Bool} {u w z : V → ℝ}

/-- Both candidate depths reproduce the base observations in the given
view. Their augmented readings agree with each other. -/
def AllPairs (B H : V → V → Prop) (X : V → Fin d → ℝ) : Prop :=
  ∀ v, v ≠ 0 → ∀ u w, SameDifferences B (depth X v) u →
    SameDifferences B (depth X v) w → SameDifferences H u w → ¬ Nontrivial u w

/-- With all signs true this is the ordinary incidence map together
with the value at the anchor a. -/
def record (B : V → V → Prop) (a : V) (sign : V → V → Bool) :
    (V → ℝ) →ₗ[ℝ] ℝ × ({e : V × V // B e.1 e.2} → ℝ) where
  toFun z := (z a, fun e =>
    if sign e.val.1 e.val.2 then delta z e.val.1 e.val.2 else -delta z e.val.1 e.val.2)
  map_add' u w := by
    apply Prod.ext
    · rfl
    · funext e
      cases h : sign e.val.1 e.val.2 <;> simp [h, delta] <;> ring
  map_smul' t u := by
    apply Prod.ext
    · rfl
    · funext e
      cases h : sign e.val.1 e.val.2 <;> simp [h, delta, mul_sub]

theorem record_injective (reach : ∀ i j, Relation.ReflTransGen B i j) (a : V) :
    Function.Injective (record B a (fun _ _ => true)) := by
  intro u w eq
  have start : u a = w a := congrArg Prod.fst eq
  funext j
  induction reach a j with
  | refl => exact start
  | @tail i j _ edge ih =>
    have step : delta u i j = delta w i j :=
      congrFun (congrArg Prod.snd eq) ⟨(i, j), edge⟩
    unfold delta at step
    linarith only [step, ih]

/-- Original depths whose records agree with signed records from S. -/
def pullback (B : V → V → Prop) (a : V) (sign : V → V → Bool)
    (S : Submodule ℝ (V → ℝ)) : Submodule ℝ (V → ℝ) :=
  (S.map (record B a sign)).comap (record B a (fun _ _ => true))

/-- Translate the candidate to agree at the anchor. The constant shift
belongs to every component sum, so this leaves the candidate in it. -/
theorem pullback_of_lift (a : V) (obs : SameDifferences B z u)
    (mem : u ∈ LinearMap.range (sumMap H colour)) :
    ∃ sign, z ∈ pullback B a sign (LinearMap.range (sumMap H colour)) := by
  classical
  let shift := fun _ : V => z a - u a
  have const : shift ∈ LinearMap.range (sumMap H colour) :=
    ⟨(fun _ => z a - u a, fun _ => 0), funext fun _ => add_zero _⟩
  let sign := fun i j => decide (delta u i j = delta z i j)
  refine ⟨sign, ?_⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.mem_map.mpr ⟨u + shift, (LinearMap.range _).add_mem mem const, ?_⟩
  apply Prod.ext
  · change u a + (z a - u a) = z a
    ring
  · funext e
    obtain ⟨⟨i, j⟩, edge⟩ := e
    have fixed : delta (u + shift) i j = delta u i j := by
      simp [delta, shift]
    change (if sign i j then delta (u + shift) i j else -delta (u + shift) i j) = delta z i j
    rw [fixed]
    by_cases keep : delta u i j = delta z i j
    · simp [sign, keep]
    · have rev := (sq_eq_sq_iff_eq_or_eq_neg.mp
        ((sq_eq_sq_iff_abs_eq_abs _ _).mpr (obs i j edge))).resolve_left keep
      simp only [sign, keep, decide_false, Bool.false_eq_true, if_false]
      rw [rev, neg_neg]

variable [Fintype V]

theorem pullback_dimension (reach : ∀ i j, Relation.ReflTransGen B i j)
    (a : V) (sign : V → V → Bool) (S : Submodule ℝ (V → ℝ)) :
    finrank ℝ (pullback B a sign S) ≤ finrank ℝ S := by
  let T := pullback B a sign S
  let A := record B a (fun _ _ => true)
  have sub : T.map A ≤ S.map (record B a sign) := Submodule.map_comap_le _ _
  calc
    finrank ℝ T = finrank ℝ (T.map A) :=
      (Submodule.equivMapOfInjective A (record_injective reach a) T).finrank_eq
    _ ≤ finrank ℝ (S.map (record B a sign)) := Submodule.finrank_mono sub
    _ ≤ finrank ℝ S := Submodule.finrank_map_le _ _

/-- Transversality to the finite family of signed pullbacks whose
codimension is at least d. These spaces depend only on the two graphs. -/
def PairTransverse (B H : V → V → Prop) (X : V → Fin d → ℝ) : Prop :=
  ∀ a sign colour,
    let T := pullback B a sign (LinearMap.range (sumMap H colour))
    d + finrank ℝ T ≤ Fintype.card V → ∀ v, depth X v ∈ T → v = 0

/-- The augmented connectivity threshold suffices even if neither
candidate is the original depth assignment. -/
theorem all_pairs_of_connectivity (reach : ∀ i j, Relation.ReflTransGen B i j)
    (extendsBase : ∀ i j, B i j → H i j) (trans : PairTransverse B H X)
    (conn : ∀ D side, Separates H D side → d < #D) : AllPairs B H X := by
  intro v hv u w base _ aug nt
  obtain ⟨colour, symm, r, b, mem⟩ := colouring_of_rival aug nt
  have reachH (i j) := Relation.ReflTransGen.mono extendsBase (reach i j)
  have count := (connectivity_threshold reachH d).mp conn colour symm r b
  have nonempty : Nonempty V := by
    by_contra none
    exact nt.1 ⟨0, fun i => (none ⟨i⟩).elim⟩
  obtain ⟨a⟩ := nonempty
  obtain ⟨sign, bad⟩ := pullback_of_lift a base mem
  have dim := sum_dimension reachH a colour
  have le := pullback_dimension reach a sign (LinearMap.range (sumMap H colour))
  exact hv (trans a sign colour (by omega) v bad)

omit [Fintype V] in
/-- The original depths are one admissible candidate in every view. -/
theorem all_views_of_all_pairs (extendsBase : ∀ i j, B i j → H i j)
    (pairs : AllPairs B H X) : AllViews H X := by
  intro v hv w aug
  exact pairs v hv _ w (fun _ _ _ => rfl) (fun i j e => aug i j (extendsBase i j e)) aug

theorem all_pairs_iff_connectivity (reach : ∀ i j, Relation.ReflTransGen B i j)
    (extendsBase : ∀ i j, B i j → H i j) (large : d + 2 ≤ Fintype.card V)
    (general : AffineGeneral X) (trans : PairTransverse B H X) :
    AllPairs B H X ↔ ∀ D side, Separates H D side → d < #D := by
  have reachH (i j) := Relation.ReflTransGen.mono extendsBase (reach i j)
  exact ⟨fun pairs => connectivity_of_all_views reachH large general
    (all_views_of_all_pairs extendsBase pairs), all_pairs_of_connectivity reach extendsBase trans⟩

/-- For incident Gram data the base is the graph square. Only the
additional pairs need a direct comparison between candidates. -/
theorem gram_pairs_iff_connectivity {adj extra : V → V → Prop}
    (reach : ∀ i j, Relation.ReflTransGen adj i j) (large : d + 2 ≤ Fintype.card V)
    (general : AffineGeneral X)
    (trans : PairTransverse (Square adj) (fun i j => Square adj i j ∨ extra i j) X)
    (x y : (Fin d → ℝ) → V → ℝ) :
    (∀ v, v ≠ 0 → ∀ u w, SameReadings adj (x v) (y v) (depth X v) u →
      SameReadings adj (x v) (y v) (depth X v) w → SameDifferences extra u w →
      ¬ Nontrivial u w) ↔
    ∀ D side, Separates (fun i j => Square adj i j ∨ extra i j) D side → d < #D := by
  have reachSq (i j) : Relation.ReflTransGen (Square adj) i j :=
    Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) (reach i j)
  rw [← all_pairs_iff_connectivity reachSq (fun _ _ e => Or.inl e) large general trans]
  simp only [same_iff_square, sq_eq_sq_iff_abs_eq_abs]
  constructor
  · intro h v hv u w hu hw aug
    exact h v hv u w hu hw (fun i j e => aug i j (.inr e))
  · intro pairs v hv u w hu hw added
    apply pairs v hv u w hu hw
    intro i j link
    rcases link with base | e
    · exact (hw i j base).trans (hu i j base).symm
    · exact added i j e

/-- The kernel consists of the depths agreeing with the anchor on S. -/
private def deviations (a : V) (S : Finset V) : (V → ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun u := fun i => u i - u a
  map_add' u w := by funext i; simp; ring
  map_smul' t u := by funext i; simp [mul_sub]

private theorem deviations_dimension {a : V} {S : Finset V} (ha : a ∉ S) :
    #S + finrank ℝ (LinearMap.ker (deviations a S)) = Fintype.card V := by
  classical
  have onto : Function.Surjective (deviations a S) := by
    intro f
    refine ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else 0, ?_⟩
    funext i
    simp [deviations, ha, i.property]
  have eq := (deviations a S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi,
    Fintype.card_coe, Module.finrank_pi] at eq
  exact eq

/-- One placement satisfies both position conditions for all pairs of
graphs at once. We avoid a finite family of pullbacks and a finite
family of subspaces specifying equal depths on a subset of vertices. -/
theorem exists_pair_placement (V : Type*) [Fintype V] (d : ℕ) :
    ∃ X : V → Fin d → ℝ, AffineGeneral X ∧ ∀ B H, PairTransverse B H X := by
  classical
  let Graph := V → V → Prop
  let Signs := V → V → Bool
  let I := (V × Finset V) ⊕ (Graph × Graph × V × Signs × Signs)
  let P : I → Submodule ℝ (V → ℝ) := Sum.elim
    (fun t => LinearMap.ker (deviations t.1 t.2))
    (fun ⟨B, H, a, sign, colour⟩ => pullback B a sign (LinearMap.range (sumMap H colour)))
  obtain ⟨X, avoid⟩ := simultaneous d P
  refine ⟨X, ?_, ?_⟩
  · intro v ne h S level
    by_contra! big
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #S by omega)
    have dim := deviations_dimension (notMem_erase a S)
    have size := card_erase_of_mem ha
    have bound : d + finrank ℝ (LinearMap.ker (deviations a (S.erase a))) ≤ Fintype.card V :=
      by omega
    apply ne
    apply avoid (.inl (a, S.erase a)) bound v
    apply LinearMap.mem_ker.mpr
    funext i
    exact sub_eq_zero.mpr ((level i (mem_erase.mp i.property).2).trans (level a ha).symm)
  · intro B H a sign colour
    exact avoid (.inr (B, H, a, sign, colour))

/-- Choose the placement before specifying either graph. Every connected
base graph and every augmentation then obey the same threshold. -/
theorem exists_universal_pairs (V : Type*) [Fintype V] (d : ℕ)
    (large : d + 2 ≤ Fintype.card V) :
    ∃ X : V → Fin d → ℝ, AffineGeneral X ∧
      ∀ B H : V → V → Prop, (∀ i j, Relation.ReflTransGen B i j) →
        (∀ i j, B i j → H i j) →
        (AllPairs B H X ↔ ∀ D side, Separates H D side → d < #D) := by
  obtain ⟨X, general, trans⟩ := exists_pair_placement V d
  exact ⟨X, general, fun B H reach aug =>
    all_pairs_iff_connectivity reach aug large general (trans B H)⟩

assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.record_injective
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.pullback_of_lift
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.pullback_dimension
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.all_pairs_of_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.all_views_of_all_pairs
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.all_pairs_iff_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.gram_pairs_iff_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.exists_pair_placement
assert_kernel_only TetraStereo.Combinatorics.ProjectedPairs.exists_universal_pairs

end

end TetraStereo.Combinatorics.ProjectedPairs
