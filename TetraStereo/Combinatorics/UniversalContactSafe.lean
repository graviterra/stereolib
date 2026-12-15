import TetraStereo.Combinatorics.UniversalContactCartesian

/-!
# Contacts and distinct sites can be tested separately for motion

For a fan with an interval screen on the tip distances, a path
satisfying both the screen and injectivity exists if and only if
the two requirements can be met by separate paths with the same
endpoints. This concerns labelled points. It places no exclusion
on the interiors of segments.

For compatible signs the path with no overshoot preserves the positive
tip separations. Otherwise a reversal on the injective path forces a
unique maximum. This prevents any tied pair from flattening, so every
point of the screened path is already injective.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip Set

variable {J E : Type} {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}
    {R : Set ((Fin 3 ⊕ J) → V)}

private theorem positive_sep (ip : Function.Injective p) {x y : J} (ne : x ≠ y) :
    0 < sepSq p x y := by
  have dif : p (.inr x) ≠ p (.inr y) := fun h => ne (Sum.inr.inj (ip h))
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr dif))

theorem Compatible.safe_join [Finite J] [Nonempty J] (same : Compatible p q)
    (hl : 0 < l) (hk : ∀ i, 0 < k i) (screen : IntervalScreen R)
    (hp : p ∈ System l L k R) (hq : q ∈ System l L k R)
    (ip : Function.Injective p) (iq : Function.Injective q) :
    JoinedIn {z | z ∈ System l L k R ∧ Function.Injective z} p q := by
  obtain ⟨γ,hγ⟩ := no_overshoot hl hk hp.1 hq.1 same
  refine ⟨γ,fun t => ⟨⟨(hγ t).1,screen p hp.2 q hq.2 _ (hγ t).2⟩,?_⟩⟩
  apply ((hγ t).1.injective_iff hl hk).mpr
  intro x y ne _ clash
  have pos : 0 < sepSq (γ t) x y :=
    (lt_min (positive_sep ip ne) (positive_sep iq ne)).trans_le ((hγ t).2 x y).1
  simp [sepSq,clash] at pos

/-- This direction holds for an arbitrary restriction R. Every point
in the given path is reachable in the bare model. Applying preservation
to that endpoint proves injectivity of the point itself. -/
theorem preserve_restricted [Nonempty J] (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (ip : Function.Injective p) (safe : NoTieFlat l L k)
    (inside : ∀ z ∈ R, Model l L k z) (path : JoinedIn R p q) :
    JoinedIn {z | z ∈ R ∧ Function.Injective z} p q := by
  obtain ⟨γ,hγ⟩ := path
  have drop : range γ ⊆ {z | Model l L k z} := by
    rintro _ ⟨t,rfl⟩
    exact inside _ (hγ t)
  letI : PathConnectedSpace (Set.Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
  have conn := isPathConnected_range γ.continuous
  have start : p ∈ range γ := ⟨0,γ.source⟩
  refine ⟨γ,fun t => ⟨hγ t,?_⟩⟩
  have reach := conn.joinedIn p start (γ t) (mem_range_self t)
  exact (preserve hl hk ip safe (reach.mono drop)).target_mem.2

theorem safe_motion [Finite J] [Nonempty J] (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (screen : IntervalScreen R) :
    JoinedIn {z | z ∈ System l L k R ∧ Function.Injective z} p q ↔
      JoinedIn (System l L k R) p q ∧
      JoinedIn {z | Model l L k z ∧ Function.Injective z} p q := by
  constructor
  · intro path
    exact ⟨path.mono (fun _ h => h.1),path.mono (fun _ h => ⟨h.1.1,h.2⟩)⟩
  rintro ⟨path,distinct⟩
  have ip := distinct.source_mem.2
  have iq := distinct.target_mem.2
  by_cases same : Compatible p q
  · exact same.safe_join hl hk screen path.source_mem path.target_mem ip iq
  unfold Compatible at same
  push Not at same
  obtain ⟨x,opp⟩ := same
  obtain ⟨z,⟨m,inj⟩,flat⟩ := Tree.must_zero distinct (cell x) opp
  have peak := (unique_flat m hl hk inj flat).2
  exact preserve_restricted hl hk ip (no_tie_unique hl hk peak) (fun _ h => h.1) path

namespace Data

noncomputable def safeRegion (D : Data J E) :=
  {z | z ∈ D.region ∧ Function.Injective z}

theorem safe_iff {D : Data J E} (h : D.Listed) (v : D.Valid) :
    JoinedIn D.safeRegion p q ↔ JoinedIn D.region p q ∧
      JoinedIn {z | Model D.l D.L D.K z ∧ Function.Injective z} p q := by
  letI := h.finite
  letI := h.inhabited
  exact safe_motion v.pos v.hK (contacts_screen _ _ _ _ _)

end Data

assert_kernel_only Compatible.safe_join
assert_kernel_only preserve_restricted
assert_kernel_only safe_motion
assert_kernel_only Data.safe_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
