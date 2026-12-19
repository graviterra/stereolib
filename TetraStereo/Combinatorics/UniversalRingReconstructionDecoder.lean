import TetraStereo.Combinatorics.UniversalRingReconstructionPair

/-!
# Recovering the entire action from ordered pair experiments

Form one matrix of response identifiers and preserve equality of its
off-diagonal entries. A search through ordinary permutations suffices.
No group, marking, distance, or geometry is an input to the decoder.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology

variable {I Y C : Type}

/-- The diagonal is never queried. Entries may be arbitrary opaque tokens. -/
def decodedSet (color : I → I → C) :=
  {g : Perm I | ∀ i j, i ≠ j → color (g i) (g j) = color i j}

def scan [DecidableEq I] [DecidableEq C] (sites : List I) (color : I → I → C) :
    List (Perm I) :=
  (allPerms sites).filter fun g =>
    sites.all fun i => sites.all fun j => i == j || color (g i) (g j) == color i j

theorem scan_iff [DecidableEq I] [DecidableEq C] (sites : List I) (full : ∀ i, i ∈ sites)
    (color : I → I → C) (g : Perm I) :
    g ∈ scan sites color ↔ g ∈ decodedSet color := by
  simp only [scan,List.mem_filter,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · exact fun e i j ne => (e.2 i (full i) j (full j)).resolve_left ne
  intro h
  refine ⟨mem_allPerms sites g (fun i w => (w (full i)).elim),fun i _ j _ => ?_⟩
  exact or_iff_not_imp_left.mpr (h i j)

noncomputable section
variable [DecidableEq I] [Fintype I] {m : Marking I} {read : Table I → Y}
    {p : I → V} {t : ℝ}

/-- The observations can be renamed arbitrarily. Only coincidence of readings
on the chosen ordered pairs matters. -/
def Reports (read : Table I → Y) (p : I → V) (t : ℝ) (color : I → I → C) :=
  ∀ i j k l, i ≠ j → k ≠ l →
    (color i j = color k l ↔ read (probe p t i j) = read (probe p t k l))

theorem decoder (hn : 3 ≤ Fintype.card I) (h : Faithful m read) (ok : Calibrated p t)
    {color : I → I → C} (data : Reports read p t color) :
    decodedSet color = (stabilizer m (table p) : Set (Perm I)) := by
  ext g
  have test (i j) (ne : i ≠ j) : color (g i) (g j) = color i j ↔
      ∃ k ∈ stabilizer m (table p), k i = g i ∧ k j = g j :=
    (data _ _ _ _ (g.injective.ne ne) ne).trans (pair_orbit h ok (g.injective.ne ne) ne)
  constructor
  · intro pass
    have witness (i j : I) : ∃ k ∈ stabilizer m (table p), k i = g i ∧ k j = g j := by
      by_cases ne : i ≠ j
      · exact (test i j ne).mp (pass i j ne)
      have eq := not_not.mp ne
      subst j
      have size : 1 < Fintype.card I := by omega
      letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp size
      obtain ⟨l,d⟩ := exists_ne i
      obtain ⟨k,hk,e,_⟩ := (test i l d.symm).mp (pass i l d.symm)
      exact ⟨k,hk,e,e⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      obtain ⟨k,hk,e,_⟩ := witness i i
      rw [← e]
      exact hk.1.1 i
    · intro i j
      obtain ⟨k,hk,e,f⟩ := witness i j
      rw [← e,← f]
      exact hk.1.2 i j
    · intro i j
      obtain ⟨k,hk,e,f⟩ := witness i j
      rw [← e,← f]
      exact hk.2 i j
  exact fun member i j ne => (test i j ne).mpr ⟨g,member,rfl,rfl⟩

theorem scan_spatial [DecidableEq C] (hn : 3 ≤ Fintype.card I)
    (h : Faithful m read) (ok : Calibrated p t)
    {color : I → I → C} (data : Reports read p t color)
    (sites : List I) (full : ∀ i, i ∈ sites) (g : Perm I) :
    g ∈ scan sites color ↔ Allowed m g ∧
      ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  rw [scan_iff sites full,decoder hn h ok data,← preserved_iff]
  rfl

/-- The available window can impose any open conditions. The chosen scale
can be checked geometrically, independently of the unknown response map. -/
theorem experiment (hn : 3 ≤ Fintype.card I) (inj : Function.Injective p)
    (h : Faithful m read) {U : Set (I → V)} (u : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Calibrated p t ∧ (∀ i j, fly p (velocity p i j) t ∈ U) ∧
      decodedSet (fun i j => read (probe p t i j)) =
        (stabilizer m (table p) : Set (Perm I)) := by
  filter_upwards [calibrate hn inj u] with t ht
  exact ⟨ht.1,ht.2,decoder hn h ht.1 (fun _ _ _ _ _ _ => Iff.rfl)⟩

/-- Only the germ of the equivalence of measurements is needed. Even their
output spaces can differ. -/
theorem germ_unique {Z : Type} {m' : Marking I} {s : Table I → Z}
    (hn : 3 ≤ Fintype.card I) (inj : Function.Injective p)
    (h : Faithful m read) (h' : Faithful m' s)
    {U : Set (I → V)} (u : U ∈ 𝓝 p)
    (germ : ∀ q ∈ U, ∀ r ∈ U, read (table q) = read (table r) ↔ s (table q) = s (table r)) :
    stabilizer m (table p) = stabilizer m' (table p) := by
  obtain ⟨t,ok,inside,e⟩ := (experiment hn inj h u).exists
  have same : Reports s p t (fun i j => read (probe p t i j)) :=
    fun i j k l _ _ => germ _ (inside i j) _ (inside k l)
  have equal := e.symm.trans (decoder hn h' ok same)
  exact SetLike.coe_injective equal

assert_kernel_only scan_iff
assert_kernel_only decoder
assert_kernel_only scan_spatial
assert_kernel_only experiment
assert_kernel_only germ_unique

end
end TetraStereo.Combinatorics.RingBoundary.Recover
