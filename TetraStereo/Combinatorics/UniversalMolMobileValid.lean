import TetraStereo.Combinatorics.UniversalMolMobileCycle

/-! # Admission of the whole cyclic family under the parser checks -/
namespace TetraStereo.Combinatorics.UniversalStereo.Mobile
open OneCenter

theorem chain_step (k : ℕ) : chain (k+1) = chain k ++ [single k (k+1)] := by
  simp [chain,List.range_succ]

def incident (i a : ℕ) (b : RawBond) :=
  if b.source == i || b.target == i then a + b.kind.order else a

theorem chain_count (i k t : ℕ) :
    (chain k).foldl (incident i) t =
    t + (if i < k then 1 else 0) + (if 0 < i ∧ i ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [chain]; omega
  | succ k ih =>
    rw [chain_step,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    simp only [incident,single,ParsedBondKind.order,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> omega

theorem degree (k i : ℕ) (h : i < k+2) :
    (cycle k).incidentBondOrderSum i = 2 := by
  change (chain (k+1)).foldl (incident i) (incident i 0 (single 0 (k+1))) = 2
  rw [chain_count]
  simp only [incident,single,ParsedBondKind.order,Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> omega

theorem lookup (n i : ℕ) (h : i < n) : listGet? (List.replicate n nh) i = some nh := by
  obtain ⟨a,ha⟩ := listGet?_exists_of_lt (List.replicate n nh) i (by simpa)
  have mem := listGet?_eq_some_implies_mem _ _ _ ha
  have : a = nh := by simpa [show n ≠ 0 by omega] using mem
  exact this ▸ ha

theorem valence (k : ℕ) : (cycle k).ValenceOK := by
  intro i a ha
  have h : i < k+2 := by simpa [cycle] using listGet?_eq_some_implies_lt _ _ _ ha
  have hn : (cycle k).atomAt? i = some nh := lookup _ _ h
  rw [hn] at ha
  cases ha
  refine ⟨3,by decide,?_⟩
  rw [RawMolecule.usedValenceAt,hn,degree k i h]
  decide

theorem provenance (k : ℕ) : (cycle k).parserIntroductionValid? = true := by
  have len : (cycle k).introductionPredecessors.length = (cycle k).atomCount := by
    simp [cycle,parents,RawMolecule.atomCount]
  simp only [RawMolecule.parserIntroductionValid?,RawMolecule.introductionPredecessorsValid?,
    len,decide_true,le_refl,Bool.true_and,List.all_eq_true,List.mem_range,count]
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    have le : i < k+1 := by omega
    have pred : (cycle k).introductionPredecessors[i+1]? = some (some i) := by
      simp [cycle,parents,le]
    have first : ((cycle k).writtenNeighbors (i+1)).head? = some i := by
      by_cases e : i = k
      · subst i; rw [w_last]; rfl
      rw [w_mid k i (by omega)]
      rfl
    have edge : single i (i+1) ∈ (cycle k).bonds := (edges k _).mpr (.inr ⟨i,by omega,rfl⟩)
    simp only [pred,first,List.any_eq_true,Bool.and_eq_true]
    exact ⟨⟨by simp,⟨_,edge,by simp [single]⟩⟩,by simp⟩

theorem masses (k : ℕ) : (cycle k).Rule2MassesKnown := by
  intro a h
  have : a = nh := by simpa [cycle] using h
  subst a
  have yes : (RawMolecule.rule2MassPico? nh.element nh.isotope?).isSome = true := by decide
  exact Option.isSome_iff_exists.mp yes

theorem certified (k : ℕ) (pos : 0 < k) :
    ∃ c, (normalizeRawMolecule (cycle k)).certify? = some c ∧
      c.result = normalizeRawMolecule (cycle k) := by
  have e : (normalizeRawMolecule (cycle k)).parsed = cycle k := stable k
  have a := (cycle k).admissible?_eq_true_iff.mpr (admissible k pos)
  have w := (cycle k).writtenNeighborExact?_eq_true_iff.mpr (exactRows k pos)
  have v := (cycle k).valenceOK?_eq_true_iff.mpr (valence k)
  have m := (cycle k).rule2MassesKnown?_eq_true_iff.mpr (masses k)
  have p := (Bool.and_eq_true _ _).mp (provenance k)
  unfold ChemistryNormalizationResult.certify?
  split_ifs <;> try solve | simp_all only [p.2,not_true_eq_false]
  exact ⟨_,rfl,rfl⟩

assert_kernel_only degree
assert_kernel_only valence
assert_kernel_only provenance
assert_kernel_only masses
assert_kernel_only certified
end TetraStereo.Combinatorics.UniversalStereo.Mobile
