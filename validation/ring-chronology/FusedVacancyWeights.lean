import TetraStereo.Engine.RingMancudePositions

/-! Finite alternatives for the one-vacancy carbon model of fused ring systems. -/
namespace FusedVacancyWeights
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine

abbrev Edge := Nat × Nat

/-- Choosing the partner of the first remaining vertex counts each perfect
matching once on distinct vertices with symmetric adjacency. -/
def matchings (adj : Nat → Nat → Bool) : Nat → List Nat → List (List Edge)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | f+1, a :: rest => (rest.filter (adj a)).flatMap fun b =>
      (matchings adj f (rest.erase b)).map ((a,b) :: ·)

theorem matches_iff (adj) (f : Nat) (vs : List Nat) (bound : vs.length ≤ f) :
    (∃ ds, ds ∈ matchings adj f vs) ↔ RingMancudePositions.Pairable adj vs := by
  induction f generalizing vs with
  | zero =>
    have : vs = [] := List.length_eq_zero_iff.mp (by omega)
    subst vs
    exact ⟨fun _ => .empty,fun _ => ⟨[],by simp [matchings]⟩⟩
  | succ f ih =>
    cases vs with
    | nil => exact ⟨fun _ => .empty,fun _ => ⟨[],by simp [matchings]⟩⟩
    | cons a rest =>
      have le (b : Nat) : (rest.erase b).length ≤ f := by
        have := List.length_erase_le (a := b) (l := rest)
        simp at bound
        omega
      constructor
      · rintro ⟨ds,mem⟩
        obtain ⟨b,inside,withPartner⟩ := List.mem_flatMap.mp mem
        obtain ⟨hb,e⟩ := List.mem_filter.mp inside
        obtain ⟨t,tail,_⟩ := List.mem_map.mp withPartner
        exact .pair hb e ((ih _ (le b)).mp ⟨t,tail⟩)
      · intro h
        cases h with
        | pair hb e tail =>
          obtain ⟨t, ht⟩ := (ih _ (le _)).mpr tail
          exact ⟨_, List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨hb,e⟩,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩

def census (edges : List Edge) (n : Nat) :=
  (List.range n).map fun v => matchings (containsUndirectedEdge edges) n ((List.range n).erase v)

/-- For carbon, every occupied placement contributes 6 and a vacant placement contributes 0. -/
def label (vacancyShare : ℚ) : ℚ := 6 * (1 - vacancyShare)

theorem label_gt_iff (a b : ℚ) : label a > label b ↔ a < b := by
  unfold label
  constructor <;> intro h <;> linarith

theorem labels_agree_iff (count eligible total : ℚ) (hk : 0 < eligible) (ht : 0 < total) :
    label (1/eligible) = label (count/total) ↔ total = eligible * count := by
  have inj (x y : ℚ) : label x = label y ↔ x = y := by
    unfold label
    constructor <;> intro h <;> linarith
  rw [inj,div_eq_div_iff (ne_of_gt hk) (ne_of_gt ht)]
  ring_nf

def perimeter (n : Nat) : List Edge := (List.range n).map fun i => (i,(i+1)%n)
def indenyl := perimeter 9 ++ [(0,4)]
def phenalenyl := perimeter 12 ++ [(12,0),(12,4),(12,8)]

theorem indenyl_counts : (census indenyl 9).map List.length = [1,2,1,2,1,1,1,1,1] := by decide +kernel

/-- Indenyl convention (c) preserves the benzene ring. In a written
matching all six of its vertices are paired internally exactly when
three of the selected edges lie inside that ring. -/
def retainedIndenylCounts : List Nat :=
  let benzene := [0,4,5,6,7,8]
  (census indenyl 9).map fun forms => forms.countP fun edges =>
    edges.countP (fun (a,b) => benzene.contains a && benzene.contains b) == 3

theorem retained_indenyl : retainedIndenylCounts = [0,2,0,2,0,0,0,0,0] := by decide +kernel

/-- Six peripheral atoms cannot carry the vacancy in any matching.
The central site occurs twice and each eligible perimeter site three times. -/
theorem phenalenyl_counts : (census phenalenyl 13).map List.length =
    [0,3,0,3,0,3,0,3,0,3,0,3,2] := by decide +kernel

/-- Under uniform feasible-site and uniform whole-form weighting, agreement
at every feasible vertex holds exactly when every deletion count is the mean.
Zero-count sites are occupied under either weighting. -/
theorem all_labels_agree_iff (counts : List Nat)
    (hk : 0 < ((counts.filter (· != 0)).length : ℚ)) (ht : 0 < (counts.sum : ℚ)) :
    (∀ c ∈ counts, label (if c = 0 then 0 else 1 / ((counts.filter (· != 0)).length : ℚ)) =
        label ((c : ℚ) / counts.sum)) ↔
    ∀ c ∈ counts, c ≠ 0 → counts.sum = (counts.filter (· != 0)).length * c := by
  constructor
  · intro h c hc pos
    have eq := h c hc
    rw [if_neg pos] at eq
    exact_mod_cast (labels_agree_iff _ _ _ hk ht).mp eq
  · intro h c hc
    by_cases pos : c = 0
    · simp [pos]
    · rw [if_neg pos, labels_agree_iff _ _ _ hk ht]
      exact_mod_cast h c hc pos

end FusedVacancyWeights
assert_kernel_only FusedVacancyWeights.matches_iff
assert_kernel_only FusedVacancyWeights.labels_agree_iff
assert_kernel_only FusedVacancyWeights.label_gt_iff
assert_kernel_only FusedVacancyWeights.all_labels_agree_iff
assert_kernel_only FusedVacancyWeights.indenyl_counts
assert_kernel_only FusedVacancyWeights.phenalenyl_counts
assert_kernel_only FusedVacancyWeights.retained_indenyl
