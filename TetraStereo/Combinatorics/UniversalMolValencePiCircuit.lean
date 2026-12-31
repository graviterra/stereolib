import TetraStereo.Combinatorics.UniversalMolValencePi

/-!
# A guarded cyclic query and exact discrepancy from the old atom-only rule

The cycle must be supplied explicitly, including its order. The two
aromatic edges at a site must belong to this cycle. Its other bonds
can only be single-order substituent bonds outside the cycle. This
isolates an aromatic circuit, allowing e.g. a methyl substituent.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
open OneCenter HexagonStrip
open MolQuery (expanded)

variable (r : Profile) (m : RawMolecule)

def isolated (xs : List (Site m)) (i : Site m) : Bool :=
  degree (edges m) i == 2 && m.bonds.all fun e =>
    if e.kind == .aromatic then true
    else if e.source == i then e.kind.order == 1 && !(xs.map Fin.val).contains e.target
    else if e.target == i then e.kind.order == 1 && !(xs.map Fin.val).contains e.source
    else true

def circuit (xs : List (Site m)) : Bool :=
  decide (3 ≤ xs.length ∧ xs.Nodup) &&
    (xs.zip (xs.drop 1 ++ xs.take 1)).all (fun ij =>
      (edges m).any (fun e => e.connects ij.1 ij.2)) &&
    xs.all (isolated m xs) && xs.all (eligible r m)

def canonical (xs : List (Site m)) : ℕ :=
  (xs.map fun i => contribution (need r m i) (lone r m i)).sum

theorem localized_eq (xs : List (Site m)) {ds : List RawBond} {ls : Site m → ℕ}
    (a : Allocation r m ds ls) : localized m xs ds ls = canonical r m xs := by
  obtain ⟨_,⟨_,h⟩,rfl⟩ := (allocation_iff ..).mp a
  exact congrArg (fun f : Site m → ℕ => (xs.map f).sum)
    (funext fun i => congrArg (fun k => contribution k (lone r m i)) (h i))

/-- Require an actual global assignment before using any local counts. -/
def count? (xs : List (Site m)) : Option ℕ :=
  if circuit r m xs then
    match choices r m with
    | [] => none
    | _::_ => some (canonical r m xs)
  else none

theorem count_iff (xs : List (Site m)) (n : ℕ) :
    count? r m xs = some n ↔ circuit r m xs = true ∧
      ∃ ds ls, Allocation r m ds ls ∧ localized m xs ds ls = n := by
  have gives : (∃ ds ls, Allocation r m ds ls ∧ localized m xs ds ls = n) ↔
      (∃ ds, ds ∈ choices r m) ∧ canonical r m xs = n := by
    constructor
    · rintro ⟨ds,ls,a,rfl⟩
      exact ⟨⟨ds,(choices_iff ..).mpr ⟨ls,a⟩⟩,(localized_eq r m xs a).symm⟩
    rintro ⟨⟨ds,h⟩,rfl⟩
    obtain ⟨ls,a⟩ := (choices_iff ..).mp h
    exact ⟨_,_,a,localized_eq r m xs a⟩
  rw [count?,gives]
  cases hg : circuit r m xs <;> cases hc : choices r m <;> simp

def legacy (xs : List (Site m)) := AromaticCycle.piElectrons ⟨xs.map Fin.val⟩ m

private theorem fold (xs : List (Site m)) (s : ℕ) :
    (xs.map Fin.val).foldl (fun total idx => match m.atomAt? idx with
      | none => total
      | some a => total + a.piElectronContribution) s =
        s + (xs.map (fun i => (atom m i).piElectronContribution)).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    have h : m.atomAt? i.val = some (atom m i) := listGet?_eq_some_get _ _
    simp [h,ih,Nat.add_assoc]

theorem exact_bias (xs : List (Site m)) {n : ℕ} (h : count? r m xs = some n) :
    legacy m xs = n + (xs.filter (pyridinic m)).length := by
  obtain ⟨hc,ds,ls,a,rfl⟩ := (count_iff r m xs n).mp h
  have old : legacy m xs = (xs.map (fun i => (atom m i).piElectronContribution)).sum :=
    (fold m xs 0).trans (Nat.zero_add _)
  rw [old,localized]
  simp only [circuit,Bool.and_eq_true,List.all_eq_true] at hc
  have ok := hc.2
  clear old hc h
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have e := site_bias r m a (ok i (by simp))
    have tail := ih (fun j hj => ok j (by simp [hj]))
    cases hi : pyridinic m i <;> simp [e,hi,tail] <;> omega

/-- Exactly when the optional checker accepts in the guarded domain.
This describes a modular arithmetic test. It does not certify aromaticity. -/
theorem legacy_valid_iff (xs : List (Site m)) {n : ℕ} (h : count? r m xs = some n) :
    AromaticCycle.valid ⟨xs.map Fin.val⟩ m = true ↔
      (n + (xs.filter (pyridinic m)).length) % 4 = 2 := by
  have hc := ((count_iff r m xs n).mp h).1
  simp only [circuit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have length := hc.1.1.1.1
  have ok (i : Site m) (hi : i ∈ xs) :
      (match m.atomAt? i.val with
        | none => false
        | some a => openSMILESAromaticityModel.atomCanBeAromatic a) = true := by
    have e := hc.2 i hi
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at e
    have hget : m.atomAt? i.val = some (atom m i) := listGet?_eq_some_get _ _
    rcases e.2.2.2.2.2 with el|el|el|el <;>
      simp [hget,openSMILESAromaticityModel,el,Element.aromaticEligible]
  have count := exact_bias r m xs h
  unfold legacy at count
  simp only [AromaticCycle.valid,List.length_map,ge_iff_le,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_map,count,length,true_and]
  constructor
  · intro accepted
    simpa [openSMILESAromaticityModel] using accepted.2
  rintro h
  refine ⟨?_,by simpa [openSMILESAromaticityModel] using h⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ok i hi

theorem residue (xs : List (Site m)) {n : ℕ} (h : count? r m xs = some n) :
    (n % 4 = 2 → (AromaticCycle.valid ⟨xs.map Fin.val⟩ m = true ↔
      (xs.filter (pyridinic m)).length % 4 = 0)) ∧
    (n % 4 = 0 → (AromaticCycle.valid ⟨xs.map Fin.val⟩ m = true ↔
      (xs.filter (pyridinic m)).length % 4 = 2)) := by
  simp only [legacy_valid_iff r m xs h]
  omega

assert_kernel_only legacy_valid_iff
assert_kernel_only residue
assert_kernel_only localized_eq
assert_kernel_only count_iff
assert_kernel_only exact_bias
end TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
