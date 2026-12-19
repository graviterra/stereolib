import TetraStereo.Combinatorics.UniversalMolValenceState
import TetraStereo.Combinatorics.UniversalMolValenceFast

/-!
# Exact sample and reconstruction of a full electronic fibre

An algebraic record represents one point, possibly in an infinite family.
Verify each electronic selection against that same record. The resulting
list describes all choices at that point, even if the sampler used only
one branch. The fast rational replay below does not need elimination over
the spatial coordinates.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

open Universal Universal.Choice

abbrev Record (n : ℕ) := Choice.Record (Coord (Fin n))
def names (n : ℕ) := coordinates (List.finRange n)
theorem full (n : ℕ) : ∀ i, i ∈ names n :=
  covers_coordinates _ List.mem_finRange

variable (m : RawMolecule) (j : Job m.atomCount)

/-- A moment-curve trial can satisfy uncalibrated embedded graphs.
It has no interpretation as an energy or length prediction. -/
def trial : MolQuery.Report m := fun i => (i.1.val : ℚ) ^ (i.2.val+1)

def solve : Bool :=
  let f := program m j
  f.check (trial m) || decideSat (names m.atomCount) f

def sample : Option (Record m.atomCount) := Fast.pick (names m.atomCount) (program m j) (trial m)

def validate (r : Record m.atomCount) : Bool := Fast.accept (names m.atomCount) (program m j) r

def fibre (r : Record m.atomCount) :=
  if Fast.accept (names m.atomCount) (base m j) r then
    (Lewis.choices j.shells m).filter fun ds =>
      Fast.accept (names m.atomCount) (j.observations.test ds (Lewis.lone j.shells m)) r
  else []

def replay (q : MolQuery.Report m) :=
  if (base m j).check q then
    (Lewis.choices j.shells m).filter fun ds =>
      (j.observations.test ds (Lewis.lone j.shells m)).check q
  else []

variable (ok : Supported m j) (exact : m.WrittenNeighborExact)
include ok exact

theorem solve_iff : solve m j = true ↔ ∃ p, Realized m j p := by
  simp only [solve,Bool.or_eq_true,Formula.check_iff,decideSat_iff _ _ (full _),
    sat_iff m j ok exact,program_iff m j ok exact]
  exact ⟨fun h => h.elim (fun t => ⟨_,t⟩) id,Or.inr⟩

theorem sample_none : sample m j = none ↔ ¬ ∃ p, Realized m j p := by
  rw [sample,Fast.pick_none (full _),sat_iff m j ok exact]

theorem validate_iff (r : Record m.atomCount) :
    validate m j r = true ↔
      r.map Prod.fst = names m.atomCount ∧ ∃ x, States r x ∧ Realized m j (decode x) := by
  simp only [validate,Fast.accept_eq (full _),verify_iff (full _),program_iff m j ok exact]

theorem fibre_iff {r : Record m.atomCount} (tags : r.map Prod.fst = names m.atomCount)
    {x} (hx : States r x) (ds : List RawBond) :
    ds ∈ fibre m j r ↔ ∃ ls z, State m j ds ls (decode x) z := by
  have pin (f : Test m.atomCount) : Fast.accept (names m.atomCount) f r = true ↔ f.Holds x := by
    rw [Fast.accept_eq (full _),verify_iff (full _)]
    constructor
    · rintro ⟨_,y,hy,fit⟩
      obtain rfl := hy.unique hx (by rw [tags]; exact full _)
      exact fit
    exact fun fit => ⟨tags,x,hx,fit⟩
  rw [fibre,← branch_iff m j ok exact,branch,Formula.Holds]
  split
  · next h => simp [pin,pin _ |>.mp h]
  next h => simp [mt (pin _).mpr h]

theorem replay_iff (q : MolQuery.Report m) (ds : List RawBond) :
    ds ∈ replay m j q ↔ ∃ ls z, State m j ds ls (decode fun i => ↑(q i)) z := by
  rw [← branch_iff m j ok exact ds (fun i => ↑(q i)),branch,Formula.Holds,
    ← Formula.check_iff,← Formula.check_iff,replay]
  split <;> simp_all

theorem replay_accepts (q : MolQuery.Report m) :
    replay m j q ≠ [] ↔ Realized m j (decode fun i => ↑(q i)) := by
  have a : (∃ ds, ds ∈ replay m j q) ↔ Realized m j (decode fun i => ↑(q i)) :=
    exists_congr (replay_iff m j ok exact q)
  rw [← a]
  cases replay m j q <;> simp

theorem reconstruction {r : Record m.atomCount} (pass : validate m j r = true) :
    ∃! x, States r x ∧ Realized m j (decode x) ∧
      (∀ ds, ds ∈ fibre m j r ↔ ∃ ls z, State m j ds ls (decode x) z) ∧
      ∀ i, IsAlgebraic ℚ (x i) ∧
        ∀ k, ∃ c, (i,c) ∈ r ∧ InBox (x i) (enclose c k) ∧ width (enclose c k) = 1/2^k := by
  have tags := ((validate_iff m j ok exact r).mp pass).1
  rw [validate,Fast.accept_eq (full _)] at pass
  obtain ⟨x,⟨hx,fit,prec⟩,_⟩ := verify_precision (full _) pass
  refine ⟨x,⟨hx,(program_iff m j ok exact x).mp fit,fibre_iff m j ok exact tags hx,prec⟩,?_⟩
  exact fun _ h => h.1.unique hx (by rw [tags]; exact full _)

omit ok exact in
theorem sample_verified {r : Record m.atomCount} (h : sample m j = some r) :
    validate m j r = true := by
  rw [validate,Fast.accept_eq (full _)]
  exact Fast.verified (full _) h

assert_kernel_only solve_iff
assert_kernel_only sample_none
assert_kernel_only validate_iff
assert_kernel_only fibre_iff
assert_kernel_only replay_iff
assert_kernel_only replay_accepts
assert_kernel_only reconstruction
assert_kernel_only sample_verified
end TetraStereo.Combinatorics.UniversalStereo.Valence
