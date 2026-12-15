import TetraStereo.Combinatorics.UniversalBinaryLoad

/-!
# A finite bank of interval loaders

The list of keys fixes the wiring. Each key takes one channel of the
input row at every position. Its five pins feed the projected formula.
Variables for coordinates and absent keys are wired to padded zero.
Equalities between static labels in this routing are compile-time
operations. There is no comparison on input bits in the router.

The raw interface expects a bit for each key in each row. In the
canonical encoding it marks the requested key. If the public list
repeats a key, that channel is repeated with the same bit and its
additional loader is included in the count.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo UniversalCarbon

variable {I : Type} [DecidableEq I]

namespace Load

/-- The source can supply wires at no cost, or a decoder circuit. -/
def route (B : ℕ) (source : Constraint I → Meter (List Row)) :
    List (Constraint I) → Meter (Constraint I → Port → Fraction)
  | [] => ⟨fun _ _ => literal B 0, 0⟩
  | k :: ks =>
    let rs := source k
    let u := load B rs.out
    let v := route B source ks
    ⟨fun j => if j = k then u.out else v.out j, rs.steps + u.steps + v.steps⟩

def engine (B : ℕ) (ks : List (Constraint I)) (source : Constraint I → Meter (List Row)) :
    Meter (Name I → Fraction) :=
  let z := route B source ks
  ⟨Sum.elim (fun _ => literal B 0) (fun p => z.out p.1 p.2), z.steps⟩

theorem route_spec (ks cs : List (Constraint I)) {B price : ℕ} (h : InputWidth B cs)
    (source : Constraint I → Meter (List Row))
    (ok : ∀ k ∈ ks, (source k).out = cs.map (row B k) ∧ (source k).steps = price) :
    (∀ k p, (route B source ks).out k p =
      if k ∈ ks then literal B (entry (buckets cs k) p) else literal B 0) ∧
    (route B source ks).steps = ks.length * (price + loadCost B cs.length) := by
  induction ks with
  | nil => simp [route]
  | cons k ks ih =>
    obtain ⟨out, steps⟩ := ih (fun j m => ok j (List.mem_cons_of_mem k m))
    obtain ⟨a, b⟩ := ok k (by simp)
    obtain ⟨read, cost⟩ := load_spec cs k h
    constructor
    · intro j p
      by_cases e : j = k
      · subst j
        simpa only [route, a, List.mem_cons, true_or, if_true, literal] using read p
      simp only [route, e, if_false, out, List.mem_cons, false_or]
    · simp only [route, a, b, cost, steps, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _

theorem engine_spec (ks cs : List (Constraint I)) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B price : ℕ} (h : InputWidth B cs) (source : Constraint I → Meter (List Row))
    (ok : ∀ k ∈ ks, (source k).out = cs.map (row B k) ∧ (source k).steps = price) :
    (engine B ks source).out = (fun i => (Fraction.encode (pins cs i)).pad B) ∧
    (engine B ks source).steps = ks.length * (price + loadCost B cs.length) := by
  obtain ⟨out, steps⟩ := route_spec ks cs h source ok
  refine ⟨?_, steps⟩
  funext i
  rcases i with i | ⟨k,p⟩
  · rfl
  change (route B source ks).out k p = literal B (entry (buckets cs k) p)
  rw [out]
  split
  · rfl
  next off =>
    have empty : buckets cs k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b m
      obtain ⟨c, hc, eq, _⟩ := (buckets_mem _ _ _).mp m
      exact off (eq ▸ cover c hc)
    rw [empty]
    have zero : entry [] p = 0 := by
      cases p with
      | active => rfl
      | mode u | value u => cases u <;> rfl
    rw [zero]

end Load

/-- One physical channel per static key at each input row. -/
def bankRaw (B : ℕ) (ks : List (Constraint I)) (rs : List (Constraint I → Load.Row)) :=
  Load.engine B ks (fun k => ⟨rs.map (fun r => r k), 0⟩)

/-- Canonical assignment of the one-hot channels and raw endpoint fields. -/
def bank (B : ℕ) (ks cs : List (Constraint I)) : Meter (Name I → Fraction) :=
  bankRaw B ks (cs.map (fun c k => row B k c))

theorem bank_spec (ks cs : List (Constraint I)) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B : ℕ} (h : InputWidth B cs) :
    (bank B ks cs).out = (fun i => (Fraction.encode (pins cs i)).pad B) ∧
    (bank B ks cs).steps = ks.length * loadCost B cs.length := by
  unfold bank bankRaw
  rw [← Nat.zero_add (loadCost B cs.length)]
  apply Load.engine_spec ks cs cover h
  intro k _
  simp only [List.map_map, Function.comp_def, and_true]

assert_kernel_only Load.route_spec
assert_kernel_only Load.engine_spec
assert_kernel_only bank_spec
end TetraStereo.Combinatorics.Universal.Binary
