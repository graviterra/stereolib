import TetraStereo.Combinatorics.UniversalChoiceBuild
import TetraStereo.Combinatorics.UniversalChoiceLine
import TetraStereo.Combinatorics.UniversalChoiceBox

/-! # Total point extraction, independent replay and arbitrary precision -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}

theorem picks : Picks pickCode := by
  intro f h
  obtain ⟨x,hx,_⟩ := select_exists f h
  exact ⟨x,pickCode_spec f x hx,select_holds f x hx⟩

variable [DecidableEq α] {xs : List α} {r : Record α} {f : Formula α}

def extract (xs : List α) (f : Formula α) := produce pickCode xs f

theorem extract_none (full : ∀ i, i ∈ xs) (f : Formula α) :
    extract xs f = none ↔ ¬f.Sat := produce_none _ full f

theorem extract_verified (full : ∀ i, i ∈ xs) (h : extract xs f = some r) :
    verify xs f r = true := produce_verified picks full h

theorem extract_some (full : ∀ i, i ∈ xs) (h : extract xs f = some r) :
    r.map Prod.fst = xs ∧ ∃ x, States r x ∧ f.Holds x :=
  (verify_iff full f r).mp (extract_verified full h)

theorem extract_exact (full : ∀ i, i ∈ xs) (f : Formula α) :
    f.Sat ↔ ∃ r, extract xs f = some r ∧ (∃! x, States r x) ∧
      ∀ x, States r x → f.Holds x ∧ ∀ i, IsAlgebraic ℚ (x i) :=
  produce_exact picks full f

/-- The same point is enclosed at every precision, even when different
coordinates have different minimal polynomials or share a root. -/
theorem verify_precision (full : ∀ i, i ∈ xs) (h : verify xs f r = true) :
    ∃! x, States r x ∧ f.Holds x ∧ ∀ i, IsAlgebraic ℚ (x i) ∧
      ∀ k, ∃ c, (i,c) ∈ r ∧ InBox (x i) (enclose c k) ∧ width (enclose c k) = 1/2^k := by
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff full _ _).mp h
  have cov : ∀ i, i ∈ r.map Prod.fst := by rwa [tags]
  refine ⟨x,⟨hx,hf,fun i => ⟨hx.algebraic cov i,?_⟩⟩,fun y hy => States.unique hy.1 hx cov⟩
  intro k
  obtain ⟨⟨j,c⟩,mem,e⟩ := List.mem_map.mp (cov i)
  change j = i at e
  subst j
  obtain ⟨lo,hi,w⟩ := enclose_spec (hx _ mem) k
  exact ⟨c,mem,⟨lo,hi⟩,w⟩

assert_kernel_only picks
assert_kernel_only extract_none
assert_kernel_only extract_verified
assert_kernel_only extract_some
assert_kernel_only extract_exact
assert_kernel_only verify_precision
end TetraStereo.Combinatorics.Universal.Choice
