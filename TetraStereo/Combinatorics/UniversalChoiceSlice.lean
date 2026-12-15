import TetraStereo.Combinatorics.UniversalCellAlgebraicRank
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-! # Exact one-coordinate projections and algebraic pins

A certificate lists coordinate names and real root codes. A name may
occur more than once. Every pin has to refer to the same real assignment.
Every coordinate name outside the target is eliminated before renaming.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}

abbrev Record (α : Type) := List (α × RootCode)

def States (r : Record α) (x : α → ℝ) := ∀ a ∈ r, Represents a.2 (x a.1)

def pin (i : α) (c : RootCode) := (decodeRoot c).rename fun _ => i

def bindings (r : Record α) : Formula α := Formula.all r fun a => pin a.1 a.2

theorem pin_iff (i : α) (c : RootCode) (x : α → ℝ) :
    (pin i c).Holds x ↔ Represents c (x i) := by
  rw [pin,Formula.holds_rename]
  exact decodeRoot_iff _ _

theorem bindings_iff (r : Record α) (x : α → ℝ) :
    (bindings r).Holds x ↔ States r x := by
  simp only [bindings,Formula.holds_all,pin_iff,States]

theorem States.unique {r : Record α} {x y : α → ℝ} (hx : States r x) (hy : States r y)
    (cover : ∀ i, i ∈ r.map Prod.fst) : x = y := by
  funext i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (cover i)
  exact (hx a ha).unique (hy a ha)

theorem States.algebraic {r : Record α} {x : α → ℝ} (hx : States r x)
    (cover : ∀ i, i ∈ r.map Prod.fst) (i : α) : IsAlgebraic ℚ (x i) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (cover i)
  exact (hx a ha).algebraic

variable [DecidableEq α]

def others (xs : List α) (i : α) := xs.filter (· != i)
def slice (xs : List α) (i : α) (f : Formula α) :=
  (project (others xs i) f).rename fun _ => ()

variable {xs : List α}

theorem slice_iff (full : ∀ i, i ∈ xs) (i : α) (f : Formula α) (t : ℝ) :
    (slice xs i f).Holds (fun _ => t) ↔ ∃ x, f.Holds x ∧ x i = t := by
  rw [slice,Formula.holds_rename,project_iff]
  simp only [others,List.mem_filter,full,true_and,bne_iff_ne,not_not,Function.comp_apply]
  exact ⟨fun ⟨x,e,h⟩ => ⟨x,h,e _ rfl⟩,fun ⟨x,h,e⟩ => ⟨x,by rintro j rfl; exact e,h⟩⟩

theorem slice_sat (full : ∀ i, i ∈ xs) (i : α) (f : Formula α) :
    (slice xs i f).Sat ↔ f.Sat := by
  constructor
  · rintro ⟨t,h⟩
    have e : t = fun _ => t () := by funext j; cases j; rfl
    rw [e] at h
    obtain ⟨x,hx,_⟩ := (slice_iff full i f _).mp h
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨_,(slice_iff full i f _).mpr ⟨x,hx,rfl⟩⟩

/-- Refuse missing names, invalid codes, disagreements between duplicate
pins, and coordinates that violate the supplied formula. -/
def verify (xs : List α) (f : Formula α) (r : Record α) :=
  decide (r.map Prod.fst = xs) && decideSat xs (f.and (bindings r))

theorem verify_iff (full : ∀ i, i ∈ xs) (f : Formula α) (r : Record α) :
    verify xs f r = true ↔ r.map Prod.fst = xs ∧ ∃ x, States r x ∧ f.Holds x := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,decideSat_iff xs _ full,
    Formula.Sat,Formula.Holds,bindings_iff]
  exact and_congr_right' (exists_congr fun _ => and_comm)

theorem verified {r : Record α} {f : Formula α} (full : ∀ i, i ∈ xs)
    (ok : verify xs f r = true) : (∃! x, States r x) ∧ ∀ x, States r x → f.Holds x := by
  obtain ⟨tags,x,hx,sat⟩ := (verify_iff full _ _).mp ok
  have unique := fun y h => States.unique (y := x) (x := y) h hx (by rwa [tags])
  exact ⟨⟨x,hx,unique⟩,fun y h => (unique y h).symm ▸ sat⟩

assert_kernel_only pin_iff
assert_kernel_only bindings_iff
assert_kernel_only States.unique
assert_kernel_only States.algebraic
assert_kernel_only slice_iff
assert_kernel_only slice_sat
assert_kernel_only verify_iff
assert_kernel_only verified
end TetraStereo.Combinatorics.Universal.Choice
