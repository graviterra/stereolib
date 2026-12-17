import TetraStereo.Combinatorics.UniversalMolAdmitPlan

/-!
# Explicit electron and shell budgets on the hydrogen-expanded graph

A slot here counts a localized electron pair, a single nonbonding
electron, or an explicitly empty position. Each represented unit of
bond order consumes one slot and one assigned electron at each end.
This is formal-charge bookkeeping. Aromatic edges carry a base order
of one. A shared subset receives one additional unit, subject to at
most one increment at each site.

The default contract requests duets for H and octets elsewhere.
Exceptions are explicit data in expanded order. This family does not
supply a metal model or infer radical states from missing hydrogens.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

namespace Lewis

structure Budget where
  slots : ℕ
  vacant : ℕ := 0
  single : ℕ := 0
  deriving Repr, DecidableEq

abbrev Profile := Array (Option Budget)

def shell (r : Profile) (i : ℕ) (a : AtomSpec) : Budget :=
  (r[i]?.getD none).getD { slots := if a.element = .H then 1 else 4 }

def electrons : Element → Option ℕ
  | .H => some 1
  | .B => some 3
  | .C | .Si | .Ge | .Sn | .Pb => some 4
  | .N | .P | .As | .Sb | .Bi => some 5
  | .O | .S | .Se | .Te => some 6
  | .F | .Cl | .Br | .I => some 7
  | .Na | .wildcard => none

/-- Local electron and slot conservation with the bond demand split
into fixed order b and a shared aromatic increment k. -/
def Balance (z : ℕ) (q : ℤ) (s : Budget) (b k l : ℕ) : Prop :=
  (z : ℤ) - q = b + (k : ℤ) + 2 * l + s.single ∧
    b + k + l + s.single + s.vacant = s.slots

def pairs (z : ℕ) (q : ℤ) (s : Budget) : ℕ :=
  ((z : ℤ) - q + s.vacant - s.slots).toNat

def demand (z : ℕ) (q : ℤ) (s : Budget) (b : ℕ) : ℕ :=
  (2 * (s.slots : ℤ) - z + q - s.single - 2 * s.vacant - b).toNat

variable {z b k l : ℕ} {q : ℤ} {s : Budget}

theorem forced (h : Balance z q s b k l) :
    k = demand z q s b ∧ l = pairs z q s := by
  unfold Balance at h
  unfold demand pairs
  omega

/-- The residual checks are essential. Natural subtraction alone
would silently accept sites with negative lone-pair counts. -/
def fits (z : ℕ) (q : ℤ) (s : Budget) (b : ℕ) : Bool :=
  let k := demand z q s b
  let l := pairs z q s
  decide ((z : ℤ) - q = b + (k : ℤ) + 2 * l + s.single ∧
    b + k + l + s.single + s.vacant = s.slots ∧ k ≤ 1)

theorem fits_iff :
    fits z q s b = true ∧ k = demand z q s b ∧ l = pairs z q s ↔
      Balance z q s b k l ∧ k ≤ 1 := by
  simp only [fits,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,c,d⟩,rfl,rfl⟩
    exact ⟨⟨a,c⟩,d⟩
  rintro ⟨h,e⟩
  obtain ⟨rfl,rfl⟩ := forced h
  exact ⟨⟨h.1,h.2,e⟩,rfl,rfl⟩

assert_kernel_only forced
assert_kernel_only fits_iff
end Lewis
end TetraStereo.Combinatorics.UniversalStereo.Valence
