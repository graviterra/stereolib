import TetraStereo.Combinatorics.UniversalMolValenceLewis

/-!
# The shared bond constraint

On a normalized, hydrogen-materialized molecule every marked aromatic
edge can be promoted once. The same selected edge contributes at both
ends. Selection is a sublist in source order, without new atom ids.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

namespace Lewis

variable (r : Profile) (m : RawMolecule)

def edges := m.bonds.filter fun e => e.kind == .aromatic

def degree (ds : List RawBond) (i : ℕ) : ℕ :=
  (ds.filter fun e => e.source == i || e.target == i).length

abbrev Site (m : RawMolecule) := Fin m.atomCount

def atom (i : Site m) := m.atoms.get i

def config (i : Site m) := shell r i (atom m i)

def core (i : Site m) := m.incidentBondOrderSum i

def lone (i : Site m) :=
  let a := atom m i
  pairs ((electrons a.element).getD 0) a.charge (config r m i)

def need (i : Site m) :=
  let a := atom m i
  demand ((electrons a.element).getD 0) a.charge (config r m i) (core m i)

/-- Declared main-group domain. Electronic capacities beyond the default
require a separate explicit budget at the site. A nonaromatic neutral
nitrogen with two real neighbours gets a closed shell in this model.
A marked pyramidal site must actually have its one lone pair. -/
def roles (a : AtomSpec) (s : Budget) (n l : ℕ) : Bool :=
  let shellOK := match a.element with
    | .H => s.slots == 1
    | .B | .C | .N | .O | .F => s.slots == 4
    | _ => s.slots == 4 || s.slots == 5 || s.slots == 6
  shellOK &&
    (!a.tetrahedral?.isSome || (n + l == 4 && s.single == 0 && s.vacant == 0)) &&
    (!(a.element == .N && a.charge == 0 && !a.aromatic && n == 2) ||
      (l == 1 && s.single == 0 && s.vacant == 0))

def SiteOK (i : Site m) (k l : ℕ) : Prop :=
  let a := atom m i
  let s := config r m i
  (∃ z, electrons a.element = some z ∧ Balance z a.charge s (core m i) k l) ∧
    k ≤ 1 ∧ roles a s (m.writtenNeighbors i).length l = true

def localOK (i : Site m) : Bool :=
  let a := atom m i
  let s := config r m i
  (electrons a.element).any (fun z => fits z a.charge s (core m i)) &&
    roles a s (m.writtenNeighbors i).length (lone r m i)

theorem site_iff (i : Site m) (k l : ℕ) :
    SiteOK r m i k l ↔ localOK r m i = true ∧ k = need r m i ∧ l = lone r m i := by
  unfold SiteOK localOK need lone
  dsimp only
  cases h : electrons (atom m i).element with
  | none => simp
  | some z =>
    simp only [Option.some.injEq,exists_eq_left',Option.any_some,Option.getD_some,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b,c⟩
      obtain ⟨x,y,w⟩ := fits_iff.mpr ⟨a,b⟩
      rw [w] at c
      exact ⟨⟨x,c⟩,y,w⟩
    rintro ⟨⟨a,b⟩,c,d⟩
    obtain ⟨e,f⟩ := fits_iff.mp ⟨a,c,d⟩
    exact ⟨e,f,d.symm ▸ b⟩

/-- Explicit discrete electronic states before projection. -/
def Allocation (ds : List RawBond) (ls : Site m → ℕ) : Prop :=
  ds.Sublist (edges m) ∧ ∀ i, SiteOK r m i (degree ds i) (ls i)

def Local := ∀ i, localOK r m i = true

def Matching (ds : List RawBond) :=
  ds.Sublist (edges m) ∧ ∀ i : Site m, degree ds i = need r m i

theorem allocation_iff (ds : List RawBond) (ls : Site m → ℕ) :
    Allocation r m ds ls ↔ Local r m ∧ Matching r m ds ∧ ls = lone r m := by
  simp only [Allocation,Local,Matching,site_iff,funext_iff]
  grind

theorem rigidity {ds es : List RawBond} {ls ks : Site m → ℕ}
    (a : Allocation r m ds ls) (b : Allocation r m es ks) :
    ls = ks ∧ ∀ i : Site m, degree ds i = degree es i := by
  obtain ⟨_,⟨_,h⟩,rfl⟩ := (allocation_iff ..).mp a
  obtain ⟨_,⟨_,g⟩,rfl⟩ := (allocation_iff ..).mp b
  exact ⟨rfl,fun i => (h i).trans (g i).symm⟩

assert_kernel_only site_iff
assert_kernel_only allocation_iff
assert_kernel_only rigidity

end Lewis
end TetraStereo.Combinatorics.UniversalStereo.Valence
