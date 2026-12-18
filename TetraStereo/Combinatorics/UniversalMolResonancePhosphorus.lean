import TetraStereo.Combinatorics.UniversalMolValenceSpinSource

/-!
# A tetrahedron of directly bonded spin-½ nuclei

The empirical inputs are the P₄ connectivity and I = ½ for ³¹P.
The parser certifies what the labelled input contains. Coupling the
nuclear spins does not reassign any valence electrons.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Tetrahedron
open OneCenter MolQuery

def source := "[31P]12[31P]3[31P]1[31P]23"

abbrev Site := Fin 4
abbrev Edge := ℕ × ℕ
def bonds : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def key (i j : Site) : Edge := (min i.val j.val,max i.val j.val)

def skeleton (s : String) : List Edge :=
  match parseAndNormalizeOpenSMILESCertified s with
  | .error _ => []
  | .ok c =>
    let m := expanded c
    if m.atoms.length = 4 &&
        m.atoms.all (fun a => a.element == .P && a.isotope? == some 31 && a.charge == 0) &&
        m.bonds.all (fun b => b.kind == .unspecified || b.kind == .single) then
      (m.bonds.map RawBond.edgeKey).insertionSort (fun e f => 4*e.1+e.2 ≤ 4*f.1+f.2)
    else []

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem parsed : skeleton source = bonds := by decide +kernel

/-- There are no alternative aromatic increments in this record. -/
theorem fixed_order : Valence.Lewis.placements source = [[]] := by decide +kernel

def Triangle (E : List Edge) (i j : Site) : Prop :=
  key i j ∈ E ∧ ∃ k : Site, k ≠ i ∧ k ≠ j ∧ key i k ∈ E ∧ key j k ∈ E

theorem rings : ∀ i j : Site, i ≠ j → Triangle (skeleton source) i j := by
  rw [parsed]
  unfold Triangle
  decide +kernel

/-- Index a matching by the partner of site zero, in increasing order. -/
def pairing : Fin 3 → (Site × Site) × (Site × Site) :=
  ![((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]

def allowed (E : List Edge) (i : Fin 3) : Prop :=
  key (pairing i).1.1 (pairing i).1.2 ∈ E ∧ key (pairing i).2.1 (pairing i).2.2 ∈ E

theorem in_rings : ∀ i, Triangle (skeleton source) (pairing i).1.1 (pairing i).1.2 ∧
    Triangle (skeleton source) (pairing i).2.1 (pairing i).2.2 := by
  rw [parsed]
  unfold Triangle
  decide +kernel

/-- Increasing endpoints in each pair, pair containing zero first.
These conditions remove all order conventions from the enumeration. -/
theorem exhaustive : ∀ b c d : Site,
    (0 < b ∧ 0 < c ∧ c < d ∧ b ≠ c ∧ b ≠ d) ↔
      ∃ i, pairing i = ((0,b),(c,d)) := by decide +kernel

theorem available_iff (E : List Edge) : (∀ i, allowed E i) ↔ ∀ e ∈ bonds, e ∈ E := by
  constructor
  · intro h e he
    simp only [bonds,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h 0).1
    · exact (h 1).1
    · exact (h 2).1
    · exact (h 2).2
    · exact (h 1).2
    · exact (h 0).2
  intro h i
  have hb : ∀ j, allowed bonds j := by unfold allowed; decide +kernel
  exact ⟨h _ (hb i).1,h _ (hb i).2⟩

theorem no_fixed_partition :
    ¬ ∃ side : Site → Bool, ∀ i j, key i j ∈ skeleton source → side i ≠ side j := by
  rw [parsed]
  decide +kernel

assert_kernel_only parsed
assert_kernel_only fixed_order
assert_kernel_only rings
assert_kernel_only in_rings
assert_kernel_only exhaustive
assert_kernel_only available_iff
assert_kernel_only no_fixed_partition
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Tetrahedron
