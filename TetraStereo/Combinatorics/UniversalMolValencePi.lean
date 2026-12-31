import TetraStereo.Combinatorics.UniversalMolValenceMatch

/-!
# Counting a declared conjugated circuit

Restricted convention for neutral octet C/N/O/S. Each incident aromatic
promotion contributes one electron from this site. An unpromoted site
contributes one nonbonding pair if it has one. The latter convention
presupposes a participating p orbital. No orbital alignment, planarity,
aromaticity, or energetic preference is inferred here.

For this domain the optional atom-only count has an exact bias, one
excess electron per pyridine-type nitrogen. The old checker is kept as
a reference. This comparison does not imply that the parser calls it.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
open OneCenter HexagonStrip
open MolQuery (expanded)

variable (r : Profile) (m : RawMolecule)

/-- The carbon guard excludes saturated degree-four sites. -/
def eligible (i : Site m) : Bool :=
  let a := atom m i
  let b := core m i
  a.aromatic && decide (a.charge = 0 ∧ config r m i = {slots := 4} ∧
    2 ≤ b ∧ b ≤ 3 ∧ (a.element = .C ∨ a.element = .N ∨ a.element = .O ∨ a.element = .S))

def contribution (k l : ℕ) : ℕ := if k = 0 ∧ 0 < l then 2 else k

/-- Enumerate the possible site roles under the budget equations. -/
theorem roles_of_eligible {i : Site m} {ds : List RawBond} {ls : Site m → ℕ}
    (a : Allocation r m ds ls) (h : eligible r m i = true) :
    ((atom m i).element = .C ∧ core m i = 3 ∧ degree ds i = 1 ∧ ls i = 0) ∨
    ((atom m i).element = .N ∧ core m i = 2 ∧ degree ds i = 1 ∧ ls i = 1) ∨
    ((atom m i).element = .N ∧ core m i = 3 ∧ degree ds i = 0 ∧ ls i = 1) ∨
    (((atom m i).element = .O ∨ (atom m i).element = .S) ∧
      core m i = 2 ∧ degree ds i = 0 ∧ ls i = 2) := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,q,s,lo,hi,e⟩ := h
  obtain ⟨⟨z,hz,b⟩,u,_⟩ := a.2 i
  rcases e with e|e|e|e <;>
    simp [e,electrons] at hz <;> subst z <;>
    simp [e,q,s,Balance] at b ⊢ <;> omega

def localized (xs : List (Site m)) (ds : List RawBond) (ls : Site m → ℕ) : ℕ :=
  (xs.map fun i : Site m => contribution (degree ds i) (ls i)).sum

theorem invariant (xs : List (Site m)) {ds es : List RawBond} {ls ks : Site m → ℕ}
    (a : Allocation r m ds ls) (b : Allocation r m es ks) :
    localized m xs ds ls = localized m xs es ks := by
  obtain ⟨rfl,h⟩ := rigidity r m a b
  exact congrArg (fun f : Site m → ℕ => (xs.map f).sum)
    (funext fun i => congrArg (fun k => contribution k (ls i)) (h i))

/-- Nitrogen with only the two ring single-order incidences before promotion. -/
def pyridinic (i : Site m) : Bool := (atom m i).element == .N && core m i == 2

theorem site_bias {i : Site m} {ds : List RawBond} {ls : Site m → ℕ}
    (a : Allocation r m ds ls) (h : eligible r m i = true) :
    (atom m i).piElectronContribution =
      contribution (degree ds i) (ls i) + (pyridinic m i).toNat := by
  have ar : (atom m i).aromatic = true := by
    simp only [eligible,Bool.and_eq_true] at h
    exact h.1
  rcases roles_of_eligible r m a h with
    ⟨e,b,k,l⟩ | ⟨e,b,k,l⟩ | ⟨e,b,k,l⟩ | ⟨e|e,b,k,l⟩ <;>
    simp [AtomSpec.piElectronContribution,ar,e,pyridinic,b,k,l,contribution]

assert_kernel_only roles_of_eligible
assert_kernel_only invariant
assert_kernel_only site_bias

end TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
