import TetraStereo.Combinatorics.UniversalEnergyTopology

/-!
# Comparing energies up to an additive offset

Add c to E before comparing with F. If F − E attains both extrema
on the comparison set, its largest absolute residual at any c is
half the range plus the distance to the midpoint. No finiteness or
topological assumptions on the set are needed.

The numerical application at the end treats archived decimal score
strings as exact rational inputs. Its conclusions are arithmetic
properties of those strings. They do not verify the force-field
computations, coordinates, optimization, or experimental accuracy.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set

namespace Offset
variable {X : Type} {S : Set X} {E F : X → ℝ} {l u : ℝ}

/-- Both ends of the discrepancy interval are attained on S. -/
structure Extremes (S : Set X) (E F : X → ℝ) (l u : ℝ) : Prop where
  bounds : ∀ x ∈ S, l ≤ F x - E x ∧ F x - E x ≤ u
  least : ∃ x ∈ S, F x - E x = l
  greatest : ∃ x ∈ S, F x - E x = u

def Fits (S : Set X) (E F : X → ℝ) (c ε : ℝ) : Prop :=
  ∀ x ∈ S, |F x - (E x + c)| ≤ ε

theorem Extremes.fits_iff (h : Extremes S E F l u) (c ε : ℝ) :
    Fits S E F c ε ↔ (u-l)/2 + |c - (l+u)/2| ≤ ε := by
  have t : (u-l)/2 + |c - (l+u)/2| ≤ ε ↔ |c - (l+u)/2| ≤ ε - (u-l)/2 := by
    constructor <;> intro he <;> linarith only [he]
  rw [t,abs_le]
  constructor
  · intro fit
    obtain ⟨i,hi,lo⟩ := h.least
    obtain ⟨j,hj,up⟩ := h.greatest
    exact ⟨by linarith only [up,(abs_le.mp (fit j hj)).2],
      by linarith only [lo,(abs_le.mp (fit i hi)).1]⟩
  rintro ⟨a,b⟩ x hx
  obtain ⟨lo,up⟩ := h.bounds x hx
  exact abs_le.mpr ⟨by linarith only [lo,b],by linarith only [up,a]⟩

theorem Extremes.max_residual (h : Extremes S E F l u) (c : ℝ) :
    IsGreatest {e | ∃ x ∈ S, |F x - (E x + c)| = e} ((u-l)/2 + |c - (l+u)/2|) := by
  have fit := (h.fits_iff c _).mpr le_rfl
  refine ⟨?_,?_⟩
  · rcases le_total c ((l+u)/2) with hc|hc
    · obtain ⟨j,hj,up⟩ := h.greatest
      exact ⟨j,hj,le_antisymm (fit j hj) (by
        rw [abs_of_nonpos (sub_nonpos.mpr hc)]
        linarith only [up,le_abs_self (F j - (E j + c))])⟩
    obtain ⟨i,hi,lo⟩ := h.least
    exact ⟨i,hi,le_antisymm (fit i hi) (by
      rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      linarith only [lo,neg_le_abs (F i - (E i + c))])⟩
  rintro _ ⟨x,hx,rfl⟩
  exact fit _ hx

theorem Extremes.optimal_iff (h : Extremes S E F l u) (c : ℝ) :
    Fits S E F c ((u-l)/2) ↔ c = (l+u)/2 := by
  rw [h.fits_iff]
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    linarith only [he,abs_nonneg (c - (l+u)/2)]
  intro hc
  simp [hc]

theorem Extremes.optimal_error (h : Extremes S E F l u) :
    IsLeast {ε | ∃ c, Fits S E F c ε} ((u-l)/2) := by
  refine ⟨⟨_,(h.optimal_iff _).mpr rfl⟩,?_⟩
  rintro ε ⟨c,fit⟩
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) ((h.fits_iff c ε).mp fit)

assert_kernel_only Extremes.fits_iff
assert_kernel_only Extremes.max_residual
assert_kernel_only Extremes.optimal_iff
assert_kernel_only Extremes.optimal_error
end Offset

variable {X : Type} {A T : X → Prop} {E F d : X → ℝ} {x : X}
  {r b ε c l u : ℝ} {S : Set X}

/-- Only one-sided errors at the centre and rim matter. The same
offset at both cancels in the energy difference. -/
theorem Wall.transfer_offset (h : Wall A T E d x r b) (c : ℝ)
    (low : F x ≤ E x + c + ε)
    (high : ∀ y, A y → d y = r → E y + c ≤ F y + ε) :
    Wall A T F d x r (b - 2*ε) := by
  refine ⟨h.allowed,h.inside,h.safe,?_⟩
  intro y hy hd
  linarith only [low,high y hy hd,h.rim y hy hd]

theorem Wall.transfer_fit (h : Wall A T E d x r b)
    (fit : Offset.Fits S E F c ε) (hx : x ∈ S)
    (rim : ∀ y, A y → d y = r → y ∈ S) :
    Wall A T F d x r (b - 2*ε) := by
  apply h.transfer_offset c
  · linarith only [(abs_le.mp (fit x hx)).2]
  intro y hy hd
  linarith only [(abs_le.mp (fit y (rim y hy hd))).1]

theorem Wall.transfer_range (h : Wall A T E d x r b)
    (ext : Offset.Extremes S E F l u) (hx : x ∈ S)
    (rim : ∀ y, A y → d y = r → y ∈ S) :
    Wall A T F d x r (b - (u-l)) := by
  have ht := h.transfer_fit ((ext.optimal_iff _).mpr rfl) hx rim
  rwa [show 2*((u-l)/2) = u-l by ring] at ht

/-- A known centre discrepancy and a lower bound on rim discrepancies
can give a stronger conclusion than a uniform estimate over S. -/
theorem Wall.transfer_rim (h : Wall A T E d x r b)
    (lower : ∀ y, A y → d y = r → l ≤ F y - E y) :
    Wall A T F d x r (b - ((F x - E x) - l)) := by
  refine ⟨h.allowed,h.inside,h.safe,?_⟩
  intro y hy hd
  linarith only [lower y hy hd,h.rim y hy hd]

assert_kernel_only Wall.transfer_offset
assert_kernel_only Wall.transfer_fit
assert_kernel_only Wall.transfer_range
assert_kernel_only Wall.transfer_rim

namespace FixedC14
open Offset

/-!
## C₁₄H₂₈ fixed-coordinate scores in kcal/mol

Source snapshot: `tmp/universal/c14-energy.json`, RDKit 2025.09.6.
File SHA-256: `9f56fd1a290f23d8f899cf3d69b9013550c543a04aef1e9906715a92ffdc2f9e`.
Its source_sha256: `c555492e783560325a23a438272eb5a75e635e0d95a3c94842b3f5a22b13d45b`.

The geometry labels refer to the optimizing field, followed by the
archived relaxed.xyz or competitor.xyz. Both scoring functions use
those same four geometries. The literals below transcribe only
`fixed_geometry.<optimizing field>.scores.<scoring field>.<geometry>`.
All differences and offsets are recomputed from those eight numbers.
The last decimal place can differ from independently rounded summary
fields in the JSON.
-/

inductive Site where
  | mmffRelaxed | mmffCompetitor | uffRelaxed | uffCompetitor
  deriving DecidableEq, Repr

open Site

def mmff94 : Site → ℚ
  | mmffRelaxed => 6.011398124629578
  | mmffCompetitor => 8.987780550382245
  | uffRelaxed => 8.30206606553948
  | uffCompetitor => 11.411063766669345

def uff : Site → ℚ
  | mmffRelaxed => 27.718166194737375
  | mmffCompetitor => 27.278337301784877
  | uffRelaxed => 25.238255183804604
  | uffCompetitor => 24.636652470670928

noncomputable def first (i : Site) : ℝ := mmff94 i
noncomputable def second (i : Site) : ℝ := uff i

theorem reversals :
    mmff94 mmffRelaxed < mmff94 mmffCompetitor ∧ uff mmffCompetitor < uff mmffRelaxed ∧
    mmff94 uffRelaxed < mmff94 uffCompetitor ∧ uff uffCompetitor < uff uffRelaxed := by
  decide +kernel

def low : ℚ := 13.225588704001583
def high : ℚ := 21.706768070107797
def shift : ℚ := 17.466178387054690
def err : ℚ := 4.240589683053107

theorem extremes : Extremes univ first second low high := by
  have bounds : ∀ i, low ≤ uff i - mmff94 i ∧ uff i - mmff94 i ≤ high := by
    intro i
    cases i <;> decide +kernel
  refine ⟨fun i _ => ?_,⟨uffCompetitor,by simp,?_⟩,⟨mmffRelaxed,by simp,?_⟩⟩
  · unfold first second
    exact_mod_cast bounds i
  · unfold first second
    exact_mod_cast (show uff uffCompetitor - mmff94 uffCompetitor = low by decide +kernel)
  · unfold first second
    exact_mod_cast (show uff mmffRelaxed - mmff94 mmffRelaxed = high by decide +kernel)

theorem midpoint : ((low:ℝ)+high)/2 = shift := by
  exact_mod_cast (show (low + high)/2 = shift by decide +kernel)

theorem half_range : ((high:ℝ)-low)/2 = err := by
  exact_mod_cast (show (high - low)/2 = err by decide +kernel)

theorem best_offset (c : ℝ) : Fits univ first second c err ↔ c = shift := by
  simpa only [half_range,midpoint] using extremes.optimal_iff c

theorem best_error : IsLeast {ε | ∃ c, Fits univ first second c ε} (err:ℝ) := by
  simpa only [half_range] using extremes.optimal_error

theorem unavoidable (c : ℝ) :
    ∃ i : Site, ((4.24058:ℚ):ℝ) < |second i - (first i + c)| := by
  have gt : ((4.24058:ℚ):ℝ) < err := by
    exact_mod_cast (show (4.24058:ℚ) < err by decide +kernel)
  obtain ⟨i,_,he⟩ := (extremes.max_residual c).1
  exact ⟨i,by rw [he,half_range]; exact lt_of_lt_of_le gt (le_add_of_nonneg_right (abs_nonneg _))⟩

assert_kernel_only reversals
assert_kernel_only extremes
assert_kernel_only best_offset
assert_kernel_only best_error
assert_kernel_only unavoidable

end FixedC14
end TetraStereo.Combinatorics.Universal.Energy
