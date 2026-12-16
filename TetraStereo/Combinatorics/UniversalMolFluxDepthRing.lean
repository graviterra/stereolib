import TetraStereo.Combinatorics.UniversalMolFluxDepthProjection

/-!
# One ring of 4n + 2 bonds viewed along its depth axis

Two rails of length 2n + 1 share precisely their two ends for n ≥ 1.
The parameter on each runs from bottom to top. In projection the left
rail crosses the origin n times. The right rail stays on the other
side of a separating vertical line.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
noncomputable section

def top (n : ℕ) := 2*n+1

abbrev Profile := ℕ → Bool → ℝ
abbrev Pose := ℕ → Bool → V

def side (i : ℕ) : ℝ := if i % 2 = 1 then -1 else 1

def drawing (n i : ℕ) (b : Bool) : ℝ × ℝ :=
  if i = 0 ∨ i = top n then (2,i)
  else if b then (3,i)
  else (side i, side i * (((i+1)/2 : ℕ) : ℝ))

def place (n : ℕ) (z : Profile) : Pose :=
  fun i b => lift (drawing n i) (z i) b

def rising : Profile := fun i _ => i

def joins (n : ℕ) (z : Profile) : Prop :=
  z 0 false = z 0 true ∧ z (top n) false = z (top n) true

def units (n : ℕ) (z : Profile) : Prop :=
  ∀ i, i < top n → ∀ b, (z (i+1) b - z i b)^2 = 1

def arc (p : Pose) (i : ℕ) (b : Bool) (s : ℝ) : V :=
  p i b + s • (p (i+1) b - p i b)

/-- Two points of the polygon coincide only at the same parameter
on one rail, or at one of the two ends common to both rails. -/
def clear (n : ℕ) (p : Pose) : Prop :=
  ∀ i j : ℕ, i < top n → j < top n → ∀ b c : Bool, ∀ s t : ℝ,
    s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    arc p i b s = arc p j c t →
    (i : ℝ) + s = (j : ℝ) + t ∧
      (b = c ∨ (i : ℝ) + s = 0 ∨ (i : ℝ) + s = top n)

def levels (n : ℕ) (z : Profile) : Finset ℝ :=
  ((Finset.range (top n + 1)).product Finset.univ).image fun p => z p.1 p.2

end
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

