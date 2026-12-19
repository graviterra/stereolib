import TetraStereo.Combinatorics.UniversalRingNetworkQueryChords
import TetraStereo.Combinatorics.UniversalRingNetworkQuery
import TetraStereo.Combinatorics.UniversalRingNetworkPanel

/-!
# Exact whole-cell and local spectra from rational squared distances

The raw input is the site list, the edge relation and the centre table.
The first pass deduplicates the masks predicted by chord colourings.
The second pass checks real realizability of each distinct mask, either
anywhere in the centre cell or arbitrarily close to its centre.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open Equiv Set Universal.Choice.Orbit

variable {I : Type} [DecidableEq I] [Fintype I]
  (atoms : List I) (bond : I → I → Prop) [DecidableRel bond] (D : I × I → ℚ)

private def predicted (c : Option (Sym2 I) → ℕ) : Finset (Perm I) :=
  ((allPerms atoms).filter fun g => decide (
    (∀ i j, D (g i,g j) = D (i,j)) ∧
    ∀ i j, c (slot bond (g i) (g j)) = c (slot bond i j))).toFinset

def maskCandidates : Finset (Finset (Perm I)) :=
  ((colourings (slots bond atoms)).map (predicted atoms bond D)).toFinset

theorem candidate_complete (full : ∀ i, i ∈ atoms) (S : Finset (Perm I))
    (h : ∃ E ∈ family bond (fun ij => (D ij : ℝ)), mask E = ↑S) :
    S ∈ maskCandidates atoms bond D := by
  obtain ⟨E,hE,hs⟩ := h
  obtain ⟨c,hc,eq⟩ := residual_classes bond hE atoms full
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨c,hc,?_⟩
  ext g
  have all : g ∈ allPerms atoms := mem_allPerms atoms g (fun i e => (e (full i)).elim)
  change g ∈ predicted atoms bond D c ↔ g ∈ (↑S : Set (Perm I))
  rw [← hs,eq,predicted,List.mem_toFinset,List.mem_filter,and_iff_right all,decide_eq_true_eq]
  exact and_congr (by simp [mask,Preserved]) Iff.rfl

/-- All metric masks occurring in this fixed-edge centre cell. -/
def spectrum : Finset (Finset (Perm I)) :=
  (maskCandidates atoms bond D).filter fun S => profileCheck atoms bond ↑S D = true

/-- All metric masks occurring arbitrarily close to the centre. -/
def localSpectrum : Finset (Finset (Perm I)) :=
  (maskCandidates atoms bond D).filter fun S => germCheck atoms bond ↑S D = true

theorem mem_spectrum (full : ∀ i, i ∈ atoms) (S : Finset (Perm I)) :
    S ∈ spectrum atoms bond D ↔ ∃ E ∈ family bond (fun ij => (D ij : ℝ)), mask E = ↑S := by
  rw [spectrum,Finset.mem_filter,profileCheck_iff atoms bond _ full]
  exact ⟨fun h => h.2,fun h => ⟨candidate_complete atoms bond D full S h,h⟩⟩

theorem mem_localSpectrum (full : ∀ i, i ∈ atoms) (S : Finset (Perm I)) :
    S ∈ localSpectrum atoms bond D ↔
      (↑S : Set (Perm I)) ∈ germs (family bond (fun ij => (D ij : ℝ))) (fun ij => (D ij : ℝ)) := by
  rw [localSpectrum,Finset.mem_filter,germCheck_iff atoms bond _ full]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  apply candidate_complete atoms bond D full S
  obtain ⟨E,he,_⟩ := Metric.mem_closure_iff.mp
    (show (fun ij => (D ij : ℝ)) ∈ closure
      {E | E ∈ family bond (fun ij => (D ij : ℝ)) ∧ mask E = ↑S} from h) 1 one_pos
  exact ⟨E,he⟩

assert_kernel_only candidate_complete
assert_kernel_only mem_spectrum
assert_kernel_only mem_localSpectrum

end TetraStereo.Combinatorics.RingBoundary.Network
