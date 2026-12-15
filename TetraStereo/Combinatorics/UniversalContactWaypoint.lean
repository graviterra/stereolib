import Mathlib.Analysis.Convex.PathConnected
import TetraStereo.Combinatorics.UniversalContactPath

/-!
# A motion with many contacts reduces to one shared boundary

The parameter M bounds the squared tip chords from C. If any tip
reverses, M is attained. All such tips are then flat at s = 4-M.
Every other tip keeps its strict sign. This is true on a path with
arbitrary additional restrictions. For independent interval screens,
a single intermediate pose compatible with the start suffices.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open HexagonStrip Set
noncomputable section

variable {J : Type} {l L M : ℝ} {k : J → ℝ} {p q z : (Fin 3 ⊕ J) → V}
  {R : Set ((Fin 3 ⊕ J) → V)}

def Peak (k : J → ℝ) (M : ℝ) : Prop := (∀ i, k i ≤ M) ∧ ∃ j, k j = M

def AtBase (k : J → ℝ) (s : ℝ) (p : (Fin 3 ⊕ J) → V) : Prop :=
  ∀ i, Fits s (k i) (p ∘ cell i)

theorem Peak.at_max (peak : Peak k M) {j : J} (h : ∀ i, k i ≤ k j) : k j = M := by
  obtain ⟨r,eq⟩ := peak.2
  exact (peak.1 j).antisymm (eq ▸ h r)

theorem Peak.nonzero (peak : Peak k M) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (h : Model l L k p) {i : J} (lt : k i < M) : orient (p ∘ cell i) ≠ 0 :=
  fun eq => lt.ne (peak.at_max (h.maximal hl hk i eq).2)

theorem Peak.boundary (peak : Peak k M) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (h : Model l L k p) {j : J} (zero : orient (p ∘ cell j) = 0) :
    4-M ∈ Icc l L ∧ AtBase k (4-M) p := by
  have eq := peak.at_max (h.maximal hl hk j zero).2
  obtain ⟨s,hs,a⟩ := h
  have e := ((a j).flat_iff (hl.trans_le hs.1) (hk j)).mp zero
  rw [eq] at e
  subst s
  exact ⟨hs,a⟩

theorem AtBase.flat {i : J} (h : AtBase k (4-M) z) (pos : 0 < 4-M)
    (hk : ∀ i, 0 < k i) (e : k i = M) : orient (z ∘ cell i) = 0 :=
  ((h i).flat_iff pos (hk i)).mpr (by rw [e])

theorem compatible_boundary (peak : Peak k M) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (pos : 0 < 4-M) (hz : AtBase k (4-M) z)
    (path : JoinedIn {x | Model l L k x} p z) : Compatible p z := by
  intro i
  by_contra! opp
  obtain ⟨w,hw,flat⟩ := Tree.must_zero path (cell i) opp
  have m : Model l L k w := hw
  rw [hz.flat pos hk (peak.at_max (m.maximal hl hk i flat).2),mul_zero] at opp
  exact lt_irrefl _ opp

theorem must_visit (peak : Peak k M) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (path : JoinedIn (System l L k R) p q) (flip : ¬ Compatible p q) :
    4-M ∈ Icc l L ∧ ∃ z ∈ R, AtBase k (4-M) z ∧ Compatible p z ∧ Compatible q z := by
  unfold Compatible at flip
  push Not at flip
  obtain ⟨i,opp⟩ := flip
  obtain ⟨γ,hγ⟩ := path
  have sub : range γ ⊆ System l L k R := by rintro _ ⟨t,rfl⟩; exact hγ t
  have drop : range γ ⊆ {x | Model l L k x} := fun _ h => (sub h).1
  letI : PathConnectedSpace (Set.Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
  have conn := isPathConnected_range γ.continuous
  have a : p ∈ range γ := ⟨0,γ.source⟩
  have b : q ∈ range γ := ⟨1,γ.target⟩
  obtain ⟨w,hw,flat⟩ := Tree.must_zero (conn.joinedIn _ a _ b) (cell i) opp
  obtain ⟨band,base⟩ := peak.boundary hl hk (sub hw).1 flat
  exact ⟨band,w,(sub hw).2,base,
    compatible_boundary peak hl hk (hl.trans_le band.1) base ((conn.joinedIn _ a _ hw).mono drop),
    compatible_boundary peak hl hk (hl.trans_le band.1) base ((conn.joinedIn _ b _ hw).mono drop)⟩

theorem waypoint [Finite J] [Nonempty J] (peak : Peak k M)
    (hl : 0 < l) (hk : ∀ i, 0 < k i) (screen : IntervalScreen R)
    (hp : p ∈ System l L k R) (hq : q ∈ System l L k R) :
    JoinedIn (System l L k R) p q ↔ Compatible p q ∨
      (4-M ∈ Icc l L ∧ ∃ z ∈ R, AtBase k (4-M) z ∧ Compatible p z ∧ Compatible q z) := by
  constructor
  · exact fun path => or_iff_not_imp_left.mpr (must_visit peak hl hk path)
  rintro (same|⟨band,z,inR,base,a,b⟩)
  · exact same.join hl hk screen hp hq
  have hz : z ∈ System l L k R := ⟨⟨_,band,base⟩,inR⟩
  exact (a.join hl hk screen hp hz).trans (b.join hl hk screen hq hz).symm

assert_kernel_only must_visit
assert_kernel_only waypoint
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
