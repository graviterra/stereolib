import Mathlib.Data.List.Dedup
import TetraStereo.Combinatorics.UniversalMolValenceSpinSource
import TetraStereo.Combinatorics.UniversalMolResonanceReconstruction

/-!
# A graph-local panel computed before enumerating any contributors

Odd and even source indices use the convention of SpinSource. Given
exact threshold bits on the panel, the executable filter recognizes
precisely the common left strings. A live matched family is required,
so a failed parse cannot supply vacuous evidence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.SpinSource
open Equiv OneCenter Resonance.Spin
open MolQuery (expanded)
variable {n : ℕ} {src : String}

def aromaticKeys (s : String) : List (ℕ × ℕ) :=
  match parseAndNormalizeOpenSMILESCertified s with
  | .error _ => []
  | .ok c => (Lewis.edges (expanded c)).map RawBond.edgeKey

theorem edge_of_matches {P : Perm (Fin n)} (h : Matches src P) (i : Fin n) :
    pair i (P i) ∈ aromaticKeys src := by
  obtain ⟨ds,hd,he⟩ := h
  have hp : pair i (P i) ∈ ds :=
    he.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  unfold Lewis.placements at hd
  unfold aromaticKeys
  cases p : parseAndNormalizeOpenSMILESCertified src with
  | error _ => simp [p] at hd
  | ok c =>
    simp only [p,List.mem_map] at hd
    obtain ⟨xs,hx,rfl⟩ := hd
    have sub := ((Lewis.allocation_iff ..).mp ((Lewis.recover ..).mpr hx)).2.1.1
    exact (sub.map RawBond.edgeKey).subset hp

def partners (edges : List (ℕ × ℕ)) (i : Fin n) :=
  (List.finRange n).filter fun j => edges.contains (pair i j)

def panel (s : String) (m : ℕ) : List (Fin m × Fin m) :=
  let edges := aromaticKeys s
  ((List.finRange m).flatMap fun i =>
    let js := partners edges i
    js.flatMap fun j => (js.filter fun k => decide (j < k)).map fun k => (j,k)).dedup

theorem asks {A B : Perm (Fin n)} (ha : Matches src A) (hb : Matches src B)
    (i : Fin n) (lt : A i < B i) : (A i,B i) ∈ panel src n := by
  have mem {P : Perm (Fin n)} (hp : Matches src P) : P i ∈ partners (aromaticKeys src) i := by
    simp [partners,edge_of_matches hp i]
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_flatMap.mpr ⟨A i,mem ha,List.mem_map.mpr
      ⟨B i,List.mem_filter.mpr ⟨mem hb,decide_eq_true lt⟩,rfl⟩⟩⟩)

def accepts (qs : List (Fin n × Fin n)) (below : Fin n → Fin n → Bool)
    (z : Fin n → Bool) : Bool :=
  qs.all fun e => !(below e.1 e.2) || z e.1 == z e.2

variable {T : Type*} [Fintype T] (P : T → Perm (Fin n)) (a : T → ℝ)

theorem decode (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0)
    (matched : ∀ t, a t ≠ 0 → Matches src (P t))
    (below : Fin n → Fin n → Bool)
    (exactBits : ∀ j k, (j,k) ∈ panel src n →
      (below j k = true ↔ many P a (differing j k) < 1/2))
    (z : Fin n → Bool) :
    accepts (panel src n) below z = true ↔ Rebuild.Shared P a z := by
  let ask := fun j k => (j,k) ∈ panel src n ∨ (k,j) ∈ panel src n
  have covers : ∀ t u, a t ≠ 0 → a u ≠ 0 → ∀ i, P t i ≠ P u i → ask (P t i) (P u i) := by
    intro t u ht hu i ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact Or.inl (asks (matched t ht) (matched u hu) i lt)
    exact Or.inr (asks (matched u hu) (matched t ht) i gt)
  rw [Rebuild.on_panel P a ha live ask covers,accepts,List.all_eq_true]
  constructor
  · intro h
    have use (j k : Fin n) (mem : (j,k) ∈ panel src n)
        (lt : many P a (differing j k) < 1/2) : z j = z k := by
      simpa [(exactBits j k mem).mpr lt] using h (j,k) mem
    intro j k asked lt
    rcases asked with m|m
    · exact use j k m lt
    have flip : differing k j = differing j k := by
      funext x y
      unfold differing
      cases x k <;> cases x j <;> rfl
    exact (use k j m (flip.symm ▸ lt)).symm
  rintro h ⟨j,k⟩ mem
  by_cases b : below j k = true
  · simp [h j k (.inl mem) ((exactBits j k mem).mp b)]
  simp [b]

assert_kernel_only edge_of_matches
assert_kernel_only asks
assert_kernel_only decode
end TetraStereo.Combinatorics.UniversalStereo.Valence.SpinSource
