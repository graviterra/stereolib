import TetraStereo.Combinatorics.UniversalMolMirrorSevenPose

/-!
# A length-preserving permutation of the linkage fixes all thirty-five sites

Each internal vertex is the intersection of the only two edges with its
squared length. The plain and spin paths then identify the left endpoint
at every sheet, and the other end of the plain path identifies the right
endpoint. The proof uses just the edge lengths and forward adjacency.
It concerns permutations of the given placement, without asserting
mechanical rigidity against continuous deformations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip

def station (g : Gate) (i : Sheet) : ℤ :=
  49 + ((i.val : ℤ) + offset g)^2 +
    (if g = .plain then 1 else ((i.val : ℤ) - (route false g i).val)^2)

theorem station_unique : ∀ g h : Gate, ∀ i j : Sheet, station g i = station h j →
    g = h ∧ i = j := by
  decide +kernel

theorem lengths (g : Gate) (i : Sheet) :
    ‖pose (.via g,i) - pose (.left,i)‖^2 = (station g i : ℝ) ∧
    ‖pose (.via g,i) - pose (.right,route false g i)‖^2 = (station g i : ℝ) := by
  by_cases e : g = .plain
  · subst g
    constructor <;> rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] <;>
      simp [pose, station, route, Fin.sum_univ_succ] <;> ring
  constructor <;> rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] <;>
    simp [pose, station, e, Fin.sum_univ_succ] <;> ring

theorem via_length (g : Gate) (i : Sheet) (y : Vertex) (h : adj false (.via g,i) y) :
    ‖pose (.via g,i) - pose y‖^2 = (station g i : ℝ) := by
  rcases y with ⟨r,j⟩
  cases r with
  | left =>
    change j = i at h
    subst j
    exact (lengths g i).1
  | right =>
    change j = route false g i at h
    subst j
    exact (lengths g i).2
  | via => exact False.elim h

private theorem endpoint (x y : Vertex) (h : adj false x y) :
    (∃ g i, x = (.via g,i)) ∨ (∃ g i, y = (.via g,i)) := by
  rcases x with ⟨r,i⟩
  rcases y with ⟨s,j⟩
  cases r <;> cases s <;> simp [adj] at h ⊢

theorem incident_of_length (g : Gate) (i : Sheet) (x y : Vertex)
    (h : adj false x y) (e : ‖pose x - pose y‖^2 = (station g i : ℝ)) :
    x = (.via g,i) ∨ y = (.via g,i) := by
  have unique (s : Gate) (j : Sheet) (z : Vertex) (hz : adj false (.via s,j) z)
      (ez : ‖pose (.via s,j) - pose z‖^2 = (station g i : ℝ)) :
      ((.via s,j) : Vertex) = (.via g,i) := by
    have eq := (via_length s j z hz).symm.trans ez
    obtain ⟨rfl,rfl⟩ := station_unique s g j i (Int.cast_injective eq)
    rfl
  rcases endpoint x y h with ⟨s,j,rfl⟩ | ⟨s,j,rfl⟩
  · exact Or.inl (unique s j y h e)
  · rw [norm_sub_rev] at e
    exact Or.inr (unique s j x (adj_symm false h) e)

theorem fixes_via (σ : Equiv.Perm Vertex)
    (edges : ∀ x y, adj false x y → adj false (σ x) (σ y))
    (pres : ∀ x y, adj false x y → ‖pose x - pose y‖^2 = ‖pose (σ x) - pose (σ y)‖^2)
    (g : Gate) (i : Sheet) : σ (.via g,i) = (.via g,i) := by
  have locate (y : Vertex) (h : adj false (.via g,i) y) :
      σ (.via g,i) = (.via g,i) ∨ σ y = (.via g,i) :=
    incident_of_length g i _ _ (edges _ _ h) ((pres _ _ h).symm.trans (via_length g i y h))
  by_contra ne
  have l := (locate (.left,i) rfl).resolve_left ne
  have r := (locate (.right,route false g i) rfl).resolve_left ne
  exact Role.noConfusion (congrArg Prod.fst (σ.injective (l.trans r.symm)))

private theorem common_left : ∀ i : Sheet, ∀ x : Vertex,
    adj false x (.via .plain,i) → adj false x (.via .spin,i) → x = (.left,i) := by
  decide +kernel

private theorem other_right : ∀ i : Sheet, ∀ x : Vertex,
    adj false x (.via .plain,i) → x ≠ (.left,i) → x = (.right,i) := by
  decide +kernel

theorem rigid (σ : Equiv.Perm Vertex)
    (edges : ∀ x y, adj false x y → adj false (σ x) (σ y))
    (lengths : ∀ x y, adj false x y → ‖pose x - pose y‖^2 = ‖pose (σ x) - pose (σ y)‖^2) :
    ∀ x, σ x = x := by
  have via := fixes_via σ edges lengths
  have hit (x : Vertex) (g : Gate) (i : Sheet) (h : adj false x (.via g,i)) :
      adj false (σ x) (.via g,i) := by
    simpa only [via] using edges _ _ h
  have left (i : Sheet) : σ (.left,i) = (.left,i) :=
    common_left i _ (hit _ .plain i rfl) (hit _ .spin i rfl)
  rintro ⟨r,i⟩
  cases r with
  | left => exact left i
  | via g => exact via g i
  | right =>
    apply other_right i _ (hit (.right,i) .plain i rfl)
    intro eq
    exact Role.noConfusion (congrArg Prod.fst (σ.injective (eq.trans (left i).symm)))

theorem preserves_mark (σ : Equiv.Perm Vertex)
    (edges : ∀ x y, adj false x y → adj false (σ x) (σ y))
    (dist : ∀ x y, ‖pose x - pose y‖^2 = ‖pose (σ x) - pose (σ y)‖^2) :
    ∀ x, mark (σ x).1 = mark x.1 := by
  intro x
  rw [rigid σ edges (fun x y _ => dist x y)]

assert_kernel_only station_unique
assert_kernel_only lengths
assert_kernel_only via_length
assert_kernel_only incident_of_length
assert_kernel_only fixes_via
assert_kernel_only rigid
assert_kernel_only preserves_mark
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
