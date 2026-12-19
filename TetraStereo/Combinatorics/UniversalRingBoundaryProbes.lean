import TetraStereo.Combinatorics.UniversalRingBoundaryFiber
import TetraStereo.Combinatorics.UniversalOrbitFingerprintPoly

/-!
# A finite continuous measurement of the entire unlabelled table

For each allowed relabelling, use the entries in a fixed order as coefficients
of a polynomial in t. Sample the product of s minus these polynomials on a
finite integer grid. The measurements see all pairs, including nonedges.
They do not encode a choice of spatial orientation.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Probes
open Universal.Choice.Orbit Universal.Choice.Orbit.Fingerprint Equiv
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (m : Marking I)

def perms := (Finset.univ : Finset (Perm I)).filter (Allowed m)

private theorem mem_perms (g : Perm I) : g ∈ perms m ↔ Allowed m g := by
  simp [perms]

def coords (I : Type) [Fintype I] := (Finset.univ : Finset (I × I)).toList

def row (D : Table I) := (coords I).map D

omit [DecidableEq I] in
private theorem row_inj {E F : Table I} (h : row E = row F) : E = F := by
  funext ij
  exact List.map_inj_left.mp h ij (by simp [coords])

def rows (D : Table I) := (perms m).toList.map fun g => row (relabel g D)

private theorem mem_rows (D : Table I) (x : List ℝ) :
    x ∈ rows m D ↔ ∃ g, Allowed m g ∧ row (relabel g D) = x := by
  simp [rows, mem_perms]

private theorem row_lengths (D : Table I) :
    ∀ x ∈ rows m D, x.length = (coords I).length := by
  simp [rows, row]

abbrev Grid := Fin ((perms m).card + 1) × Fin ((perms m).card * ((coords I).length - 1) + 1)

def read (D : Table I) : Grid m → ℝ := fun j => probe (rows m D) j.1.val j.2.val

private theorem probe_prod (D : Table I) (s t : ℝ) :
    probe (rows m D) s t =
      ∏ g ∈ perms m, (s - (code (row (relabel g D))).eval t) := by
  simp only [probe, rows, List.map_map, Finset.prod_map_toList, Function.comp_def]

theorem faithful : Faithful m (read m) := by
  intro E F
  constructor
  · intro h
    have mem : row F ∈ rows m F := (mem_rows m F _).mpr ⟨_, Allowed.refl m, rfl⟩
    have found : row F ∈ rows m E := by
      refine match_row (row_lengths m F) (row_lengths m E) (by simp [rows]) ?_ _ mem
      intro s t hs ht
      simp only [rows, List.length_map, Finset.length_toList] at hs ht
      exact congrFun h.symm (⟨s, Nat.lt_succ_of_le hs⟩, ⟨t, Nat.lt_succ_of_le ht⟩)
    obtain ⟨g, a, eq⟩ := (mem_rows m E _).mp found
    exact ⟨g, a, row_inj eq⟩
  rintro ⟨g, a, rfl⟩
  funext j
  symm
  simp only [read, probe_prod]
  refine Finset.prod_bij' (fun k _ => k.trans g) (fun k _ => k.trans g.symm) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => (mem_perms m _).mpr (((mem_perms m k).mp hk).trans a)
  · exact fun k hk => (mem_perms m _).mpr (((mem_perms m k).mp hk).trans a.symm)
  · intro k _
    ext i
    simp
  · intro k _
    ext i
    simp
  · intro k _
    rfl

omit [Fintype I] [DecidableEq I] in
private theorem code_cont (l : List (I × I)) (t : ℝ) :
    Continuous (fun D : Table I => (code (l.map D)).eval t) := by
  induction l with
  | nil => simp [code, continuous_const]
  | cons i l ih =>
    simp only [List.map_cons, code, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact (continuous_apply i).add (continuous_const.mul ih)

theorem continuous_read : Continuous (read m) := by
  apply continuous_pi
  intro j
  simp only [read, probe_prod]
  apply continuous_finset_prod
  intro g _
  exact continuous_const.sub ((code_cont (coords I) _).comp (relabel_cont g))

assert_kernel_only faithful
assert_kernel_only continuous_read

end
end TetraStereo.Combinatorics.RingBoundary.Probes
