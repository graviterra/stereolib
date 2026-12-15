import TetraStereo.Combinatorics.UniversalOrbitGeometry
import TetraStereo.Combinatorics.UniversalOrbitRecords

/-!
# One marked shape row per group element

Remove repeated permutations before tabulating. Equal geometry rows
arising from distinct symmetries are deliberately retained. A change
of labelled representative permutes the rows, including multiplicity.
Conversely, matching the identity row already suffices for equivalence.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint

open UniversalStereo HexagonCage

variable {I : Type} [DecidableEq I]

def same (atoms : List I) (π σ : Equiv.Perm I) : Bool :=
  atoms.all fun i => decide (π i = σ i)

def group (atoms : List I) (m : Marking I) : List (Equiv.Perm I) :=
  trim (same atoms) (perms atoms m)

def rows (atoms : List I) (m : Marking I) : List (List (Expr (XYZ I))) :=
  (group atoms m).map fun π =>
    (shape atoms).map fun e => e.rename (fun k => (π k.1,k.2))

noncomputable def table (atoms : List I) (m : Marking I) (x : XYZ I → ℝ) :=
  (rows atoms m).map fun es => readings es x

theorem table_length (atoms : List I) (m : Marking I) (x : XYZ I → ℝ) :
    (table atoms m x).length = (group atoms m).length := by
  simp only [table,rows,List.length_map]

theorem row_length (atoms : List I) (m : Marking I) (x : XYZ I → ℝ) :
    ∀ row ∈ table atoms m x, row.length = (shape atoms).length := by
  intro row hr
  obtain ⟨es,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨π,_,rfl⟩ := List.mem_map.mp he
  simp only [readings,List.length_map]

private noncomputable def values (atoms : List I) (x : XYZ I → ℝ) (π : Equiv.Perm I) :=
  readings (shape atoms) (fun k => x (π k.1,k.2))

private theorem table_map (atoms : List I) (m : Marking I) (x : XYZ I → ℝ) :
    table atoms m x = (group atoms m).map (values atoms x) := by
  simp only [table,rows,readings,List.map_map,Function.comp_def,Expr.eval_rename]
  rfl

variable {atoms : List I} (full : ∀ i, i ∈ atoms) (m : Marking I)
include full

theorem same_iff (π σ : Equiv.Perm I) : same atoms π σ = true ↔ π = σ := by
  simp only [same,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => Equiv.ext fun i => h i (full i),fun h _ _ => h ▸ rfl⟩

theorem mem_group (π : Equiv.Perm I) : π ∈ group atoms m ↔ Allowed m π := by
  have eq := (trim_exact (same atoms) id (perms atoms m)
    (fun τ _ σ _ => same_iff full τ σ)).2 π
  simpa only [group,List.map_id,mem_perms full] using eq

theorem group_nodup : (group atoms m).Nodup := by
  simpa only [group,List.map_id] using
    (trim_exact (same atoms) id (perms atoms m) (fun τ _ σ _ => same_iff full τ σ)).1

theorem reindex (π : Equiv.Perm I) (h : Allowed m π) :
    ((group atoms m).map fun σ => σ.trans π).Perm (group atoms m) := by
  have inj : Function.Injective (fun σ : Equiv.Perm I => σ.trans π) := by
    intro σ τ e
    exact Equiv.ext fun i => π.injective (congrArg (fun p : Equiv.Perm I => p i) e)
  apply (List.perm_ext_iff_of_nodup ((group_nodup full m).map inj) (group_nodup full m)).mpr
  intro σ
  simp only [List.mem_map,mem_group full]
  constructor
  · rintro ⟨τ,p,rfl⟩
    exact p.trans h
  intro p
  exact ⟨σ.trans π.symm,p.trans h.symm,Equiv.ext fun i => π.apply_symm_apply (σ i)⟩

theorem table_perm (x y : XYZ I → ℝ) (h : orbit m false x = orbit m false y) :
    (table atoms m x).Perm (table atoms m y) := by
  obtain ⟨π,p,R,b,d,e⟩ := orbit_proper_iff.mp h
  have eq : values atoms x = fun σ => values atoms y (σ.trans π) := by
    funext σ
    apply (shape_iff atoms full _ _).mpr
    exact ⟨R,b,d,fun i => e (σ i)⟩
  rw [table_map,table_map,eq]
  simpa only [List.map_map,Function.comp_def] using
    (reindex full m π p).map (values atoms y)

theorem table_hit (x y : XYZ I → ℝ)
    (h : ∀ row ∈ table atoms m x, row ∈ table atoms m y) :
    orbit m false x = orbit m false y := by
  rw [table_map,table_map] at h
  have mem := h _ (List.mem_map_of_mem (f := values atoms x)
    ((mem_group full m _).mpr (Allowed.refl m)))
  obtain ⟨π,hπ,e⟩ := List.mem_map.mp mem
  exact orbit_proper_iff.mpr ⟨π,(mem_group full m _).mp hπ,(shape_iff atoms full _ _).mp e.symm⟩

assert_kernel_only table_length
assert_kernel_only row_length
assert_kernel_only same_iff
assert_kernel_only mem_group
assert_kernel_only group_nodup
assert_kernel_only reindex
assert_kernel_only table_perm
assert_kernel_only table_hit

#guard (group [true,false,false] ⟨fun _ => 0,fun _ _ => 0⟩).length == 2
#guard (group [true,false,false] ⟨fun b => if b then 1 else 0,fun _ _ => 0⟩).length == 1

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
