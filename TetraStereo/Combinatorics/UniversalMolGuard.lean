import TetraStereo.Combinatorics.UniversalMolGuardGeometry

/-! # Compiling a straight-line graph embedding into segment tests

One orientation per positive-order bond, one order per pair of disjoint
endpoint sets. A singleton segment represents a third atom. This is a
zero-thickness graph condition, independent of any metric contact law.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolGuard
open TetraStereo.OneCenter HexagonStrip MolQuery MolDecalin
open private reverse turn distinct from TetraStereo.Combinatorics.UniversalMolClearanceSite

abbrev Edge (m : RawMolecule) := Fin m.atomCount × Fin m.atomCount

def edges (m : RawMolecule) : List (Edge m) :=
  (List.finRange m.atomCount).flatMap fun (a : Fin m.atomCount) =>
    ((List.finRange m.atomCount).filter fun (b : Fin m.atomCount) =>
      decide (a < b ∧ 0 < m.bondOrder a b)).map (fun b => (a,b))

def siteRows (m : RawMolecule) (es : List (Edge m)) : Rows m :=
  es.flatMap fun e =>
    ((List.finRange m.atomCount).filter fun c =>
      decide (e.1 ≠ c ∧ e.2 ≠ c)).map fun c => .disjoint e.1 e.2 c c

def pairRows (m : RawMolecule) (es : List (Edge m)) : Rows m :=
  es.flatMap fun e =>
    (es.filter fun f =>
      decide (e.1 < f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)).map
        fun f => .disjoint e.1 e.2 f.1 f.2

def rows (m : RawMolecule) : Rows m :=
  let es := edges m
  siteRows m es ++ pairRows m es

theorem mem_edges (m : RawMolecule) (a b : Fin m.atomCount) :
    (a,b) ∈ edges m ↔ a < b ∧ 0 < m.bondOrder a b := by
  simp [edges]

private theorem swap {a b c d : V} (h : Separated a b c d) : Separated c d a b :=
  fun s t hs ht eq => h t s ht hs eq.symm

private theorem rev {a b c d : V} (h : Separated a b c d) : Separated b a c d := by
  intro s t hs ht eq
  apply h (1-s) t (turn hs) ht
  change along a b (1-s) = _
  rw [← reverse b a s]
  exact eq

private theorem site {a b c : V} :
    Separated a b c c ↔ ∀ s ∈ Set.Icc (0:ℝ) 1, along a b s ≠ c := by
  constructor
  · intro h s hs
    simpa [along] using h s 0 hs ⟨le_rfl,zero_le_one⟩
  intro h s t hs _ eq
  exact h s hs (by simpa [along] using eq)

theorem sites_iff (m : RawMolecule) (p : PointMap m) :
    (∀ c ∈ siteRows m (edges m), c.Holds p) ↔ Sites m p := by
  simp only [siteRows,List.forall_mem_flatMap,List.forall_mem_map,Prod.forall,mem_edges,
    List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,and_imp,Constraint.Holds]
  constructor
  · intro f a b ab c ac bc
    rcases lt_or_gt_of_ne (distinct ab) with lt|gt
    · exact site.mp (f a b lt ab c ac bc)
    exact site.mp (rev (f b a gt ((m.bondOrder_symm a b) ▸ ab) c bc ac))
  exact fun h a b _ ab c ac bc => site.mpr (h a b ab c ac bc)

theorem pairs_iff (m : RawMolecule) (p : PointMap m) :
    (∀ c ∈ pairRows m (edges m), c.Holds p) ↔ Pairs m p := by
  simp only [pairRows,List.forall_mem_flatMap,List.forall_mem_map,Prod.forall,
    List.mem_filter,mem_edges,decide_eq_true_eq,and_imp,Constraint.Holds]
  constructor
  · intro f
    have ordered (a b c d : Fin m.atomCount) (lt : a < b) (ab : 0 < m.bondOrder a b)
        (lt' : c < d) (cd : 0 < m.bondOrder c d)
        (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
        Separated (p a) (p b) (p c) (p d) := by
      rcases lt_or_gt_of_ne ac with u|v
      · exact f a b lt ab c d lt' cd u ad bc bd
      exact swap (f c d lt' cd a b lt ab v bc.symm ad.symm bd.symm)
    have left (a b c d : Fin m.atomCount) (lt : a < b) (ab : 0 < m.bondOrder a b)
        (cd : 0 < m.bondOrder c d)
        (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
        Separated (p a) (p b) (p c) (p d) := by
      rcases lt_or_gt_of_ne (distinct cd) with u|v
      · exact ordered a b c d lt ab u cd ac ad bc bd
      exact swap (rev (ordered d c a b v ((m.bondOrder_symm c d) ▸ cd)
        lt ab ad.symm bd.symm ac.symm bc.symm))
    intro a b ab c d cd ac ad bc bd
    rcases lt_or_gt_of_ne (distinct ab) with u|v
    · exact left a b c d u ab cd ac ad bc bd
    exact rev (left b a c d v ((m.bondOrder_symm a b) ▸ ab) cd bc bd ac ad)
  exact fun h a b _ ab c d _ cd ac ad bc bd => h a b ab c d cd ac.ne ad bc bd

theorem rows_iff (m : RawMolecule) (p : PointMap m) (inj : Function.Injective p) :
    (∀ c ∈ rows m, c.Holds p) ↔ Embedded m p := by
  simp only [rows,List.forall_mem_append,sites_iff,pairs_iff,embedded_iff,inj,true_and]

assert_kernel_only mem_edges
assert_kernel_only sites_iff
assert_kernel_only pairs_iff
assert_kernel_only rows_iff

end TetraStereo.Combinatorics.UniversalStereo.MolGuard
