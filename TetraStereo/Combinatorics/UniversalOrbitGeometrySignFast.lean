import TetraStereo.Combinatorics.UniversalOrbitGeometrySignGraph

/-!
# A sign formula by quadratic edge queries and cubic Boolean closure

One endpoint query per ordered component pair and per parity suffices.
After the flags are filled, the weighted matrix solver constructs the
bits. Its cost bound counts the comparisons on the finite graph,
separately from algebraic decision, chart construction and formula
emission.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open UniversalStereo
variable {α I : Type} {n : ℕ}

def region (P : Panel α n) (d : Fin n → Bool) :=
  Formula.any (List.finRange n) fun i => if d i then P i else .bot

theorem region_iff (P : Panel α n) (d : Fin n → Bool) (x : α → ℝ) :
    (region P d).Holds x ↔ ∃ i, d i = true ∧ (P i).Holds x := by
  simp only [region,Formula.holds_any,List.mem_finRange,true_and]
  apply exists_congr
  intro i
  cases e : d i <;> simp

variable {D : Set (XYZ I → ℝ)} {P : Panel (XYZ I) n} {m : Marking I} {E : Edges n}
  {d : Fin n → Bool} {x y : XYZ I → ℝ} {i j : Fin n}

theorem Covers.region_constant (c : Covers D P) (d : Fin n → Bool) (p : JoinedIn D x y) :
    (region P d).Holds x → (region P d).Holds y := by
  rw [region_iff,region_iff]
  rintro ⟨k,h,ok⟩
  exact ⟨k,h,c.follow ok p⟩

theorem Matches.region_cell (e : Matches m P E) (a : good E d) (h : (P i).Holds x) :
    (region P d).Holds x ↔ d i = true := by
  rw [region_iff]
  constructor
  · rintro ⟨k,b,g⟩
    exact ((a i k).1 ((e.direct i k).mpr ⟨x,x,h,g,rfl⟩)).trans b
  exact fun b => ⟨i,b,h⟩

theorem Matches.paint_region [LocPathConnectedSpace D] (e : Matches m P E)
    (c : Covers D P) (a : good E d) :
    Pseudoscalar m D (paint (region P d)) := by
  constructor
  · exact continuous_of_components fun u v p => (paint_same _ v u).mpr
      ⟨c.region_constant d p,c.region_constant d p.symm⟩
  · intro u hu v hv eq
    obtain ⟨i,hi⟩ := c.cover u hu
    obtain ⟨j,hj⟩ := c.cover v hv
    rw [paint_same,e.region_cell a hi,e.region_cell a hj,
      (a i j).1 ((e.direct i j).mpr ⟨u,v,hi,hj,eq⟩)]
  intro u hu v hv eq
  obtain ⟨i,hi⟩ := c.cover u hu
  obtain ⟨j,hj⟩ := c.cover v hv
  have ne := (a j i).2 ((e.mirror j i).mpr ⟨v,u,hj,hi,eq⟩)
  rw [paint_flip,e.region_cell a hi,e.region_cell a hj]
  revert ne
  cases d i <;> cases d j <;> simp

theorem Matches.bits_exist (e : Matches m P E) (c : Covers D P)
    {f : (XYZ I → ℝ) → ℝ} (a : Pseudoscalar m D f) (nz : ∀ x ∈ D, f x ≠ 0) :
    ∃ d, good E d := by
  classical
  let d (k : Fin n) := decide (∃ u, (P k).Holds u ∧ 0 < f u)
  have pos {k} {u} (h : (P k).Holds u) : d k = true ↔ 0 < f u := by
    simp only [d,decide_eq_true_iff]
    constructor
    · rintro ⟨v,hv,t⟩
      exact same_sign a.continuous nz (c.join hv h) t
    exact fun t => ⟨u,h,t⟩
  refine ⟨d,fun i j => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨u,v,hu,hv,eq⟩ := (e.direct i j).mp hit
    rw [Bool.eq_iff_iff,pos hu,pos hv,a.invariant _ (c.member hu) _ (c.member hv) eq]
  intro hit
  obtain ⟨u,v,hu,hv,eq⟩ := (e.mirror i j).mp hit
  rw [ne_eq,Bool.eq_iff_iff,pos hu,pos hv,a.reverse _ (c.member hv) _ (c.member hu) eq]
  rcases lt_or_gt_of_ne (nz v (c.member hv)) with h|h <;> simp [h,h.not_gt]

def selection (P : Panel α n) (E : Edges n) :=
  (assign E).map fun v => region P (Gauge.bits v)

theorem selection_some [LocPathConnectedSpace D] (e : Matches m P E) (c : Covers D P)
    {q : Formula (XYZ I)} (ok : selection P E = some q) : Pseudoscalar m D (paint q) := by
  obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact e.paint_region c (assign_some h)

theorem selection_iff [LocPathConnectedSpace D] (e : Matches m P E) (c : Covers D P) :
    (selection P E).isSome = true ↔ ∃ f, Pseudoscalar m D f ∧ ∀ x ∈ D, f x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp h
    refine ⟨_,selection_some e c hq,fun u _ => ?_⟩
    rcases paint_unit q u with eq|eq <;> simp [eq]
  rintro ⟨f,a,nz⟩
  rw [selection,Option.isSome_map,assign_iff]
  exact e.bits_exist c a nz

variable [DecidableEq I]

def fast (atoms : List I) (m : Marking I) (φ : Formula (XYZ I)) :=
  let P := panel (coordinates atoms) (locusF atoms m φ)
  selection P (graph atoms m P)

variable [Fintype I] {atoms : List I} (full : ∀ i, i ∈ atoms) (m : Marking I)
  (φ : Formula (XYZ I))
include full

theorem chart : Covers (locus m (domain φ)) (panel (coordinates atoms) (locusF atoms m φ)) := by
  rw [← locusF_domain full m φ]
  exact panel_covers (covers_coordinates _ full) _

theorem fast_some {q : Formula (XYZ I)} (ok : fast atoms m φ = some q) :
    Pseudoscalar m (locus m (domain φ)) (paint q) ∧
      ∀ x, paint q x = 1 ∨ paint q x = -1 := by
  haveI := locus_locPath full m φ
  exact ⟨selection_some (graph_matches full m _) (chart full m φ) ok,paint_unit q⟩

theorem fast_iff : (fast atoms m φ).isSome = true ↔
    ∃ f, Pseudoscalar m (locus m (domain φ)) f ∧ ∀ x ∈ locus m (domain φ), f x ≠ 0 := by
  haveI := locus_locPath full m φ
  exact selection_iff (graph_matches full m _) (chart full m φ)

theorem fast_none :
    fast atoms m φ = none ↔ ∃ x, Walk m (locus m (domain φ)) x false x true := by
  haveI := locus_locPath full m φ
  simpa using ((fast_iff full m φ).trans sheet_criterion).not

assert_kernel_only region_iff
assert_kernel_only Covers.region_constant
assert_kernel_only Matches.region_cell
assert_kernel_only Matches.paint_region
assert_kernel_only Matches.bits_exist
assert_kernel_only selection_some
assert_kernel_only selection_iff
assert_kernel_only chart
assert_kernel_only fast_some
assert_kernel_only fast_iff
assert_kernel_only fast_none

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
