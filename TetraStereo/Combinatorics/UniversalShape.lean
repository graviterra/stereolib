import TetraStereo.Combinatorics.UniversalShapeRigid
import TetraStereo.Combinatorics.UniversalStereo

/-!
# A polynomial coordinate list for proper-motion classes

Use all squared pair distances and the signed volume determinants of
triples relative to the first listed site. A full list may contain
duplicates or be empty. Neither injective positions nor independence of
the chosen differences is assumed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open Universal UniversalCarbon HexagonStrip HexagonCage

variable {I : Type}

def pairSquare (i j : I) : Expr (Coord I) :=
  sqExpr (minus (position i) (position j))

def anchoredVolume (a i j k : I) : Expr (Coord I) :=
  detExpr (minus (position i) (position a)) (minus (position j) (position a))
    (minus (position k) (position a))

@[simp] theorem eval_pairSquare (ρ : Coord I → ℝ) (i j : I) :
    (pairSquare i j).eval ρ = ‖decode ρ i - decode ρ j‖^2 := by
  simp [pairSquare,decode]

@[simp] theorem eval_anchoredVolume (ρ : Coord I → ℝ) (a i j k : I) :
    (anchoredVolume a i j k).eval ρ = volumeAt a (decode ρ) i j k := by
  simp [anchoredVolume,volumeAt,decode]

def shape (atoms : List I) : List (Expr (Coord I)) :=
  ((atoms.product atoms).map fun ij => pairSquare ij.1 ij.2) ++
    match atoms with
    | [] => []
    | a :: _ =>
      (atoms.product (atoms.product atoms)).map fun t => anchoredVolume a t.1 t.2.1 t.2.2

theorem pairSquare_mem (atoms : List I) (full : ∀ i, i ∈ atoms) (i j : I) :
    pairSquare i j ∈ shape atoms :=
  List.mem_append_left _ (List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨full i,full j⟩,rfl⟩)

theorem anchoredVolume_mem (a : I) (tail : List I) (full : ∀ i, i ∈ a :: tail) (i j k : I) :
    anchoredVolume a i j k ∈ shape (a :: tail) :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(i,j,k),
    List.mem_product.mpr ⟨full i,List.mem_product.mpr ⟨full j,full k⟩⟩,rfl⟩)

/-- Equality of all evaluated polynomial entries is exactly congruence
by a determinant-preserving linear isometry and a translation. -/
theorem shape_iff (atoms : List I) (full : ∀ i, i ∈ atoms) (ρ σ : Coord I → ℝ) :
    (shape atoms).map (Expr.eval ρ) = (shape atoms).map (Expr.eval σ) ↔
      Proper (decode ρ) (decode σ) := by
  rw [List.map_inj_left]
  cases atoms with
  | nil =>
    exact ⟨fun _ => ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,
      fun i => (List.not_mem_nil (full i)).elim⟩,fun _ _ he => (List.not_mem_nil he).elim⟩
  | cons a tail =>
    rw [← sameShape_iff a]
    constructor
    · intro h
      constructor
      · intro i j
        simpa only [eval_pairSquare] using h _ (pairSquare_mem _ full i j)
      intro i j k
      simpa only [eval_anchoredVolume] using h _ (anchoredVolume_mem a tail full i j k)
    rintro ⟨dist,vol⟩ e he
    rw [shape,List.mem_append] at he
    rcases he with he|he
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp he
      simpa only [eval_pairSquare] using dist i j
    obtain ⟨⟨i,j,k⟩,_,rfl⟩ := List.mem_map.mp he
    simpa only [eval_anchoredVolume] using vol i j k

theorem shape_encode_iff (atoms : List I) (full : ∀ i, i ∈ atoms) (p q : I → V) :
    (shape atoms).map (Expr.eval (encode p)) = (shape atoms).map (Expr.eval (encode q)) ↔
      Proper p q := by rw [shape_iff atoms full,decode_encode,decode_encode]

assert_kernel_only eval_pairSquare
assert_kernel_only eval_anchoredVolume
assert_kernel_only shape_iff
assert_kernel_only shape_encode_iff

end TetraStereo.Combinatorics.UniversalStereo
