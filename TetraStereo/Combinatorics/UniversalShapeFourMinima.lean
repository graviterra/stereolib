import TetraStereo.Combinatorics.UniversalShapeFour
import TetraStereo.Combinatorics.UniversalShapeMinima

/-!
# Exact local decisions using four entries per site

The full and short lists can use very different numerical radii. A
compactness argument transfers a sufficiently small ball between them.
Only admissible target centres need the noncollinear angle. A competitor
may even be degenerate. No transfer of a specified wall radius is claimed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open Universal Universal.Energy HexagonCage Set Filter Topology

variable {I : Type}

namespace Shape

/-- A proper motion preserves every feature value. -/
def Invariant (fs : List (Expr (Coord I))) : Prop :=
  ∀ y z, Proper (decode y) (decode z) → fs.map (Expr.eval y) = fs.map (Expr.eval z)

theorem Invariant.delta_eq {fs : List (Expr (Coord I))} (h : Invariant fs)
    (x : Coord I → ℝ) {y z} (m : Proper (decode y) (decode z)) :
    delta fs x y = delta fs x z := by
  have ev := List.map_inj_left.mp (h y z m)
  unfold delta
  apply congrArg List.sum
  rw [List.map_inj_left]
  intro d hd
  rw [ev d hd]

/-- Anchor distances yield compactness. The zero set at x is the only
place where the two tests for being the same shape need to agree. -/
theorem refine_radius {fs gs : List (Expr (Coord I))} (hf : Invariant fs) (hg : Invariant gs)
    (a : I) (radial : ∀ i, pairSquare i a ∈ gs) (x : Coord I → ℝ)
    (tight : ∀ y, delta gs x y = 0 → delta fs x y = 0) (r : ℝ) (pos : 0 < r) :
    ∃ s > 0, ∀ y, delta gs x y < s → delta fs x y < r := by
  let K := {y | decode y a = 0 ∧ delta gs x y ≤ 1} ∩ {y | r ≤ delta fs x y}
  have compact : IsCompact K := (compact_radials gs a radial x 1).inter_right
    (isClosed_le continuous_const (continuous_delta fs x))
  have anchor (y : Coord I → ℝ) : ∃ u, decode u a = 0 ∧ Proper (decode u) (decode y) := by
    refine ⟨encode (fun i => decode y i - decode y a),?_⟩
    rw [decode_encode]
    exact ⟨sub_self _,LinearIsometryEquiv.refl ℝ _,decode y a,fun _ _ _ => rfl,
      fun i => sub_add_cancel _ _⟩
  have place {y} (lo : delta gs x y ≤ 1) (hi : r ≤ delta fs x y) :
      ∃ u ∈ K, delta gs x u = delta gs x y := by
    obtain ⟨u,zero,m⟩ := anchor y
    exact ⟨u,⟨⟨zero,by rwa [hg.delta_eq x m]⟩,by
      change r ≤ delta fs x u
      rwa [hf.delta_eq x m]⟩,hg.delta_eq x m⟩
  by_contra! bad
  obtain ⟨y,ly,ny⟩ := bad 1 one_pos
  obtain ⟨v,mv,_⟩ := place ly.le ny
  obtain ⟨z,hz,best⟩ := compact.exists_isMinOn ⟨v,mv⟩ (continuous_delta gs x).continuousOn
  have good : 0 < delta gs x z := by
    apply lt_of_le_of_ne (delta_nonneg _ _ _)
    intro zero
    exact pos.not_ge ((show r ≤ delta fs x z from hz.2).trans_eq (tight z zero.symm))
  obtain ⟨u,lu,nu⟩ := bad _ good
  obtain ⟨w,mw,ew⟩ := place (lu.le.trans hz.1.2) nu
  exact lu.not_ge ((best mw).trans_eq ew)

private theorem transfer {fs gs : List (Expr (Coord I))} (hf : Invariant fs) (hg : Invariant gs)
    (a : I) (radial : ∀ i, pairSquare i a ∈ gs)
    {A T : (Coord I → ℝ) → Prop} {E : (Coord I → ℝ) → ℝ}
    (same : ∀ x, A x → T x → ∀ y, delta fs x y = 0 ↔ delta gs x y = 0)
    {req : Request} (kind : req = .localMin ∨ req = .strictShapeMin) :
    Criterion A T E (delta fs) req → Criterion A T E (delta gs) req := by
  rintro ⟨x,r,pos,ax,tx,low⟩
  have eq := same x ax tx
  obtain ⟨s,ps,inside⟩ := refine_radius hf hg a radial x (fun y => (eq y).mpr) r pos
  refine ⟨x,s,ps,ax,tx,fun y ay => ?_⟩
  have bound := low y ay
  rcases kind with rfl|rfl
  · exact fun ly => bound (inside y ly)
  intro ly
  obtain ⟨le,only⟩ := bound (inside y ly)
  exact ⟨le,fun e => (eq y).mp (only e)⟩

theorem replace (fs gs : List (Expr (Coord I))) (hf : Invariant fs) (hg : Invariant gs)
    (a : I) (rf : ∀ i, pairSquare i a ∈ fs) (rg : ∀ i, pairSquare i a ∈ gs)
    {A T : (Coord I → ℝ) → Prop} {E : (Coord I → ℝ) → ℝ}
    (same : ∀ x, A x → T x → ∀ y, delta fs x y = 0 ↔ delta gs x y = 0)
    {req : Request} (kind : req = .localMin ∨ req = .strictShapeMin) :
    Criterion A T E (delta fs) req ↔ Criterion A T E (delta gs) req :=
  ⟨transfer hf hg a rg same kind,transfer hg hf a rf
    (fun x ax tx y => (same x ax tx y).symm) kind⟩

end Shape

variable (atoms : List I) (full : ∀ i, i ∈ atoms) (a b c : I)
  (A T : (Coord I → ℝ) → Prop) (E : (Coord I → ℝ) → ℝ)
  (hA : ∀ y z, Proper (decode y) (decode z) → (A y ↔ A z))
  (hE : ∀ y z, Proper (decode y) (decode z) → A y → E y = E z)
  (good : ∀ x, A x → T x → angleOK a b c (decode x))

include full

theorem delta_shape4_zero (x y : Coord I → ℝ) (ok : angleOK a b c (decode x)) :
    delta (shape4 atoms a b c) x y = 0 ↔ Proper (decode x) (decode y) := by
  rw [delta_eq_zero,shape4_iff atoms full a b c x y ok]

theorem compact_shape4 (x : Coord I → ℝ) (r : ℝ) :
    IsCompact {y | decode y a = 0 ∧ delta (shape4 atoms a b c) x y ≤ r} :=
  compact_radials _ a (shape4_radial atoms full a b c) x r

include good in
theorem shape4_replace {req : Request} (kind : req = .localMin ∨ req = .strictShapeMin) :
    Criterion A T E (delta (shape4 atoms a b c)) req ↔
      Criterion A T E (delta (shape atoms)) req := by
  have inv4 : Shape.Invariant (shape4 atoms a b c) := fun y z m =>
    (shape4_equal atoms full a b c y z).mpr (proper_sameFour m a b c)
  have inv : Shape.Invariant (shape atoms) := fun y z m => (shape_iff atoms full y z).mpr m
  refine Shape.replace _ _ inv4 inv a (shape4_radial atoms full a b c)
    (fun i => pairSquare_mem atoms full i a) ?_ kind
  intro x ax tx y
  rw [delta_shape4_zero atoms full a b c x y (good x ax tx),delta_shape_zero atoms full]

include hA hE good

theorem shape4_local_iff : Criterion A T E (delta (shape4 atoms a b c)) .localMin ↔
    ∃ x, A x ∧ T x ∧ IsLocalMinOn E {y | A y} x := by
  rw [shape4_replace atoms full a b c A T E good (.inl rfl),shape_local_iff atoms full A T E hA hE]

theorem shape4_strict_iff : Criterion A T E (delta (shape4 atoms a b c)) .strictShapeMin ↔
    ∃ x, A x ∧ T x ∧ IsLocalMinOn E {y | A y} x ∧
      ∀ᶠ y in 𝓝[{y | A y}] x, E x = E y → Proper (decode x) (decode y) := by
  rw [shape4_replace atoms full a b c A T E good (.inr rfl),shape_strict_iff atoms full A T E hA hE]

assert_kernel_only Shape.refine_radius
assert_kernel_only Shape.replace
assert_kernel_only compact_shape4
assert_kernel_only shape4_replace
assert_kernel_only shape4_local_iff
assert_kernel_only shape4_strict_iff

end TetraStereo.Combinatorics.UniversalStereo
