import TetraStereo.Combinatorics.UniversalMolResonancePhaseMultiplicity

/-!
# Eigenspaces at equal leg and intertriangle exchange

The four-state and five-state counts in the open cone do not decide
the plane z = x. Here the cubic singlet and quartic triplet determinants
share a factor. The first coordinate detects every solution in each
of their magnetic copies at energy A − s for s ≥ 0.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
open private Solves assembly assembly_mem from TetraStereo.Combinatorics.UniversalMolResonancePhaseMultiplicity
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

theorem seam_factor (x y s : ℝ) :
    P x y x s = (s+y)*(s^2+4*x*s+3*x^2+x*y-y^2) ∧
    Q x y x s = (s+2*x+y)*P x y x s := by
  unfold Q P R a b d r
  constructor <;> ring

private theorem scalar_mode (M : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode M E ↔ E = M 0 0 := by
  rw [mode_iff_det,Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

/-- For each projection of every occupied block, one coordinate is free. -/
def seamBlocks (u : ℝ) (k : Block) : Prop :=
  k = 0 ∧ 0 ≤ u ∨ (k = 2 ∨ k = 7) ∧ u ≤ 0

instance (u : ℝ) (k : Block) : Decidable (seamBlocks u k) := by
  unfold seamBlocks
  infer_instance

theorem seam_modes (x y s u : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h0 : s = 0 ↔ 0 ≤ u) (hp : P x y x s = 0 ↔ u ≤ 0) (k : Block) :
    Mode (matrices x y x k) (A x y x - s) ↔ seamBlocks u k := by
  by_cases k0 : k = 0
  · subst k
    rw [scalar_mode]
    have eq : matrices x y x 0 (0 : Fin 1) (0 : Fin 1) = A x y x := by
      norm_num [matrices,cx,cy,cz,A]; ring
    rw [eq,sub_eq_self,h0]
    simp [seamBlocks,show (0 : Block) ≠ 2 by decide,show (0 : Block) ≠ 7 by decide]
  by_cases k2 : k = 2
  · subst k
    change Mode (n := 3) _ _ ↔ _
    rw [mode_iff_det]
    change shiftedDet (n := 3) (matrices x y x 2) (A x y x - s) = 0 ↔ _
    rw [det_P,hp]
    simp [seamBlocks,show (2 : Block) ≠ 0 by decide]
  by_cases k7 : k = 7
  · subst k
    change Mode (n := 4) _ _ ↔ _
    rw [mode_iff_det]
    change shiftedDet (n := 4) (matrices x y x 7) (A x y x - s) = 0 ↔ _
    rw [det_Q,diagonal x y x s hy hx rfl hs,hp]
    simp [seamBlocks,show (7 : Block) ≠ 0 by decide]
  apply iff_of_false _ (by simp [seamBlocks,k0,k2,k7])
  intro m
  by_cases k6 : k = 6
  · subst k
    change Mode (n := 2) _ _ at m
    rw [mode_iff_det,Matrix.det_fin_two] at m
    norm_num [A,matrices,cx,cy,cz,Matrix.one_apply] at m
    linarith only [m,sq_nonneg s,mul_nonneg hs hx.le,sq_pos_of_pos hx]
  fin_cases k <;> first | contradiction | (rw [scalar_mode] at m; norm_num [matrices,cx,cy,cz,A] at m; linarith)

private theorem seam_simple2 (x y s : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (v : Fin 3 → ℝ) (eq : Solves (n := 3) (matrices x y x 2) (A x y x - s) v)
    (zero : v 0 = 0) : v = 0 := by
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  simp only [matrices,cx,cy,cz,Fin.sum_univ_succ,
    show (2 : Fin 3) = Fin.succ 1 by rfl,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ] at e0 e1 e2
  norm_num [A,zero] at e0 e1 e2
  have v1 : v 1 = 0 := by
    rcases (add_nonneg hy hs).eq_or_lt with e|e
    · have y0 : y = 0 := by linarith
      have s0 : s = 0 := by linarith
      rw [y0,s0] at e2
      apply (mul_eq_zero.mp _).resolve_left hx.ne'
      linarith only [e0,e2]
    apply (mul_eq_zero.mp _).resolve_left e.ne'
    linarith only [e0,e1]
  have v2 : v 2 = 0 := by
    rw [v1] at e0
    apply (mul_eq_zero.mp _).resolve_left hx.ne'
    linarith only [e0]
  funext i
  fin_cases i <;> first | exact zero | exact v1 | exact v2

private theorem seam_simple7 (x y s : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (v : Fin 4 → ℝ) (eq : Solves (n := 4) (matrices x y x 7) (A x y x - s) v)
    (zero : v 0 = 0) : v = 0 := by
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  have e3 := eq 3
  simp only [matrices,cx,cy,cz,Fin.sum_univ_succ,
    show (3 : Fin 4) = Fin.succ 2 by rfl,show (2 : Fin 4) = Fin.succ 1 by rfl,
    show (2 : Fin 3) = Fin.succ 1 by rfl,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ] at e0 e1 e2 e3
  norm_num [A,zero] at e0 e1 e2 e3
  change x * 12 / 36 * v 2 + x * 4 / 36 * v 3 = 0 at e0
  simp only [show (Fin.succ (2:Fin 3)) = 3 by rfl] at e1 e2 e3
  have v2 : v 2 = 0 := by
    rcases (add_nonneg hy hs).eq_or_lt with e|e
    · have y0 : y = 0 := by linarith
      have s0 : s = 0 := by linarith
      rw [y0,s0] at e1 e3
      apply (mul_eq_zero.mp _).resolve_left hx.ne'
      linarith only [e0,e1,e3]
    have v12 : v 1 + v 2 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left e.ne'
      linarith only [e0,e1,e2]
    have n : 0 < 2*x+y+s := by linarith
    apply (mul_eq_zero.mp _).resolve_left n.ne'
    linarith only [e0,e1,congrArg (fun t => (4*x/3+y+s)*t) v12]
  have v3 : v 3 = 0 := by
    rw [v2] at e0
    apply (mul_eq_zero.mp _).resolve_left hx.ne'
    linarith only [e0]
  have v1 : v 1 = 0 := by
    rw [v2,v3] at e1
    have pos : 0 < 4*x/3+y+s := by linarith
    apply (mul_eq_zero.mp _).resolve_left pos.ne'
    linarith only [e1]
  funext i
  fin_cases i <;> first | exact zero | exact v1 | exact v2 | exact v3

private def firstIndex (k : Block) : Fin (dim k) :=
  ⟨0, by fin_cases k <;> decide⟩

private theorem seam_simple (x y s u : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h0 : s = 0 ↔ 0 ≤ u) (hp : P x y x s = 0 ↔ u ≤ 0)
    (k : Block) (v : Fin (dim k) → ℝ)
    (eq : Solves (matrices x y x k) (A x y x - s) v)
    (zero : v (firstIndex k) = 0) : v = 0 := by
  by_contra nv
  have active := (seam_modes x y s u hx hy hs h0 hp k).mp ⟨v,nv,eq⟩
  rcases active with ⟨rfl,_⟩ | ⟨rfl|rfl,_⟩
  · apply nv
    funext i
    have hi : i = firstIndex 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact zero
  · exact nv (seam_simple2 x y s hx hy hs v eq zero)
  · exact nv (seam_simple7 x y s hx hy hs v eq zero)

private theorem seam_extend (x y s u : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h0 : s = 0 ↔ 0 ≤ u) (hp : P x y x s = 0 ↔ u ≤ 0) (k : Block) (t : ℝ)
    (off : ¬ seamBlocks u k → t = 0) :
    ∃ v, Solves (matrices x y x k) (A x y x - s) v ∧ v (firstIndex k) = t := by
  by_cases ok : seamBlocks u k
  · obtain ⟨v,nv,ev⟩ := (seam_modes x y s u hx hy hs h0 hp k).mpr ok
    have nz : v (firstIndex k) ≠ 0 := fun z => nv (seam_simple _ _ _ _ hx hy hs h0 hp k v ev z)
    refine ⟨fun i => t / v (firstIndex k) * v i,?_,div_mul_cancel₀ t nz⟩
    intro i
    rw [← mul_assoc, mul_comm (A x y x - s),mul_assoc,← ev]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ⟨0,by intro i; simp,(off ok).symm⟩

abbrev SeamCopies (u : ℝ) := {p : Copy // seamBlocks u p.1}

private def seamCoordinate (x y s u : ℝ) :
    space x y x (A x y x - s) →ₗ[ℝ] (SeamCopies u → ℝ) where
  toFun v p := assembly.symm v.val ⟨p.val,firstIndex p.val.1⟩
  map_add' := by intro v w; funext p; simp
  map_smul' := by intro t v; funext p; simp

private theorem seam_bijective (x y s u : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h0 : s = 0 ↔ 0 ≤ u) (hp : P x y x s = 0 ↔ u ≤ 0) :
    Function.Bijective (seamCoordinate x y s u) := by
  let E := A x y x - s
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have eq := (assembly_mem x y x E (assembly.symm v.val)).mp
      (by rw [assembly.apply_symm_apply]; exact v.property)
    apply Subtype.ext
    apply assembly.symm.injective
    change assembly.symm v.val = assembly.symm 0
    rw [map_zero]
    funext i
    let w := fun j => assembly.symm v.val ⟨i.1,j⟩
    by_cases ok : seamBlocks u i.1.1
    · have zero : w (firstIndex i.1.1) = 0 := congrFun hv ⟨i.1,ok⟩
      exact congrFun (seam_simple x y s u hx hy hs h0 hp _ w (eq i.1) zero) i.2
    have off : w = 0 := by
      by_contra nw
      exact ok ((seam_modes x y s u hx hy hs h0 hp _).mp ⟨w,nw,eq i.1⟩)
    exact congrFun off i.2
  · intro f
    let g := fun p : Copy => if ok : seamBlocks u p.1 then f ⟨p,ok⟩ else 0
    choose v sol coord using fun p : Copy =>
      seam_extend x y s u hx hy hs h0 hp p.1 (g p) (fun hn => by simp [g,hn])
    let c : Idx → ℝ := fun i => v i.1 i.2
    have mem := (assembly_mem x y x E c).mpr sol
    refine ⟨⟨assembly c,mem⟩,?_⟩
    funext p
    change assembly.symm (assembly c) ⟨p.val,firstIndex p.val.1⟩ = f p
    rw [assembly.symm_apply_apply]
    exact (coord p.val).trans (by simp [g,p.property])

theorem seam_count (x y s u : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h0 : s = 0 ↔ 0 ≤ u) (hp : P x y x s = 0 ↔ u ≤ 0) :
    Module.finrank ℝ (space x y x (A x y x - s)) =
      if u < 0 then 4 else if u = 0 then 5 else 1 := by
  let e := LinearEquiv.ofBijective _ (seam_bijective x y s u hx hy hs h0 hp)
  rw [e.finrank_eq,Module.finrank_pi]
  unfold SeamCopies
  rw [Fintype.card_subtype]
  rcases lt_trichotomy u 0 with neg|eq|pos
  · simp only [seamBlocks,neg.le,not_le.mpr neg,and_true,and_false,false_or,neg,if_true]
    decide +kernel
  · subst u
    simp only [seamBlocks,le_rfl,and_true,lt_self_iff_false,if_false,if_true]
    decide +kernel
  · simp only [seamBlocks,pos.le,not_le.mpr pos,pos.ne',and_true,and_false,or_false,
      not_lt.mpr pos.le,if_false]
    decide +kernel

assert_kernel_only seam_count
assert_kernel_only seam_factor
assert_kernel_only seam_modes
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
