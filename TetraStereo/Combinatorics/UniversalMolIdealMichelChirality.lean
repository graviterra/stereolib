import TetraStereo.Combinatorics.UniversalMolIdealMichelVolume
import TetraStereo.Combinatorics.UniversalMolIdealMichelScore

/-!
# Chirality of the carbon polygon in the three-table family

We allow all cyclic changes of origin and both directions of traversal.
An improper isometry reverses every oriented tetrahedral volume. The
sixteen consecutive signs leave just one possible reversing permutation.
That permutation exchanges even and odd edges. The length score therefore
has to vanish. For this family its vanishing also supplies the symmetry.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
open HexagonStrip
noncomputable section

abbrev Polygon := Fin 16 → V

def order (a : Fin 16) (rev : Bool) (i : Fin 16) := if rev then a-i else a+i

def improper (g : V → V) : Prop :=
  Isometry g ∧ ∀ x y z w, Three.vol (g x) (g y) (g z) (g w) = -Three.vol x y z w

def Achiral (f : Polygon) : Prop :=
  ∃ a rev g, improper g ∧ ∀ i, g (f i) = f (order a rev i)

def localVol (f : Polygon) (i : Fin 16) :=
  det (bond f i) (bond f (i+1)) (bond f (i+2))

def Pattern (f : Polygon) := ∀ i, 0 < (hand i : ℝ) * localVol f i

theorem blend_pattern {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) : Pattern (blend r t p) := by
  intro i
  simp only [localVol,blend_bond]
  exact volume_triangle hr ht hp sum i

private def start (a : Fin 16) (rev : Bool) (i : Fin 16) :=
  if rev then a-i-3 else a+i

private theorem candidates : ∀ (a : Fin 16) (rev : Bool),
    (∀ i, hand i ≠ hand (start a rev i)) → a = 0 ∧ rev = true := by
  decide +kernel

private theorem back (x y z w : V) :
    Three.vol w z y x = Three.vol x y z w := by
  simp [Three.vol,det]
  ring

theorem tetrad (f : Polygon) (i : Fin 16) :
    localVol f i = Three.vol (f i) (f (i+1)) (f (i+2)) (f (i+3)) := by
  simp only [localVol,bond,Three.vol,add_assoc,show (1:Fin 16)+1 = 2 by decide,
    show (2:Fin 16)+1 = 3 by decide]

private theorem relabel (f : Polygon) (a : Fin 16) (rev : Bool) (i : Fin 16) :
    Three.vol (f (order a rev i)) (f (order a rev (i+1))) (f (order a rev (i+2)))
      (f (order a rev (i+3))) = localVol f (start a rev i) := by
  rw [tetrad]
  cases rev
  · simp [start,order,add_assoc]
  simp only [start,order,if_true]
  rw [back]
  congr 2 <;> abel

theorem only_reversal {f : Polygon} (pat : Pattern f) {a : Fin 16} {rev : Bool} {g : V → V}
    (iso : improper g) (h : ∀ i, g (f i) = f (order a rev i)) : a = 0 ∧ rev = true := by
  apply candidates
  intro i he
  have n := iso.2 (f i) (f (i+1)) (f (i+2)) (f (i+3))
  simp only [h,relabel,← tetrad] at n
  have t := pat (start a rev i)
  rw [← he,n,mul_neg] at t
  exact (not_lt.mpr (pat i).le) (neg_pos.mp t)

private def other : Equiv (Fin 16) (Fin 16) where
  toFun i := -(i+1)
  invFun i := -(i+1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem zero_of_achiral {f : Polygon} (pat : Pattern f) (ah : Achiral f) : score f = 0 := by
  obtain ⟨a,rev,g,iso,h⟩ := ah
  obtain ⟨rfl,rfl⟩ := only_reversal pat iso h
  simp only [order,if_true,zero_sub] at h
  have len (i : Fin 16) : ‖bond f (other i)‖ = ‖bond f i‖ := by
    change ‖f (-(i+1)+1) - f (-(i+1))‖ = ‖f (i+1)-f i‖
    rw [show -(i+1)+1 = -i by abel,← h,← h,← dist_eq_norm,iso.1.dist_eq,dist_comm,dist_eq_norm]
  have opposite : ∀ i, weight (other i) = -weight i := by decide +kernel
  have e : score f = -(score f) := by
    unfold score
    conv_lhs => rw [← Equiv.sum_comp other]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [len,opposite,Int.cast_neg,neg_mul]
  linarith

def reflection (x : V) : V := !₂[x 0,x 1,-x 2]

theorem reflection_improper : improper reflection := by
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply,PiLp.inner_apply]
    simp [Fin.sum_univ_succ,reflection]
    ring
  intro x y z w
  simp [Three.vol,det,reflection]
  ring

theorem mirror_achiral {f : Polygon} (h : MirrorSymmetric f) : Achiral f := by
  refine ⟨0,true,reflection,reflection_improper,?_⟩
  intro i
  simp only [order,if_true,zero_sub]
  ext j
  have e := h (-i) j
  rw [neg_neg] at e
  rw [e]
  fin_cases j <;> rfl

theorem achiral_iff {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) :
    Achiral (blend r t p) ↔ score (blend r t p) = 0 := by
  refine ⟨zero_of_achiral (blend_pattern hr ht hp sum),fun h => ?_⟩
  exact mirror_achiral ((zero_iff_mirror hr ht hp sum).mp h)

theorem locus {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) :
    Achiral (blend r t p) ↔ p = r := by
  rw [achiral_iff hr ht hp sum,(score_sign hr ht hp sum).2.1]

assert_kernel_only blend_pattern
assert_kernel_only only_reversal
assert_kernel_only zero_of_achiral
assert_kernel_only reflection_improper
assert_kernel_only mirror_achiral
assert_kernel_only achiral_iff
assert_kernel_only locus
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
