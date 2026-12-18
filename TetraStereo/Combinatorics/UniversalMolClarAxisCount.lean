import TetraStereo.Combinatorics.UniversalMolClarConfinement

/-! # Counting one-axis solutions as physical density operators

Fixing a nonzero corner amplitude removes precisely a global phase.
Every admissible polynomial gives a physical solution and conversely.
The resulting count is a power of two, with exponent bounded by the
number of logical sites. The pure singlet rival need not be supplied
as a vector in the code.
-/
namespace TetraStereo.Clar.Quantum
open Finset MvPolynomial Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] {n : ℕ}

omit [DecidableEq J] in
theorem parts_bound {z : J → ℂ} {p : Poly J} (h : Split z p n) (t : Thin p) :
    n ≤ Fintype.card J := by
  obtain ⟨f,hf,sep⟩ := h.parts t
  have occurs (i : Fin n) : ∃ j, j ∈ (f i).vars := by
    by_contra! no
    have e : f i = 1 := by
      apply MvPolynomial.funext
      intro y
      rw [onVars (p := f i) (g := y) (h := z) (fun j hj => (no j hj).elim),
        show eval z (f i) = 1 from (hf i).1,map_one]
    exact (hf i).2.1 (by rw [e,map_one])
  choose a ha using occurs
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (ha i) (eq.symm ▸ ha j)
  simpa using Fintype.card_le_of_injective a inj

def anchored (x : Spin J) (v : Spin J → ℂ) := C (v x)⁻¹ * chart v
def recoverVec (c : ℂ) (p : Poly J) : Spin J → ℂ := fun z => c * eval (corner z) p

theorem anchor_base {x : Spin J} {v : Spin J → ℂ} (h : v x ≠ 0) :
    Based (corner x) (anchored x v) := by simp [Based,anchored,chart_corner,h]
theorem anchor_thin (x : Spin J) (v : Spin J → ℂ) : Thin (anchored x v) :=
  fun i => (degreeOf_C_mul_le ..).trans (chart_thin v i)

theorem recover_chart (c : ℂ) {p : Poly J} (t : Thin p) :
    chart (recoverVec c p) = C c * p := by
  conv_rhs => rw [← chart_onto (p := C c * p) (fun i => (degreeOf_C_mul_le ..).trans (t i))]
  congr 1
  funext y
  simp [recoverVec]

theorem recover_same {x : Spin J} {v : Spin J → ℂ} {p : Poly J} (h : v x ≠ 0)
    (t : Thin p) (e : Same p (anchored x v)) :
    Same (chart v) (chart (recoverVec (v x) p)) := by
  intro z hz
  have eq := e z hz
  simp only [anchored,map_mul,eval_C,map_inv₀] at eq
  rw [recover_chart _ t,map_mul,eval_C,map_mul,mul_mul_mul_comm,eq]
  have cn := (map_ne_zero (starRingEnd ℂ)).mpr h
  field_simp

theorem anchor_same {v w : Spin J → ℂ} (x : Spin J) (h : Same (chart v) (chart w)) :
    Same (anchored x w) (anchored x v) := by
  intro y hy
  have eq := h _ (in_grid x)
  rw [chart_corner,chart_corner] at eq
  simp only [anchored,map_mul,eval_C,map_inv₀]
  rw [mul_mul_mul_comm,← mul_inv,← h y hy,← eq,mul_mul_mul_comm (v x)⁻¹,← mul_inv]

theorem recover_gram {v w : Spin J → ℂ} {x : Spin J} (ne : v x ≠ 0)
    (h : Same (chart v) (chart w)) :
    gram (vector (recoverVec (v x) (anchored x w))) = gram (vector w) := by
  have eq := h _ (in_grid x)
  rw [chart_corner,chart_corner] at eq
  have nw : w x ≠ 0 := by
    intro z
    rw [z,zero_mul] at eq
    exact mul_ne_zero ne ((map_ne_zero (starRingEnd ℂ)).mpr ne) eq
  funext a b
  simp only [gram,vector,Fin.sum_univ_one,recoverVec,anchored,map_mul,eval_C,chart_corner,map_inv₀]
  have cw := (map_ne_zero (starRingEnd ℂ)).mpr nw
  field_simp
  linear_combination (conj (w a) * w b) * eq

theorem recover_inj {p q : Poly J} {x : Spin J} {c : ℂ} (nc : c ≠ 0)
    (bp : Based (corner x) p) (bq : Based (corner x) q) (tp : Thin p) (tq : Thin q)
    (eq : gram (vector (recoverVec c p)) = gram (vector (recoverVec c q))) : p = q := by
  have h : (fun z => eval (corner z) p) = (fun z => eval (corner z) q) := by
    funext y
    have e := congrFun (congrFun eq x) y
    unfold Based at bp bq
    simp only [gram,vector,Fin.sum_univ_one,recoverVec,bp,bq,mul_one] at e
    exact mul_left_cancel₀ nc (mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr nc) e)
  rw [← chart_onto tp,← chart_onto tq,h]

def AxisFiber (A : Ens (Lab J D) 1) (R : Obs (Lab J D)) :=
  ∃ B : Ens (Lab J D) 1, Singlet B ∧ SameZ A B ∧ gram B = R

def candidate (D : Type*) [Fintype D] (c : ℂ) (p : Poly J) :=
  gram (prepare D (vector (recoverVec c p)))

theorem axis_count_at {x : Spin J} {v : Spin J → ℂ} (D : Type*) [Fintype D] [DecidableEq D]
    (ne : v x ≠ 0) (split : Split (corner x) (anchored x v) n) :
    ∃ S : Finset (Obs (Lab J D)), S.card = 2^n ∧
      ∀ R, R ∈ S ↔ AxisFiber (prepare D (vector v)) R := by
  obtain ⟨s,card,spec⟩ := xz_fiber (in_grid x) (anchor_thin _ _) split
  refine ⟨s.image (candidate D (v x)),?_,?_⟩
  · rw [card_image_of_injOn,card]
    intro p hp q hq e
    obtain ⟨bp,tp,_⟩ := (spec p).mp hp
    obtain ⟨bq,tq,_⟩ := (spec q).mp hq
    exact recover_inj ne bp bq tp tq ((prepare_inj ..).mp e)
  · intro R
    rw [mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨_,tp,sp⟩ := (spec p).mp hp
      exact ⟨_,singlet _,same_chart_iff.mpr (recover_same ne tp sp),rfl⟩
    · rintro ⟨B,hB,e,rfl⟩
      obtain ⟨w,rfl,hw⟩ := confine_pure.mp ⟨hB,e⟩
      have eq := hw _ (in_grid x)
      rw [chart_corner,chart_corner] at eq
      have nw : w x ≠ 0 := by
        intro z
        rw [z,zero_mul] at eq
        exact mul_ne_zero ne ((map_ne_zero (starRingEnd ℂ)).mpr ne) eq
      exact ⟨anchored x w,(spec _).mpr ⟨anchor_base nw,anchor_thin _ _,anchor_same x hw⟩,
        (prepare_inj ..).mpr (recover_gram ne hw)⟩

theorem axis_count {v : Spin J → ℂ} (D : Type*) [Fintype D] [DecidableEq D] (ne : v ≠ 0) :
    ∃ n ≤ Fintype.card J, ∃ S : Finset (Obs (Lab J D)), S.card = 2^n ∧
      ∀ R, R ∈ S ↔ AxisFiber (prepare D (vector v)) R := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨n,h⟩ := split_exists (anchor_base (x := x) (v := v) hx)
  exact ⟨n,parts_bound h (anchor_thin _ _),axis_count_at D hx h⟩

assert_kernel_only parts_bound
assert_kernel_only axis_count_at
assert_kernel_only axis_count
end
end TetraStereo.Clar.Quantum
