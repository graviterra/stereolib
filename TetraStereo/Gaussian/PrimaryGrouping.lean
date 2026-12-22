import TetraStereo.Gaussian.PrimaryWeighted
import TetraStereo.Gaussian.PrimaryDensities

/-!
# Graviterra — grouping coefficient rows by their dimensions

An arbitrary family of coefficient systems with measurable dimension
fibres and an integrable nonnegative density reduces to a finite mixture.
We use one representative of each attained pair of dimensions, even when
the base space is uncountable. Neither rows nor basis choices require
a measurable selection.
-/

noncomputable section
namespace Graviterra.Primary.Minimum.Rows
open MeasureTheory Module
variable {B K I J X : Type*} [Field B] [Field K] [Algebra B K] [Fintype I] [Fintype J]
  [MeasurableSpace X] {μ : Measure X} {a : I → K}

abbrev Key (B K I J : Type*) [Field B] [Field K] [Fintype I] [Fintype J] :=
  Fin (finrank B (J → I → B) + 1) × Fin (finrank K (J → K) + 1)

def key (q : Rows a B J) : Key B K I J :=
  (⟨finrank B q.old,Nat.lt_succ_of_le q.old.finrank_le⟩,
   ⟨finrank K q.new,Nat.lt_succ_of_le q.new.finrank_le⟩)

theorem data_eq {q r : Rows a B J} (e : q.key = r.key) :
    q.oldFree = r.oldFree ∧ q.newFree = r.newFree := by
  have h : finrank B q.old = finrank B r.old := congrArg (fun x => x.1.val) e
  have h' : finrank K q.new = finrank K r.new := congrArg (fun x => x.2.val) e
  simp only [oldFree,newFree,h,h',and_self]

def group (ρ : X → Rows a B J) (m : Density μ)
    (meas : ∀ j, MeasurableSet {x | (ρ x).key = j}) :
    Mixture a B J (∫ x, (ρ x).oldFree * m.val x ∂μ) (∫ x, (ρ x).newFree * m.val x ∂μ) := by
  classical
  let S := Set.range (fun x => (ρ x).key)
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let idx := fun x => e ⟨(ρ x).key,⟨x,rfl⟩⟩
  have reps : ∀ i : Fin n, ∃ x : X, (ρ x).key = (e.symm i).val :=
    fun i => (e.symm i).property
  choose rep hrep using reps
  let slice := fun i : Fin n => {x | (ρ x).key = (e.symm i).val}
  have mem (i : Fin n) (x : X) : x ∈ slice i ↔ idx x = i := by
    rw [show idx x = e ⟨(ρ x).key,⟨x,rfl⟩⟩ from rfl,Equiv.apply_eq_iff_eq_symm_apply]
    rw [Subtype.ext_iff]
    rfl
  let w := fun i : Fin n => (slice i).indicator m.val
  have int (i : Fin n) : Integrable (w i) μ := m.int.indicator (meas _)
  have sum (b : Rows a B J → ℝ) (hb : ∀ p q, key p = key q → b p = b q) :
      (∫ x, b (ρ x) * m.val x ∂μ) =
        ∑ i : Fin n, b (ρ (rep i)) * ∫ x, w i x ∂μ := by
    have point (x : X) : b (ρ x) * m.val x =
        ∑ i : Fin n, b (ρ (rep i)) * w i x := by
      rw [Finset.sum_eq_single (idx x)]
      · have h := (mem (idx x) x).mpr rfl
        rw [hb (ρ x) (ρ (rep (idx x))) (Eq.trans h (hrep _).symm),
          show w (idx x) x = m.val x from Set.indicator_of_mem h _]
      · intro i _ hi
        have h := mt (mem i x).mp (Ne.symm hi)
        rw [show w i x = 0 from Set.indicator_of_notMem h _,mul_zero]
      exact fun h => (h (Finset.mem_univ _)).elim
    simp_rw [point]
    rw [integral_finset_sum _ (fun i _ => (int i).const_mul _)]
    simp_rw [integral_const_mul]
  refine ⟨n,fun i => ρ (rep i),fun i => ∫ x, w i x ∂μ,?_,
    sum oldFree (fun _ _ h => (data_eq h).1),sum newFree (fun _ _ h => (data_eq h).2)⟩
  intro i
  exact integral_nonneg (Set.indicator_nonneg (fun x _ => m.nonneg x))

theorem integral_bound (ρ : X → Rows a B J) (m : Density μ)
    (meas : ∀ j, MeasurableSet {x | (ρ x).key = j}) (ha : LinearIndependent B a) :
    (Fintype.card I : ℝ) * (∫ x, (ρ x).newFree * m.val x ∂μ) ≤
      ∫ x, (ρ x).oldFree * m.val x ∂μ := by
  let M := group ρ m meas
  apply (congrArg (fun z => (Fintype.card I:ℝ) * z) M.new).trans_le
  apply le_trans _ M.old.symm.le
  exact weighted _ M.row M.mass ha (fun i _ => M.nonneg i)

end Graviterra.Primary.Minimum.Rows

#print axioms Graviterra.Primary.Minimum.Rows.group
#print axioms Graviterra.Primary.Minimum.Rows.integral_bound
