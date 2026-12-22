import TetraStereo.Gaussian.HatArithmeticOrder
import TetraStereo.Gaussian.HatArithmeticDistance

/-!
# Graviterra — the truncated valuation is the intrinsic rank defect

Compute values on scalar fractions from any cleared numerator. The resulting
function is independent of all representatives. Multiplication adds values
up to the absorbing level one and addition satisfies the valuation inequality.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Set Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def value (T : Space S → Space S) := 1 - imageRank T

lemma Slow.add {j k : ℕ → ℕ} (hj : Slow S N j) (hk : Slow S N k) : Slow S N (j+k) := by
  unfold Slow at *
  simpa only [Pi.add_apply,Nat.cast_add,add_div,add_zero] using hj.add hk

lemma digits_add (j k : ℕ → ℕ) : digits (j+k) = digits j * digits k := by
  ext i
  simp only [digits,Pi.add_apply,Pi.mul_apply,pow_add,Nat.cast_mul]

theorem scalar_value_limit (d : Dyadic S N) (a : ℕ → ℤ) :
    Tendsto (fun i => truncated (N i) (a i)) (along S) (𝓝 (value (scalarSeq S a))) := by
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have he : value (scalarSeq S a) = weight {x | liftEnd S A x = 0} :=
    sub_eq_iff_eq_add.mpr ((operator_nullity S A).symm.trans (add_comm _ _))
  rw [he]
  exact (kernel_limit S A).congr fun i => (d.free i).scalar_exact (d.pos i) _

theorem value_limit (d : Dyadic S N) {T : Space S → Space S} {j : ℕ → ℕ} {a : ℕ → ℤ}
    (hj : Slow S N j) (he : ∀ x, scalarSeq S (digits j) (T x) = scalarSeq S a x) :
    Tendsto (fun i => truncated (N i) (a i)) (along S) (𝓝 (value T)) := by
  have hf : Fraction N T := ⟨j,a,hj,he⟩
  have hr : imageRank T = imageRank (scalarSeq S a) :=
    changeInput (slow_bijective d hj).2 (right_clear (hf.named d) he)
  unfold value
  rw [hr]
  exact scalar_value_limit d a

theorem value_bounds (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    0 ≤ value T ∧ value T ≤ 1 := by
  obtain ⟨j,a,hj,he⟩ := ht
  have h := value_limit d hj he
  refine ⟨ge_of_tendsto' h (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    le_of_tendsto' h (fun i => ?_)⟩
  exact (div_le_one (Nat.cast_pos.mpr (d.pos i))).mpr (Nat.cast_le.mpr (bits_le _ _))

theorem value_zero (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    value T = 0 ↔ Bijective T := by
  obtain ⟨j,a,hj,he⟩ := ht
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have h : Tendsto (fun i => size (S.V i) (A i).ker) (along S) (𝓝 (value T)) :=
    (value_limit d hj he).congr fun i => ((d.free i).scalar_exact (d.pos i) _).symm
  have hs := slow_bijective d hj
  have ha : ⇑(liftEnd S A) = scalarSeq S (digits j) ∘ T := (funext he).symm
  constructor
  · intro hz
    rw [hz] at h
    have hA := (liftEnd_bijective_iff S A).mpr h
    rw [ha] at hA
    refine ⟨fun x y hxy => hA.1 (congrArg (scalarSeq S (digits j)) hxy),fun y => ?_⟩
    obtain ⟨x,hx⟩ := hA.2 (scalarSeq S (digits j) y)
    exact ⟨x,hs.1 hx⟩
  intro hb
  have hA : Bijective (liftEnd S A) := by rw [ha]; exact hs.comp hb
  exact tendsto_nhds_unique h ((liftEnd_bijective_iff S A).mp hA)

theorem value_one (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    value T = 1 ↔ T = 0 := by
  obtain ⟨j,a,hj,he⟩ := ht
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have h : value T = 1 - weight (range (liftEnd S A)) :=
    tendsto_nhds_unique (value_limit d hj he) (scalar_value_limit d a)
  have hz : weight (range (liftEnd S A)) = 0 ↔ liftEnd S A = 0 := by
    constructor
    · intro h0
      apply (liftEnd_zero_iff S A).mpr
      rw [← h0]
      exact image_limit _ _
    intro h0
    exact tendsto_nhds_unique (image_limit S A) ((liftEnd_zero_iff S A).mp h0)
  rw [h,sub_eq_self,hz]
  constructor
  · intro hA
    funext x
    apply (slow_bijective d hj).1
    rw [he,Pi.zero_apply,map_zero]
    exact DFunLike.congr_fun hA x
  intro hT
  apply AddMonoidHom.ext
  intro x
  change scalarSeq S a x = 0
  rw [← he,hT,Pi.zero_apply,map_zero]

theorem value_mul (d : Dyadic S N) {T U : Space S → Space S}
    (ht : Fraction N T) (hu : Fraction N U) :
    value (T ∘ U) = min 1 (value T + value U) := by
  have ht' := ht.named d
  obtain ⟨j,a,hj,ha⟩ := ht
  obtain ⟨k,b,hk,hb⟩ := hu
  have he (x) : scalarSeq S (digits (j+k)) (T (U x)) = scalarSeq S (a*b) x := by
    rw [digits_add,map_mul,map_mul]
    change scalarSeq S (digits j) (scalarSeq S (digits k) (T (U x))) =
      scalarSeq S a (scalarSeq S b x)
    rw [scalarSeq_commute S _ ht',hb,ha]
  have h := value_limit d (T := T ∘ U) (hj.add hk) he
  exact tendsto_nhds_unique h ((tendsto_const_nhds (x := (1:ℝ))).min
    ((value_limit d hj ha).add (value_limit d hk hb)) |>.congr fun i =>
      (truncated_mul (d.pos i) _ _).symm)

theorem value_add (d : Dyadic S N) {T U : Space S → Space S}
    (ht : Fraction N T) (hu : Fraction N U) :
    min (value T) (value U) ≤ value (T + U) := by
  obtain ⟨j,a,hj,ha⟩ := ht
  obtain ⟨k,b,hk,hb⟩ := hu
  have ht' (x) : scalarSeq S (digits (j+k)) (T x) = scalarSeq S (digits k * a) x := by
    rw [digits_add,mul_comm,map_mul,map_mul]
    exact congrArg (scalarSeq S (digits k)) (ha x)
  have hu' (x) : scalarSeq S (digits (j+k)) (U x) = scalarSeq S (digits j * b) x := by
    rw [digits_add,map_mul,map_mul]
    exact congrArg (scalarSeq S (digits j)) (hb x)
  have he (x) : scalarSeq S (digits (j+k)) ((T+U) x) =
      scalarSeq S (digits k * a + digits j * b) x := by
    rw [Pi.add_apply,map_add,ht',hu',map_add]
    rfl
  have h := hj.add hk
  exact le_of_tendsto_of_tendsto' ((value_limit d h ht').min (value_limit d h hu'))
    (value_limit d h he) (fun i => truncated_add _ _ _)

#print axioms value_limit
#print axioms value_bounds
#print axioms value_zero
#print axioms value_one
#print axioms value_mul
#print axioms value_add

end Graviterra.Hat.Arithmetic
