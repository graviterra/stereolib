import TetraStereo.Gaussian.HatArithmeticFinite
import TetraStereo.Gaussian.HatOperations
import TetraStereo.Gaussian.HatReadout

/-!
# Graviterra — exact denominator clearing for all arithmetic graphs

No lift of a vector-space basis of the quotient is required. On each
finite stage use the square-root bound for the first projection of a graph.
The denominator is a central integral sequence, invertible in the quotient.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

structure Dyadic (S : System) (N : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < N n
  free : ∀ n, Free (N n) (S.V n)

def HasGraph (T : Space S → Space S) : Prop := Named {u : Bool → Space S | T (u false) = u true}

def Slow (S : System) (N j : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (j n : ℝ) / (N n : ℝ)) (along S) (𝓝 0)

def powers (S : System) (j : ℕ → ℕ) : Operators S := fun n => scale (S.V n) (j n)

def digits (j : ℕ → ℕ) : ℕ → ℤ := fun n => ↑((2:ℕ)^(j n))

lemma power_eq (S : System) (j : ℕ → ℕ) :
    liftEnd S (powers S j) = scalarSeq S (digits j) := by
  change _ = liftEnd S (fun n => ((digits j n : ℤ) : AddMonoid.End (S.V n)))
  unfold digits powers scale
  simp only [Int.cast_natCast]

def firstEquiv (P : Label S Bool) (n : ℕ) :
    push (reindex S (fun _ : Unit => false)) P n ≃ (first (P n)).range where
  toFun x := ⟨x.val (),by
    obtain ⟨z,hz,he⟩ := x.property
    exact ⟨⟨z,hz⟩,congrFun he ()⟩⟩
  invFun x := ⟨fun _ => x.val,by
    obtain ⟨z,hz⟩ := x.property
    exact ⟨z.val,z.property,funext fun _ => hz⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem defect_limit (P : Label S Bool) {T : Space S → Space S}
    (h : hat P = {u | T (u false) = u true}) :
    Tendsto (fun n => defect (P n)) (along S) (𝓝 0) := by
  let p := fun _ : Unit => false
  let Q := push (reindex S p) P
  have he : hat Q = hat (⊤ : Label S Unit) := by
    unfold Q
    rw [hat_top,hat_push _ (reindex_ok S p),h]
    apply eq_univ_of_forall
    intro u
    exact ⟨fun i => cond i (T (u ())) (u ()),rfl,rfl⟩
  have hd : dim Q = 1 := by rw [dim_eq_hat he,dim_top]; simp
  have ht : Tendsto (fun n => size (S.V n) (first (P n)).range) (along S) (𝓝 1) := by
    rw [← hd]
    exact (dim_tendsto Q).congr fun n => size_congr _ (firstEquiv P n)
  simpa only [defect,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub ht

theorem slow_bijective (d : Dyadic S N) {j : ℕ → ℕ} (hj : Slow S N j) :
    Function.Bijective (scalarSeq S (digits j)) := by
  rw [← power_eq]
  apply liftEnd_bijective
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
    (fun _ => size_nonneg _ _) (fun n => ?_)
  have hp : 0 < (N n:ℝ) := by exact_mod_cast d.pos n
  rw [le_div_iff₀ hp,mul_comm]
  exact (d.free n).scale_size _

theorem clear (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T) :
    ∃ (j : ℕ → ℕ) (B : Operators S), Slow S N j ∧
      ∀ x, scalarSeq S (digits j) (T x) = liftEnd S B x := by
  obtain ⟨P,hP⟩ := ht
  have he : Tendsto (fun n => Real.sqrt (defect (P n))) (along S) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (defect_limit P hP).sqrt
  choose j H g hg using fun n => (d.free n).relation (d.pos n) (P n)
  have hj : Slow S N j := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
    have hp : 0 < (N n:ℝ) := by exact_mod_cast d.pos n
    rw [div_le_iff₀ hp,mul_comm]
    exact (hg n).1
  have hH : Tendsto (fun n => size (S.V n) (H n)) (along S) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => size_nonneg _ _) (fun n => (hg n).2.2.1)
  let B : Operators S := fun n => (second (P n)).comp (g n)
  refine ⟨j,B,hj,fun x => ?_⟩
  rw [scalarSeq_commute S _ (T := T) (show HasGraph T from ⟨P,hP⟩),← power_eq]
  obtain ⟨f,rfl⟩ := onto S x
  let z : Bundle S Bool := fun n w => (g n (f n w)).val
  have hz : vector S Bool z ∈ hat P := ⟨z,fun n w => (g n (f n w)).property,rfl⟩
  rw [hP] at hz
  have eq : liftEnd S (powers S j) (realize S f) = vector S Bool z false := by
    let r : Raw S := fun n w => scale (S.V n) (j n) (f n w) - z n w false
    let v : ∀ n, Ω S n → H n := fun n w => ⟨r n w,(hg n).2.2.2 (f n w)⟩
    have hr : Tiny S r := (tiny_range S v hH).observe fun _ _ _ h => congrArg Subtype.val h
    exact (realizes_eq S (fun n w => powers S j n (f n w)) (fun n w => z n w false)).mpr hr
  rw [eq]
  exact hz

theorem graph_iff (d : Dyadic S N) (T : Space S → Space S) :
    HasGraph T ↔ ∃ (j : ℕ → ℕ) (B : Operators S), Slow S N j ∧
      ∀ x, scalarSeq S (digits j) (T x) = liftEnd S B x := by
  refine ⟨clear d,?_⟩
  rintro ⟨j,B,hj,h⟩
  have e : {u : Bool → Space S | T (u false) = u true} =
      {u | liftEnd S B (u false) = liftEnd S (powers S j) (u true)} := by
    ext u
    rw [mem_setOf_eq,mem_setOf_eq,← h,power_eq]
    exact (slow_bijective d hj).1.eq_iff.symm
  unfold HasGraph
  rw [e]
  exact named_equation S _ _

#print axioms defect_limit
#print axioms slow_bijective
#print axioms clear
#print axioms graph_iff

end Graviterra.Hat.Arithmetic
