import TetraStereo.Engine.RingRotorSplitStorageUpdate

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (u : Phase ι)

abbrev Record (ι : Type*) := ℕ → ι → ℝ

def pack (m : ℕ) (w : Kicks ι) (t : ι × ℕ) : ℝ :=
  if t.2 < m then S.positions u w t.2 t.1 else w t

lemma pack_meas (hm : S.Regular) (m : ℕ) : Measurable (pack S u m) := by
  have h := S.measurable_positions u hm
  refine measurable_pi_lambda _ fun i => ?_
  unfold pack
  split <;> fun_prop

lemma causal (w v : Kicks ι) (m : ℕ) (h : ∀ i n, n < m → v (i,n) = w (i,n)) :
    S.orbit u v m = S.orbit u w m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Schedule.orbit,ih (fun i n hn => h i n (Nat.lt_succ_of_lt hn)),
      show (fun i => v (i,m)) = (fun i => w (i,m)) from funext fun i => h i m (by omega)]

/-- Replace any finite bath prefix by the actual post-step positions. Doing this
from the last row to the first row only requires affine replacement conditional
on the earlier kicks, even for Borel forces coupling all coordinates. -/
theorem pack_class [Finite ι] (hm : S.Regular) (m : ℕ) :
    Class ((white (ι × ℕ)).map (pack S u m)) (white (ι × ℕ)) := by
  classical
  letI := Fintype.ofFinite ι
  induction m with
  | zero =>
    have e : pack S u 0 = id := by ext; simp [pack]
    rw [e,Measure.map_id]
    exact Class.self _
  | succ m ih =>
    let I := Finset.univ.image (fun i : ι => (i,m))
    have mem (j : ι × ℕ) : j ∈ I ↔ j.2 = m := by rcases j with ⟨i,n⟩; simp [I,eq_comm]
    let T := fun w : Kicks ι => fun t : ι × ℕ => S.positions u w t.2 t.1
    have hT : Measurable T := by
      have h := S.measurable_positions u hm
      unfold T
      fun_prop
    let F := fun w : Kicks ι => fun t => if t ∈ I then T w t else w t
    have hF : Measurable F := by
      refine measurable_pi_lambda _ fun i => ?_
      unfold F
      split <;> fun_prop
    have hc : Class ((white (ι × ℕ)).map F) (white (ι × ℕ)) := by
      apply replace_block I T hT
      rintro ⟨i,n⟩ hi w
      have he : n = m := (mem _).mp hi
      subst n
      let z := S.orbit u w m
      refine ⟨z.1 i + S.a m * S.speed m z i + S.b m * (S.decay i m * S.speed m z i),
        S.b m * S.noise i m,mul_ne_zero (S.hb _) (S.hn _ _),?_⟩
      intro v hv
      have he := causal S u w v m (fun j k hk => hv _ (mt (mem (j,k)).mp hk.ne))
      simp only [T,Schedule.positions,Schedule.orbit,Schedule.step,he,z]
      ring
    have he : pack S u (m+1) = pack S u m ∘ F := by
      funext w t
      by_cases ht : t.2 < m
      · have he := causal S u w (F w) (t.2+1)
          (fun i n hn => by have hx : n ≠ m := by omega
                            simp [F,mem,hx])
        simp [pack,ht,Nat.lt_succ_of_lt ht,Schedule.positions,he]
      · simp only [Function.comp_apply,pack,if_neg ht,F,mem,T]
        split <;> split <;> first | rfl | omega
    rw [he,← Measure.map_map (pack_meas S u hm m) hF]
    exact (hc.push (pack_meas S u hm m)).via ih

assert_kernel_only pack_class
end TetraStereo.Engine.RingSaddle.Split.Storage
