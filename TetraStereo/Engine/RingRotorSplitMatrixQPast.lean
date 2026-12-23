import TetraStereo.Engine.RingRotorSplitMatrixQStep

/-! # Each grid increment is independent of the entire padded rational past -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Grid

def pad (I : Finset ℕ) (v : I → ℝ) (i : ℕ) :=
  if h : i ∈ I then v ⟨i,h⟩ else 0

@[fun_prop] theorem pad_meas (I : Finset ℕ) : Measurable (pad I) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ I
  · simpa only [pad,dif_pos h] using
      (measurable_pi_apply (⟨i,h⟩ : I) : Measurable (fun v : I → ℝ => v ⟨i,h⟩))
  · simp only [pad,dif_neg h]
    exact measurable_const

theorem independent {n : ℕ} {s t : ℚ} (hs : 0 ≤ s) (hn : s.den ≤ n)
    (ht : s ≤ t) (hm : t.den ≤ n) :
    IndepFun (fun x (r : Iic s) => x r.val) (fun x => x t - x s)
      (law n : Measure (ℚ → ℝ)) := by
  let I := Finset.range (node n s)
  let J := Finset.Ico (node n s) (node n t)
  have hd : Disjoint I J := by
    rw [Finset.disjoint_left]
    exact fun i hi hj => (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hj).1
  let F := fun (x : ℚ → ℝ) (r : Iic s) => x r.val
  let G := fun (x : ℚ → ℝ) => x t - x s
  let f := fun (v : I → ℝ) => F (sample n (pad I v))
  let g := fun (v : J → ℝ) => ∑ j ∈ J, pad J v j
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hf : Measurable f := hF.comp ((sample_meas n).comp (pad_meas I))
  have hg : Measurable g := by unfold g; fun_prop
  have he : F ∘ sample n = f ∘ (fun (x : ℕ → ℝ) (i : I) => x i) := by
    funext x r
    simp only [Function.comp_apply,f,F,sample]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi : j ∈ I := Finset.mem_range.mpr
      ((Finset.mem_range.mp hj).trans_le (before hs hn r.property))
    simp [pad,hi]
  have hk : G ∘ sample n = g ∘ (fun (x : ℕ → ℝ) (i : J) => x i) := by
    funext x
    simp only [Function.comp_apply,G,g,difference hs ht hm]
    exact Finset.sum_congr rfl fun i (hi : i ∈ J) => by simp [pad,hi]
  have hi : IndepFun (F ∘ sample n) (G ∘ sample n) (white n) := by
    rw [he,hk]
    exact ((rows n).indepFun_finset I J hd (fun j => measurable_pi_apply j)).comp hf hg
  change IndepFun F G ((white n).map (sample n))
  rw [indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable,
    Measure.map_map (hF.prodMk hG) (sample_meas n),Measure.map_map hF (sample_meas n),
    Measure.map_map hG (sample_meas n)]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hF.comp (sample_meas n)).aemeasurable
    (hG.comp (sample_meas n)).aemeasurable).mp hi

assert_kernel_only pad_meas
assert_kernel_only independent

end Grid
end TetraStereo.Engine.RingSaddle.Wiener
