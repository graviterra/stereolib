import TetraStereo.Engine.RingRotorSplitStorageMatch

/-! # Separate row and coordinate replacements for position prefixes and errors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι J : Type*}

def putRow (n : ℕ) (x : Kicks ι × (ι → ℝ)) (j : ι × ℕ) :=
  if j.2 ≠ n then x.1 j else x.2 j.1

lemma put_meas (n : ℕ) : Measurable (putRow (ι := ι) n) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold putRow
  split <;> fun_prop

theorem match_rows (s : Finset ℕ) (R : ℕ → (ι → ℝ) → (ι → ℝ) → Prop)
    (h : ∀ j ∈ s, Match (white ι) (R j)) :
    Match (white (ι × ℕ)) (fun x y => (∀ j ∈ s, R j (unpack x j) (unpack y j)) ∧
      ∀ j ∉ s, unpack x j = unpack y j) := by
  refine splice _ _ (fun j w => unpack w j) putRow put_meas ?_ ?_ ?_ s R h
  · intro n
    refine resample _ _ _ _ (white_row n) (by unfold unpack; fun_prop) (put_meas n) ?_
    have he : (fun x : Kicks ι × Kicks ι => putRow n (x.1,unpack x.2 n)) =
        refresh (fun j : ι × ℕ => j.2 ≠ n) := by
      funext x j
      rcases j with ⟨i,m⟩
      by_cases h : m = n <;> simp [putRow,refresh,unpack,h]
    rw [he]
    exact redraw _
  · intro n x u
    funext i
    simp [unpack,putRow]
  · intro n m h x u
    funext i
    simp [unpack,putRow,h]

lemma fresh (P : J → Prop) [DecidablePred P] :
    let μ := Measure.infinitePi (fun _ : J => unitLaw)
    (μ.prod μ).map (refresh P) = μ := by
  intro μ
  apply Measure.eq_infinitePi
  intro s t ht
  have he : (refresh P) ⁻¹' (Set.pi s t) =
      (Set.pi (s.filter P) t) ×ˢ (Set.pi (s.filter (fun i => ¬ P i)) t) := by
    ext w
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_filter,refresh]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi.2] using h i hi.1,
        fun i hi => by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨ha,hb⟩ i hi
      split
      · exact ha _ ⟨hi,by assumption⟩
      · exact hb _ ⟨hi,by assumption⟩
  unfold μ
  rw [Measure.map_apply (refresh_meas P) (.pi s.countable_toSet fun i _ => ht i),
    he,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i),Finset.prod_filter_mul_prod_filter_not]

theorem match_errors (s : Finset (ι × ℕ)) (R : ι × ℕ → ℝ → ℝ → Prop)
    (h : ∀ j ∈ s, Match unitLaw (R j)) :
    Match (draws ι) (fun x y => (∀ j ∈ s, R j (x j) (y j)) ∧
      ∀ j ∉ s, x j = y j) := by
  classical
  let put := fun (j : ι × ℕ) (v : Kicks ι × ℝ) (i : ι × ℕ) =>
    if i ≠ j then v.1 i else v.2
  have hm (j) : Measurable (put j) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold put
    split <;> fun_prop
  refine splice (draws ι) unitLaw (fun j w => w j) put hm ?_ ?_ ?_ s R h
  · intro j
    apply resample (draws ι) unitLaw (fun w => w j) _ (Measure.infinitePi_map_eval (fun _ => unitLaw) j)
      (measurable_pi_apply j) (hm j)
    have h' : (fun x : Kicks ι × Kicks ι => put j (x.1,x.2 j)) =
        refresh (fun i : ι × ℕ => i ≠ j) := by
      funext x i
      by_cases hi : i = j <;> simp [put,refresh,hi]
    rw [h']
    exact fresh _
  · intro j x z
    simp [put]
  · intro i j hij x z
    simp [put,hij]

assert_kernel_only match_rows
assert_kernel_only match_errors
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
