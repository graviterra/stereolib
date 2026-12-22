import TetraStereo.Engine.RingRotorSplitStorageWhite

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {J : Type*}

theorem replace_coordinate (i : J) (F : (J → ℝ) → J → ℝ) (hF : Measurable F)
    (hu : ∀ w j, j ≠ i → F w j = w j)
    (hv : ∀ w : J → ℝ, ∃ a b : ℝ, b ≠ 0 ∧ ∀ v, (∀ j, j ≠ i → v j = w j) → F v i = a + b * v i) :
    Class ((white J).map F) (white J) := by
  classical
  let P := fun j => j ≠ i
  let R := refresh P
  have hR := refresh_meas P
  change Measurable R at hR
  have he : ((white J).prod (white J)).map R = white J := redraw P
  rw [← he,Measure.map_map hF hR]
  apply Class.mix _ _ (hF.comp hR) hR
  intro w
  obtain ⟨a,b,hb,h⟩ := hv w
  let K := fun y : ℝ => Function.update w i y
  have hK : Measurable K := by unfold K; fun_prop
  have h₁ : (fun y => R (w,y)) = K ∘ (fun y => y i) := by
    funext y j
    by_cases hj : j = i
    · subst j
      simp [R,K,refresh,P]
    · simp [R,K,refresh,P,hj]
  have h₂ : (fun y => (F ∘ R) (w,y)) = K ∘ ((fun y : ℝ => a + b*y) ∘ (fun y => y i)) := by
    funext y j
    by_cases hj : j = i
    · subst j
      change F (R (w,y)) i = K _ i
      rw [h _ (fun k hk => by simp [R,refresh,P,hk])]
      simp [R,K,refresh,P]
    · simp [hu _ _ hj,R,K,refresh,P,hj]
  rw [h₁,h₂,← Measure.map_map hK (by fun_prop),← Measure.map_map hK (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval]
  exact (affine _ _ hb).push hK

theorem replace_block [DecidableEq J] (I : Finset J) (T : (J → ℝ) → J → ℝ) (hT : Measurable T)
    (ha : ∀ i ∈ I, ∀ w : J → ℝ, ∃ a b : ℝ, b ≠ 0 ∧ ∀ v,
      (∀ j, j ∉ I → v j = w j) → T v i = a + b * v i) :
    Class ((white J).map (fun w i => if i ∈ I then T w i else w i)) (white J) := by
  classical
  let F := fun (A : Finset J) (w : J → ℝ) i => if i ∈ A then T w i else w i
  have hm (A) : Measurable (F A) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold F
    split <;> fun_prop
  suffices H : ∀ A ⊆ I, Class ((white J).map (F A)) (white J) from H I (by rfl)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    have e : F ∅ = id := by ext; simp [F]
    rw [e,Measure.map_id]
    exact Class.self _
  | @insert i A hi ih =>
    intro hI
    have hs : A ⊆ I := Finset.insert_subset_iff.mp hI |>.2
    have hc : Class ((white J).map (F {i})) (white J) := by
      refine replace_coordinate i _ (hm _) (fun w j hj => by simp [F,hj]) ?_
      intro w
      have hmem := (Finset.insert_subset_iff.mp hI).1
      obtain ⟨a,b,hb,h⟩ := ha i hmem w
      exact ⟨a,b,hb,fun v hv => by
        simpa [F] using h v (fun j hj => hv j (fun he => hj (he ▸ hmem)))⟩
    have he : F (insert i A) = (F {i}) ∘ (F A) := by
      funext w j
      by_cases hj : j = i
      · subst j
        obtain ⟨a,b,_,h⟩ := ha i ((Finset.insert_subset_iff.mp hI).1) w
        have hu := h (F A w) (fun k hk => by simp [F,mt (@hs k) hk])
        rw [show F A w i = w i by simp [F,hi],← h w (fun _ _ => rfl)] at hu
        simpa [F] using hu.symm
      · simp [F,hj]
    rw [he,← Measure.map_map (hm _) (hm _)]
    exact ((ih hs).push (hm _)).via hc

assert_kernel_only replace_coordinate
assert_kernel_only replace_block
end TetraStereo.Engine.RingSaddle.Split.Storage
