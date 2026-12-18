import TetraStereo.Combinatorics.UniversalMolClarSixDoubleNear

/-! # Combining the two perturbations with the indexed deletion tests
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {T : Finset ℂ} {m n : ℕ} {a : Bool} {x d : ℝ}

theorem low_spare (n : ℕ) (p : 0 < x) (e : x < 1) : Spare (upright n) (ray x) :=
  ⟨by rwa [ray_im],by simp [ray],ray_new _ e⟩

theorem high_spare (p : 1 < x) (e : n < x) : Spare (upright n) (ray x) := by
  refine ⟨by rw [ray_im];linarith,by simp [ray],?_⟩
  intro h
  obtain ⟨i,_,u⟩ := mem_image.mp h
  have b := congrArg Complex.im u
  simp [ray] at b
  have y : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  linarith

theorem step (w : Supply m T d) (b : n ≤ 2*m+1) (c : 2 ≤ n)
    (q : a = true → 2*m ≤ T.card+2) :
    ∃ S : Finset ℂ, S.card = n+T.card ∧ Level n a S := by
  let D := upright (n-2)
  have e : n = D.card+2 := by rw [upright_card];omega
  obtain ⟨x,r,f,j⟩ := small_ray w.positive
  obtain ⟨y,t,u,k⟩ := large_ray (n-2) d
  have s : Spare D (ray x) := low_spare _ r f
  have z : Spare D (ray y) := high_spare t u
  have v : ray x ≠ ray y := by
    intro h
    have l := congrArg Complex.im h
    rw [ray_im,ray_im] at l
    linarith
  have p := stage_zero (a := a) w b (upright_line _) s z v
  obtain ⟨l,g,i,h⟩ := choose_low w.gen r (left_open n a D T (initial T) (ray y)) p j
  have p' := stage_one w b (upright_line _) g h z i
  obtain ⟨o,g',i',h'⟩ := choose_high g.gen (zero_lt_one.trans t)
    (right_open n a D T (firstStage T) (root l)) p' w.positive k
  have p'' := stage_two w b (upright_line _) e q g h g' h' i'
  obtain ⟨above,size⟩ := total (D := D) g g' rfl w.above
  rw [show n-2+2 = n by omega] at size
  exact ⟨_,size,p''.level above size⟩

assert_kernel_only step
end
end TetraStereo.Clar.Six.Double
