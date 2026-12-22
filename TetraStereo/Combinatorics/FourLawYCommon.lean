import TetraStereo.Combinatorics.FourLawYBridge

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

private theorem small {J : Type} (eq : Deck 5 x y)
    (S : J → AddChar G ℂ) (c : J → ℂ) (hn : ∀ j, Powers x y (S j) (c j))
    (T : Finset J) (ht : T.card ≤ 1+1) :
    ∃ a : G, ∀ j ∈ T, S j a = c j := by
  classical
  have e := ((Probe.product T (fun j _ =>
    powered_hit eq (by decide : 2 ≤ 5) _ _ (hn j))).raise (by omega : 2*T.card ≤ 5)).total eq
  have h : (∑ a, ∏ j ∈ T, hit (S j) 1 a) =
      ∑ a, ∏ j ∈ T, hit (S j) (c j) a := by exact_mod_cast e
  have pos : 0 < ∑ a, ∏ j ∈ T, hit (S j) 1 a := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun a => ∏ j ∈ T, hit (S j) 1 a)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:G)))
    simp [hit]; exact pow_pos Fintype.card_pos _
  rw [h] at pos
  by_contra! bad
  refine pos.ne' (sum_eq_zero fun a _ => ?_)
  obtain ⟨j,hj,hne⟩ := bad a
  exact prod_eq_zero hj (by simp [hit,hne])


/-- One translation realizes all the quadratic projectors at once. -/
theorem common_shift [IsAddCyclic G] (eq : Deck 5 x y) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ c : ℂ, Powers x y s c → s a = c := by
  let J := {u : AddChar G ℂ × ℂ // Powers x y u.1 u.2}
  let S := fun j : J => j.val.1
  let c := fun j : J => j.val.2
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    obtain ⟨a,ha⟩ := helly additive_cyclic S c (small eq S c (fun j => j.property)) (univ.image j)
    exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨a,ha⟩ := all
  exact ⟨a,fun s c h => ha ⟨(s,c),h⟩⟩

/-- Five products of rational channel values align every reversal-even
component when some reversal-odd component is present. -/
theorem even_phase [IsAddCyclic G] (hx : Rational x) (hy : Rational y)
    (eq : Deck 5 x y) (z : G) (hz : z+z = 0)
    (ht : t z = -1) (i : I) (live : coeff x t i ≠ 0) :
    ∃ a : G, ∀ s : AddChar G ℂ, s z = 1 → ∀ j, coeff y s j = s a * coeff x s j := by
  obtain ⟨a,m,odd,card⟩ := Nat.exists_eq_two_pow_mul_odd (Fintype.card_ne_zero (α := G))
  obtain ⟨u,hu⟩ := common_shift eq
  refine ⟨u,fun s hs j => ?_⟩
  by_cases h : coeff x s j ≠ 0
  · obtain ⟨c,hc⟩ := dyadic card odd z hz ht hs hx eq i live
    have f := hu _ _ hc
    have g := hu _ _ (bridge card odd hx eq j h hc)
    rw [succ_nsmul,AddChar.add_apply,f] at g
    have r := mul_left_cancel₀ (show c ≠ 0 from f ▸ clean _ _) g
    rw [r,ratio,div_mul_cancel₀ _ h]
  have e := eq.relation [(s,j),(-s,j)] (by simp) (by simp [modes])
  rw [not_ne_iff] at h
  simp [spectrum,h] at e
  rw [h,mul_zero]
  by_contra b
  exact hy.neg _ _ b (e.resolve_left b)

assert_kernel_only common_shift
assert_kernel_only even_phase
#print axioms even_phase

end
end TetraStereo.Four.Law.Spectral.Split
