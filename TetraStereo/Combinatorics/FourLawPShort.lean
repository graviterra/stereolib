import TetraStereo.Combinatorics.FourLawPSquare

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}
theorem short_projector (quad : Quadratic x y) (eq : Deck k x y) (hk : 2 ≤ k)
    (s : AddChar G ℂ) (i : I) (hn : coeff x s i ≠ 0) :
    Probe x y 2 (fun a => (hit s 1 a : ℂ)) (fun a => (hit s (ratio x y s i) a : ℂ)) := by
  have w := quad s i hn (Fintype.card G)
  rw [killed] at w
  have hc := w.closed eq (by omega)
  simp only [as_sum s 1 (one_pow _),as_sum s _ hc,one_pow,mul_one]
  exact Probe.sum _ (fun j => quad s i hn j)
theorem short_simultaneous {J : Type} (quad : Quadratic x y) (eq : Deck k x y) (hk : 2 ≤ k)
    (S : J → AddChar G ℂ) (b : J → I) (hn : ∀ t, coeff x (S t) (b t) ≠ 0)
    (T : Finset J) (ht : 2*T.card ≤ k) :
    ∃ a : G, ∀ j ∈ T, S j a = ratio x y (S j) (b j) := by
  classical
  have e := ((Probe.product T (fun j _ => short_projector quad eq hk (S j) (b j) (hn j))).raise ht).total eq
  have h : (∑ a, ∏ j ∈ T, hit (S j) 1 a) =
      ∑ a, ∏ j ∈ T, hit (S j) (ratio x y (S j) (b j)) a := by exact_mod_cast e
  have pos : 0 < ∑ a, ∏ j ∈ T, hit (S j) 1 a := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun a => ∏ j ∈ T, hit (S j) 1 a)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:G)))
    simp [hit]; exact pow_pos Fintype.card_pos _
  rw [h] at pos
  by_contra! bad
  refine pos.ne' (sum_eq_zero fun a _ => ?_)
  obtain ⟨j,hj,hne⟩ := bad a
  exact prod_eq_zero hj (by simp [hit,hne])

theorem short_phase {d : ℕ} (r : RankLe G d) (quad : Quadratic x y) (hy : Rational y)
    (eq : Deck k x y) (hk : 2 ≤ k) (hd : 2*(d+1) ≤ k) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ i, coeff y s i = s a * coeff x s i := by
  classical
  let J := {t : AddChar G ℂ × I // coeff x t.1 t.2 ≠ 0}
  let S := fun j : J => j.val.1
  let b := fun j : J => j.val.2
  let c := fun j : J => ratio x y (S j) (b j)
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    obtain ⟨a,ha⟩ := helly r S c (fun T ht =>
      short_simultaneous quad eq hk S b (fun t => t.property) T (by omega)) (univ.image j)
    exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨a,ha⟩ := all
  refine ⟨a,fun s i => ?_⟩
  by_cases hn : coeff x s i ≠ 0
  · have e : s a = coeff y s i / coeff x s i := ha ⟨(s,i),hn⟩
    rw [e,div_mul_cancel₀ _ hn]
  have e := eq.relation [(s,i),(-s,i)] (by simp;omega) (by simp [modes])
  rw [not_ne_iff] at hn
  simp [spectrum,hn] at e
  rw [hn,mul_zero]
  by_contra z
  exact hy.neg _ _ z (e.resolve_left z)


theorem short_reconstruct {d : ℕ} (r : RankLe G d) (quad : Quadratic x y)
    (hy : Rational y) (eq : Deck (2*(d+1)) x y) :
    ∃ a : G, y = fun u => x (a+u) := by
  obtain ⟨a,h⟩ := short_phase r quad hy eq (by omega) le_rfl
  exact translate (AddChar.doubleDualEmb a) h

/-- Two slots per equation, for any number of rational channels. -/
theorem order_four [IsAddCyclic G] (odd_or_binary :
    Odd (Fintype.card G) ∨ ∃ m : ℕ, Fintype.card G = 2^m)
    (hx : Rational x) (hy : Rational y) (eq : Deck 4 x y) :
    ∃ a : G, y = fun u => x (a+u) := by
  refine short_reconstruct additive_cyclic ?_ hy eq
  rcases odd_or_binary with h|⟨m,h⟩
  · exact odd_quadratic hx eq le_rfl h
  exact binary_quadratic hx eq le_rfl h

assert_kernel_only short_reconstruct
assert_kernel_only order_four

end Spectral

end Law

end
end TetraStereo.Four
