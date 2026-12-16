import TetraStereo.Combinatorics.FourLawFWave

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def hit (s : AddChar G ℂ) (c : ℂ) (a : G) : ℕ := by
  classical
  exact if s a = c then Fintype.card G else 0

theorem killed (s : AddChar G ℂ) : Fintype.card G • s = 0 := by
  ext a
  rw [AddChar.nsmul_apply,← s.map_nsmul_eq_pow,card_nsmul_eq_zero]
  simp

theorem as_sum (s : AddChar G ℂ) (c : ℂ) (hc : c ^ Fintype.card G = 1) (a : G) :
    (hit s c a : ℂ) = ∑ j ∈ range (Fintype.card G), (j • s) (-a) * c^j := by
  classical
  let z := s (-a) * c
  have hz : z ^ Fintype.card G = 1 := by
    rw [show z = s (-a)*c from rfl,mul_pow,hc,← AddChar.nsmul_apply,killed]
    simp
  have iff : s a = c ↔ z = 1 := by
    have inv : s a * s (-a) = 1 := by rw [← s.map_add_eq_mul,add_neg_cancel];simp
    constructor
    · intro he; unfold z; rw [← he,mul_comm,inv]
    intro he
    calc
      s a = s a * z := by rw [he,mul_one]
      _ = c := by unfold z; rw [← mul_assoc,inv,one_mul]
  simp only [AddChar.nsmul_apply,← mul_pow]
  change _ = ∑ j ∈ range _, z^j
  unfold hit
  by_cases h : s a = c
  · rw [if_pos h,iff.mp h];simp
  rw [if_neg h,Nat.cast_zero]
  exact ((mul_eq_zero.mp ((geom_sum_mul z _).trans (sub_eq_zero.mpr hz))).resolve_right
    (sub_ne_zero.mpr (mt iff.mpr h))).symm

theorem projector (hx : Rational x) (eq : Deck k x y) (hk : 6 ≤ k)
    (s : AddChar G ℂ) (i : I) (hn : coeff x s i ≠ 0) :
    Probe x y 3 (fun a => (hit s 1 a : ℂ)) (fun a => (hit s (ratio x y s i) a : ℂ)) := by
  have w := Wave.all hx eq hk i hn (Fintype.card G)
  rw [killed] at w
  have hc := w.closed eq (by omega)
  simp only [as_sum s 1 (one_pow _),as_sum s _ hc,one_pow,mul_one]
  exact Probe.sum _ (fun j => Wave.all hx eq hk i hn j)

omit [Fintype G] in
theorem Probe.product {J : Type} (T : Finset J) {f g : J → G → ℂ}
    (h : ∀ j ∈ T, Probe x y k (f j) (g j)) :
    Probe x y (k*T.card) (fun a => ∏ j ∈ T, f j a) (fun a => ∏ j ∈ T, g j a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [card_empty,mul_zero,prod_empty]; exact Probe.scalar _
  | insert j T ht ih =>
    rw [card_insert_of_notMem ht,Nat.mul_succ,add_comm]
    simp only [prod_insert ht]
    exact (h j (by simp)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem simultaneous {J : Type} (hx : Rational x) (eq : Deck k x y) (hk : 6 ≤ k)
    (S : J → AddChar G ℂ) (b : J → I) (hn : ∀ t, coeff x (S t) (b t) ≠ 0)
    (T : Finset J) (ht : 3*T.card ≤ k) :
    ∃ a : G, ∀ j ∈ T, S j a = ratio x y (S j) (b j) := by
  classical
  have e := ((Probe.product T (fun j _ => projector hx eq hk (S j) (b j) (hn j))).raise ht).total eq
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

assert_kernel_only simultaneous

end Spectral

end Law

end
end TetraStereo.Four
