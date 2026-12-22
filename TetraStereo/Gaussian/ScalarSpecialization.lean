import TetraStereo.Gaussian.ScalarSeparation

/-!
# Graviterra — applying the variation theorem to simultaneous graph tests

Each scalar can vary while the graph in the other position stays fixed.
A single family gives both estimates by reordering the output marks.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {A : E → V →+ V} {n : ℕ}

def enter (i : Fin n) : Sorts Unit n := .inr (none,i)
def leave (b : Bool) (i : Fin n) : Sorts Unit n := .inr (some b,i)

omit [AddCommGroup V] in
lemma first_out (P : Set (Sorts Unit n → V)) (X Y : V → V) :
    see X Y P = (fun w => w ∘ Sum.inl) '' (P ∩ (testAt X false ∩ testAt Y true)) := by
  rw [see_eq]
  ext u
  constructor
  · exact fun ⟨v,hv⟩ => ⟨Sum.elim u v,hv,rfl⟩
  rintro ⟨w,hw,rfl⟩
  have e : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
  exact ⟨w ∘ Sum.inr,by rwa [e]⟩

lemma first_eq (P : Set (Sorts Unit n → V)) (X Y : V →+ V) :
    see X Y P = seen (P ∩ testAt Y true) enter (leave false) (.inl ()) X := by
  rw [first_out]
  have e : P ∩ (testAt X false ∩ testAt Y true) =
      part (residual enter (leave false) X) (P ∩ testAt Y true) := by
    ext u
    simp only [part, testAt, mem_inter_iff, mem_setOf_eq, res_zero, enter, leave]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,fun i => (h.2.1 i).symm⟩,
      fun h => ⟨h.1.1,fun i => (h.2 i).symm,h.1.2⟩⟩
  rw [e]
  rfl

lemma second_eq (P : Set (Sorts Unit n → V)) (X Y : V →+ V) :
    see X Y P = seen (P ∩ testAt X false) enter (leave true) (.inl ()) Y := by
  rw [first_out]
  have e : P ∩ (testAt X false ∩ testAt Y true) =
      part (residual enter (leave true) Y) (P ∩ testAt X false) := by
    ext u
    simp only [part, testAt, mem_inter_iff, mem_setOf_eq, res_zero, enter, leave]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun i => (h.2.2 i).symm⟩,
      fun h => ⟨h.1.1,h.1.2,fun i => (h.2 i).symm⟩⟩
  rw [e]
  rfl

lemma stable_inter {P : Set (Sorts I n → V)} (hp : Stable A P) {Y : V →+ V}
    (comm : ∀ a x, Y (A a x) = A a (Y x)) (b : Bool) : Stable A (P ∩ testAt Y b) := by
  intro a u hu
  exact ⟨hp a u hu.1,fun i => (comm _ _).trans (congrArg (A a) (hu.2 i))⟩

def Budget (r : E → ℝ) (n : ℕ) : Prop :=
  ∃ g : ℝ, ∀ s : Finset E, (∑ a ∈ s, |r a - g|) ≤ 2 * (n : ℝ)

theorem both [Nonempty E] (T : Ranks H) (F : Family H A)
    {P : Set (Sorts Unit n → V)} (hp : H.alg.has P) (hs : Stable A P)
    {Y : V →+ V} (hy : H.alg.has (ScalarTerms.graph Y))
    (comm : ∀ a x, Y (A a x) = A a (Y x)) :
    Budget (fun a => value S P (A a) Y) n ∧ Budget (fun a => value S P Y (A a)) n := by
  constructor
  · simpa only [Budget, value, first_eq, Fintype.card_fin] using
      projected T F enter (leave false) (.inl ()) (H.alg.cap hp (H.alg.test hy true))
        (stable_inter hs comm true)
  · simpa only [Budget, value, second_eq, Fintype.card_fin] using
      projected T F enter (leave true) (.inl ()) (H.alg.cap hp (H.alg.test hy false))
        (stable_inter hs comm false)

lemma Budget.sequence {r : E → ℝ} {g : ℝ}
    (bound : ∀ s : Finset E, (∑ a ∈ s, |r a - g|) ≤ 2 * (n : ℝ))
    (f : ℕ → E) (hf : Injective f) (m : ℕ) :
    (∑ a ∈ Finset.range m, |r (f a) - g|) ≤ 2 * (n : ℝ) := by
  classical
  simpa only [Finset.sum_image hf.injOn] using bound ((Finset.range m).image f)

theorem Budget.orbit {r : E → ℝ} (h : Budget r n)
    (f : ℕ → E) (hf : Injective f) {v : ℝ} (hv : ∀ i, r (f i) = v) :
    ∀ s : Finset E, (∑ a ∈ s, |r a - v|) ≤ 2 * (n : ℝ) := by
  obtain ⟨g,hg⟩ := h
  have e : v = g := by
    by_contra ne
    have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨m,hm⟩ := exists_nat_gt (2 * (n : ℝ) / |v - g|)
    have hh := Budget.sequence hg f hf m
    simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
    exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hm)
  exact e.symm ▸ hg

#print axioms both
#print axioms Budget.sequence
#print axioms Budget.orbit

end Graviterra.ScalarTable
end
