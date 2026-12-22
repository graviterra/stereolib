import TetraStereo.Gaussian.ScalarProfile
import TetraStereo.Gaussian.ScalarPencil

/-!
# Graviterra — sharp specialization errors for the full orbit setup

The reference rank is the actual response at U, simultaneously for
all arities, non-square tests, repeated variables and hidden witnesses.
Any ordinary arithmetic parameters commuting with the orbit conjugators
may be included in the domain.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

theorem constant_on_orbit {r : E ⊕ ℕ → ℝ} {g h v : ℝ}
    (b : ∀ s : Finset (E ⊕ ℕ), (∑ a ∈ s, |r a - g|) ≤ h)
    (e : ∀ j, r (.inr j) = v) : v = g := by
  classical
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m,hm⟩ := exists_nat_gt (h / |v - g|)
  have hi : Injective (@Sum.inr E ℕ) := Sum.inr_injective
  have hh := b ((Finset.range m).image Sum.inr)
  simp only [Finset.sum_image hi.injOn, e, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hm)

theorem limit_orbit {r : E ⊕ ℕ → ℝ} {g h v : ℝ}
    (b : ∀ s : Finset (E ⊕ ℕ), (∑ a ∈ s, |r a - g|) ≤ h)
    (e : ∀ j, r (.inr j) = v) (s : Finset E) :
    (∑ c ∈ s, |r (.inl c) - v|) ≤ h := by
  classical
  have hi : Injective (@Sum.inl E ℕ) := Sum.inl_injective
  rw [constant_on_orbit b e]
  simpa only [Finset.sum_image hi.injOn] using b (s.image Sum.inl)

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}
variable (i o : J → I) (k : K → I)

def score (S : Space V κ) (P : Set (I → V)) (i o : J → I) (k : K → I) (X : V →+ V) : ℝ :=
  S.G.d (response P i o k X)

include M

theorem Setup.budget (hp : H.alg.has P) (hs : Stable (Sum.elim C U) P)
    (ht : OrbitFixed H C U P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤ S.G.d (select i '' P) := by
  obtain ⟨_,b⟩ := sharp_selection M.ranks M.full i o k hp hs
  exact limit_orbit b (M.response_rank hp ht i o k) s

theorem Setup.errors (hp : D.has P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤ S.G.d (select i '' P) :=
  M.budget i o k (M.old hp) (M.stable hp) (M.fixed hp) s

theorem Setup.number (hp : D.has P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤
      (Fintype.card J : ℝ) :=
  (M.errors i o k hp s).trans (bound M.ranks (image_has (select_has H.alg i) (M.old hp)))

theorem Setup.mean (hp : D.has P) (s : Finset E) (hs : s.Nonempty) :
    |(∑ c ∈ s, score S P i o k (C c)) / s.card - score S P i o k (U 0)| ≤
      S.G.d (select i '' P) / s.card :=
  ScalarPencil.mean_error _ s hs _ _ (M.errors i o k hp s)

theorem Setup.outliers (hp : D.has P) (s : Finset E) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ c ∈ s, ε ≤ |score S P i o k (C c) - score S P i o k (U 0)|) :
    (s.card : ℝ) ≤ S.G.d (select i '' P) / ε := by
  apply (le_div_iff₀ hε).mpr
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    ((Finset.sum_le_sum hs).trans (M.errors i o k hp s))

theorem Setup.exceptional (hp : D.has P) :
    {c | score S P i o k (C c) ≠ score S P i o k (U 0)}.Countable := by
  have h := summable_of_sum_le (fun c => abs_nonneg (score S P i o k (C c) -
    score S P i o k (U 0))) (M.errors i o k hp)
  exact h.countable_support.mono fun _ hc => abs_ne_zero.mpr (sub_ne_zero.mpr hc)

#print axioms constant_on_orbit
#print axioms Setup.budget
#print axioms Setup.errors
#print axioms Setup.number
#print axioms Setup.mean
#print axioms Setup.outliers
#print axioms Setup.exceptional

end Graviterra.ScalarTable
end
