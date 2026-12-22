import TetraStereo.Gaussian.ScalarErrors

/-!
# Graviterra — exact attainment of the input rank bound

At the identity parameter the test Xv = v recovers the whole old
domain, at every other parameter and at the shear it recovers zero.
This attains the variation and absolute mean bounds with arbitrary
input rank, even for the smallest observations.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U) [Fintype I] {P : Set (I → V)}

omit [Fintype I] in
theorem id_response (X : V →+ V) (h : ∀ x, X x = x) :
    response P id id id X = P := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.1
  exact fun hv => ⟨v,⟨hv,(res_zero _ _ _ _).mpr fun j => (h _).symm⟩,rfl⟩

omit [Fintype I] in
theorem zero_response (X : V →+ V) (hp : 0 ∈ P) (h : ∀ x, x = X x → x = 0) :
    response P id id id X = {0} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact funext fun j => h _ ((res_zero _ _ _ _).mp hu.2 j)
  intro h
  rw [mem_singleton_iff] at h
  subst v
  exact ⟨0,⟨hp,(residual id id X).map_zero⟩,rfl⟩

variable (hp : D.has P) {e : E} (he : ∀ x, C e x = x)
include M hp he

theorem Setup.id_score [DecidableEq E] (c : E) :
    score S P id id id (C c) = if c = e then S.G.d P else 0 := by
  unfold score
  split
  · subst c
    rw [id_response _ he]
  rename_i h
  rw [zero_response _ (H.zero (M.old hp)) (fun x hx =>
    M.ordinary.sep _ _ (Ne.symm h) _ ((he x).trans hx)),M.ranks.empty]

theorem Setup.shear_score : score S P id id id (U 0) = 0 := by
  unfold score
  rw [zero_response _ (H.zero (M.old hp)) (fun x hx =>
    M.separate e 0 _ ((he x).trans hx)),M.ranks.empty]

theorem Setup.attains (s : Finset E) (hs : e ∈ s) :
    (∑ c ∈ s, |score S P id id id (C c) - score S P id id id (U 0)|) =
      S.G.d (select id '' P) ∧
    |(∑ c ∈ s, score S P id id id (C c)) / s.card - score S P id id id (U 0)| =
      S.G.d (select id '' P) / s.card := by
  classical
  have hi : select id '' P = P := image_id _
  have h₀ := nonneg M.ranks (M.old hp)
  have heq (c : E) : |score S P id id id (C c) - score S P id id id (U 0)| =
      score S P id id id (C c) := by
    rw [M.shear_score hp he,sub_zero,M.id_score hp he]
    split
    · exact abs_of_nonneg h₀
    exact abs_zero
  simp only [heq]
  simp only [M.shear_score hp he,sub_zero,M.id_score hp he,Finset.sum_ite_eq',
    if_pos hs,hi,abs_of_nonneg (div_nonneg h₀ (Nat.cast_nonneg _)),and_self]

#print axioms Setup.id_score
#print axioms Setup.shear_score
#print axioms Setup.attains

end Graviterra.ScalarTable
end
