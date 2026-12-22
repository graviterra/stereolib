import TetraStereo.Gaussian.HatArithmeticShear

/-!
# Graviterra — exact central projection of a shear polynomial

The constant term is a nearest central operator. A central scalar is
another minimizer precisely when its distance to the constant term is
at most the largest nonconstant coefficient rank. Thus the entire set
of best scalar approximations is a closed ball. The coefficient list
of fixed length is recovered faithfully even in the presence of
nilpotents.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Content

open Filter Function

lemma evaluate_sub {R E : Type} [CommRing R] [Ring E] (f : R →+* E) (X : E)
    {n : ℕ} (b c : Fin (n+1) → R) :
    evaluate f X (b-c) = evaluate f X b - evaluate f X c := by
  unfold evaluate
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply,map_sub,_root_.sub_mul]

lemma evaluate_injective {R E : Type} [CommRing R] [Ring E] (f : R →+* E) (X : E)
    {n : ℕ} (h : ∀ a : Fin (n+1) → R, evaluate f X a = 0 → ∀ i, a i = 0) :
    Injective (evaluate f X (d := n)) := by
  intro b c e
  have he : evaluate f X (b-c) = 0 := by rw [evaluate_sub,e,sub_self]
  exact funext fun i => sub_eq_zero.mp (h _ he i)

variable {S : System} [Module ℚ (Space S)] {m : ℕ}

def shift (a : Fin (m+1) → Center S) (z : Center S) (i : Fin (m+1)) :=
  if i = 0 then a i - z else a i

variable (U : AddMonoid.End (Space S)) (a : Fin (m+1) → Center S)
  (z : Center S)

theorem shift_eval :
    evaluate (E := AddMonoid.End (Space S)) (coefficients S) U (shift a z) =
      evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a - coefficients S z := by
  simp only [evaluate,Fin.sum_univ_succ,shift,if_true,Fin.succ_ne_zero,if_false,map_sub,
    Fin.val_zero,pow_zero,mul_one]
  abel

variable {U} (h : Formula U)
include h

theorem faithful : Injective (evaluate (E := AddMonoid.End (Space S)) (coefficients S) U (d := m)) := by
  apply evaluate_injective
  intro a he i
  have hk := (h m a).2.2.1
  exact center_ext S fun x => (hk x).mp (DFunLike.congr_fun he x) i

theorem bound (r : ℝ) :
    distance (evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a) z.val ≤ r ↔
      distance (a 0).val z.val ≤ r ∧ ∀ i, i ≠ 0 → imageRank (a i).val ≤ r := by
  obtain ⟨i,hi,hm⟩ := (h m (shift a z)).1
  rw [shift_eval] at hi
  change distance (evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a) z.val = _ at hi
  rw [hi]
  constructor
  · intro e
    have hall (j) := (hm j).trans e
    refine ⟨?_,fun j hj => ?_⟩
    · have h₀ := hall 0
      rw [shift,if_pos rfl] at h₀
      exact h₀
    simpa only [shift,if_neg hj] using hall j
  rintro ⟨e,ht⟩
  by_cases he : i = 0
  · rw [he,shift,if_pos rfl]
    exact e
  rw [shift,if_neg he]
  exact ht i he

variable {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
include d hn

theorem distance_identity :
    distance (evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a) z.val =
      max (distance (evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a) (a 0).val) (distance (a 0).val z.val) := by
  have t := (bound a z h _).mp le_rfl
  have b := (bound a (a 0) h _).mp le_rfl
  have hz : distance (a 0).val (a 0).val ≤ distance (a 0).val z.val :=
    (rank_divisibility d hn (a 0 - z) (a 0 - a 0)).mp (by rw [sub_self]; exact dvd_zero _)
  apply le_antisymm
  · exact (bound a z h _).mpr ⟨le_max_right _ _,fun i hi =>
      (b.2 i hi).trans (le_max_left _ _)⟩
  exact max_le ((bound a (a 0) h _).mpr ⟨hz.trans t.1,t.2⟩) t.1

theorem nearest_ball :
    let T := evaluate (E := AddMonoid.End (Space S)) (coefficients S) U a
    (∀ y : Center S, distance T z.val ≤ distance T y.val) ↔
      distance (a 0).val z.val ≤ distance T (a 0).val := by
  constructor
  · intro he
    exact ((bound a z h _).mp (he (a 0))).1
  intro hz y
  rw [distance_identity a z h d hn,distance_identity a y h d hn,max_eq_left hz]
  exact le_max_left _ _

omit d hn h in
theorem gaussian_projection (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    let f := evaluate (E := AddMonoid.End (Space G)) (coefficients G) (Shear.shear I u hu) (d := m)
    Injective f ∧ ∀ (a : Fin (m+1) → Center G) (z : Center G),
      distance (f a) z.val = max (distance (f a) (a 0).val) (distance (a 0).val z.val) ∧
      ((∀ y : Center G, distance (f a) z.val ≤ distance (f a) y.val) ↔
        distance (a 0).val z.val ≤ distance (f a) (a 0).val) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  have hs := shear_formula I u hu
  have dn := gaussian_dyadic I u hu
  have hd := depth_diverges I u hu
  exact ⟨faithful hs,fun a z => ⟨distance_identity a z hs dn hd,nearest_ball a z hs dn hd⟩⟩

#print axioms faithful
#print axioms bound
#print axioms distance_identity
#print axioms nearest_ball
#print axioms gaussian_projection

end Graviterra.Hat.Arithmetic.Content
