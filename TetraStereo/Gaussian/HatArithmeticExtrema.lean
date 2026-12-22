import TetraStereo.Gaussian.HatArithmeticClosest
import TetraStereo.Gaussian.HatArithmeticDistance

/-!
# Graviterra — both extrema in the center estimate are attained

A stagewise best scalar for B remains best even against all central
fractions. For arbitrary T, divide the scalar associated with a cleared
numerator by the same denominator. A maximum commutator is always
realized by a lifted sequence of integral stage operators.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Filter

variable {S : System} {N : ℕ → ℕ}

theorem integral_closest (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S) :
    ∃ a : ℕ → ℤ, ∀ Y, IsCentral Y →
      distance (liftEnd S B) (scalarSeq S a) ≤ distance (liftEnd S B) Y := by
  choose a ha using fun i => best_exists (B i)
  refine ⟨a,fun Y hy => ?_⟩
  obtain ⟨j,b,hj,hb⟩ := (central_iff d hn Y).mp hy
  let u : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  let v : Operators S := fun i => (b i : AddMonoid.End (S.V i))
  have h (i) : size (S.V i) ((B-u) i).range ≤ size (S.V i) ((powers S j) i).ker +
      size (S.V i) ((powers S j * B - v) i).range := by
    rw [← size_prod]
    apply size_le
    rw [Nat.card_prod]
    exact best_scaled (d.free i).killed (ha i) (j i) (b i)
  have hi : Injective (liftEnd S (powers S j)) := by rw [power_eq]; exact (slow_bijective d hj).1
  have hk := (liftEnd_injective_iff S _).mp hi
  have hl := le_of_tendsto_of_tendsto' (image_limit S (B-u))
    (hk.add (image_limit S (powers S j * B - v))) h
  rw [zero_add,map_sub (liftEnd S) B u] at hl
  have he : distance (liftEnd S B) Y = imageRank (liftEnd S (powers S j * B - v)) := by
    apply changeInput (slow_bijective d hj).2
    intro x
    rw [map_sub,map_mul,power_eq]
    change liftEnd S B (scalarSeq S (digits j) x) - Y (scalarSeq S (digits j) x) =
      scalarSeq S (digits j) (liftEnd S B x) - scalarSeq S b x
    rw [scalarSeq_commute S _ (named_graph S B),right_clear hy.1 hb]
  rw [he]
  exact hl

theorem closest (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ Z, IsCentral Z ∧ ∀ Y, IsCentral Y → distance T Z ≤ distance T Y := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨a,ha⟩ := integral_closest d hn B
  let s := scalarSeq S (digits j)
  have hs : Bijective s := slow_bijective d hj
  let Z := invFun s ∘ scalarSeq S a
  have hz : ∀ x, s (Z x) = scalarSeq S a x := fun x => invFun_eq (hs.2 _)
  have hZ := (central_iff d hn Z).mpr ⟨j,a,hj,hz⟩
  refine ⟨Z,hZ,fun Y hY => ?_⟩
  have hY' : IsCentral (Y ∘ s) := by
    obtain ⟨k,b,hk,hy⟩ := (central_iff d hn Y).mp hY
    apply (central_iff d hn _).mpr
    refine ⟨k,b * digits j,hk,fun x => ?_⟩
    rw [comp_apply,hy,map_mul]
    rfl
  have h₁ : distance T Z = distance (liftEnd S B) (scalarSeq S a) :=
    changeInput hs.2 (fun x => congrArg₂ (· - ·) (right_clear ht hb x) (right_clear hZ.1 hz x))
  have h₂ : distance T Y = distance (liftEnd S B) (Y ∘ s) :=
    changeInput hs.2 (fun x => congrArg (· - Y (s x)) (right_clear ht hb x))
  rw [h₁,h₂]
  exact ha _ hY'

theorem integral_peak (B : Operators S) :
    ∃ C : Operators S, ∀ D : Operators S,
      bracketRank (liftEnd S B) (liftEnd S D) ≤ bracketRank (liftEnd S B) (liftEnd S C) := by
  have h (i : ℕ) : ∃ C : AddMonoid.End (S.V i), ∀ D : AddMonoid.End (S.V i),
      Nat.card (comm (B i) D).range ≤ Nat.card (comm (B i) C).range := by
    letI := finite_ends (S.V i)
    letI := Fintype.ofFinite (AddMonoid.End (S.V i))
    obtain ⟨C,_,hc⟩ := Finset.exists_max_image Finset.univ
      (fun D => Nat.card (comm (B i) D).range) Finset.univ_nonempty
    exact ⟨C,fun D => hc D (Finset.mem_univ D)⟩
  choose C hC using h
  refine ⟨C,fun D => ?_⟩
  have he := le_of_tendsto_of_tendsto' (image_limit S (B*D-D*B))
    (image_limit S (B*C-C*B)) (fun i => size_le (S.V i) (hC i (D i)))
  simp only [map_sub,map_mul] at he
  exact he

theorem peak (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T) :
    ∃ C : Operators S, ∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd S C) := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨C,hC⟩ := integral_peak B
  have he (U : Space S → Space S) (hu : HasGraph U) :
      bracketRank T U = bracketRank (liftEnd S B) U := by
    apply changeInput (slow_bijective d hj).2
    intro x
    change T (U (scalarSeq S (digits j) x)) - U (T (scalarSeq S (digits j) x)) =
      liftEnd S B (U x) - U (liftEnd S B x)
    rw [← scalarSeq_commute S _ hu,right_clear ht hb,right_clear ht hb]
  refine ⟨C,fun U hu => ?_⟩
  obtain ⟨k,D,hk,hd⟩ := clear d hu
  have he' : bracketRank (liftEnd S B) U = bracketRank (liftEnd S B) (liftEnd S D) := by
    apply changeInput (slow_bijective d hk).2
    intro x
    change liftEnd S B (U (scalarSeq S (digits k) x)) -
      U (liftEnd S B (scalarSeq S (digits k) x)) =
      liftEnd S B (liftEnd S D x) - liftEnd S D (liftEnd S B x)
    rw [right_clear hu hd,← scalarSeq_commute S _ (named_graph S B),right_clear hu hd]
  rw [he _ hu,he _ (named_graph S C),he']
  exact hC D

theorem extrema (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ (Z : Space S → Space S) (C : Operators S), IsCentral Z ∧
      (∀ Y, IsCentral Y → distance T Z ≤ distance T Y) ∧
      (∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd S C)) ∧
      distance T Z ≤ bracketRank T (liftEnd S C) ∧
      bracketRank T (liftEnd S C) ≤ 2 * distance T Z := by
  obtain ⟨Z,hz,hZ⟩ := closest d hn ht
  obtain ⟨C,hC⟩ := peak d ht
  obtain ⟨Y,hy,A,hA⟩ := upper d hn ht
  exact ⟨Z,C,hz,hZ,hC,(hZ Y hy).trans (hA.trans (hC _ (named_graph S A))),
    lower d ht (named_graph S C) hz⟩

#print axioms integral_closest
#print axioms closest
#print axioms integral_peak
#print axioms peak
#print axioms extrema

end Graviterra.Hat.Arithmetic
