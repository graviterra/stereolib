import TetraStereo.Gaussian.HatArithmeticCenter

/-!
# Graviterra — two-sided distance to the arithmetic center

For every arithmetic graph T there are a central graph Z and a single
lifted stage map C with rank(T-Z) ≤ rank([T,C]). Every arithmetic graph U
and every central graph Y satisfy rank([T,U]) ≤ 2 rank(T-Y).
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter Function
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def distance (T Z : Space S → Space S) := imageRank (fun x => T x - Z x)

def bracketRank (T U : Space S → Space S) := imageRank (fun x => T (U x) - U (T x))

theorem changeInput {T F G : Space S → Space S} (h : Surjective T)
    (he : ∀ x, F (T x) = G x) : imageRank F = imageRank G :=
  congrArg weight ((h.range_comp F).symm.trans (congrArg range (funext he)))

lemma right_clear {T : Space S → Space S} (ht : HasGraph T)
    {a : ℕ → ℤ} {F : Space S → Space S}
    (he : ∀ x, scalarSeq S a (T x) = F x) (x : Space S) : T (scalarSeq S a x) = F x :=
  (scalarSeq_commute S a ht x).symm.trans (he x)

theorem upper (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ Z : Space S → Space S, IsCentral Z ∧
      ∃ C : Operators S, distance T Z ≤ bracketRank T (liftEnd S C) := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨a,C,hc⟩ := limit_estimate d hn B
  let s := scalarSeq S (digits j)
  have hs : Bijective s := slow_bijective d hj
  let Z := invFun s ∘ scalarSeq S a
  have hz : ∀ x, s (Z x) = scalarSeq S a x := fun x => invFun_eq (hs.2 _)
  have hcZ := (central_iff d hn Z).mpr ⟨j,a,hj,hz⟩
  refine ⟨Z,hcZ,C,?_⟩
  have he : distance T Z = imageRank (liftEnd S B - scalarSeq S a) := by
    apply changeInput hs.2
    intro x
    change T (s x) - Z (s x) = liftEnd S B x - scalarSeq S a x
    exact congrArg₂ (· - ·) (right_clear ht hb x) (right_clear hcZ.1 hz x)
  have he' : bracketRank T (liftEnd S C) = imageRank (comm (liftEnd S B) (liftEnd S C)) := by
    apply changeInput hs.2
    intro x
    change T (liftEnd S C (scalarSeq S (digits j) x)) -
        liftEnd S C (T (scalarSeq S (digits j) x)) =
      liftEnd S B (liftEnd S C x) - liftEnd S C (liftEnd S B x)
    rw [← scalarSeq_commute S _ (named_graph S C),right_clear ht hb,right_clear ht hb]
  rwa [he,he']

theorem comm_size {A : Type} [AddCommGroup A] [Finite A] [Nontrivial A]
    (B C : AddMonoid.End A) :
    size A (comm B C).range ≤ 2 * size A B.range := by
  let f : (comm B C).range → A := fun x => x.property.choose
  let g : (comm B C).range → B.range × B.range :=
    fun x => (⟨_,C (f x),rfl⟩,⟨_,f x,rfl⟩)
  have hg : Injective g := by
    intro x y e
    have h₁ : B (C (f x)) = B (C (f y)) := congrArg (fun z => z.1.val) e
    have h₂ : B (f x) = B (f y) := congrArg (fun z => z.2.val) e
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans
      ((congrArg₂ (· - ·) h₁ (congrArg C h₂)).trans y.property.choose_spec)
  rw [two_mul,← size_prod]
  exact size_le A (Nat.card_le_card_of_injective g hg)

theorem lifted_bound (B C : Operators S) :
    imageRank (comm (liftEnd S B) (liftEnd S C)) ≤ 2 * imageRank (liftEnd S B) := by
  have he := le_of_tendsto_of_tendsto' (image_limit S (B*C-C*B))
    ((image_limit S B).const_mul 2) (fun i => comm_size (B i) (C i))
  rw [map_sub,map_mul,map_mul] at he
  exact he

theorem graph_sub (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T)
    (x y : Space S) : T (x-y) = T x - T y := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  apply (slow_bijective d hj).1
  rw [hb,map_sub,map_sub,hb,hb]

theorem two_inputs (d : Dyadic S N) {T Z : Space S → Space S}
    (ht : HasGraph T) (hz : HasGraph Z) :
    ∃ (a : ℕ → ℤ) (D : Operators S), Surjective (scalarSeq S a) ∧
      ∀ x, T (scalarSeq S a x) - Z (scalarSeq S a x) = liftEnd S D x := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨k,C,hk,hc⟩ := clear d hz
  let D := B * powers S k - powers S j * C
  refine ⟨digits j * digits k,D,?_,?_⟩
  · rw [map_mul]
    exact (slow_bijective d hj).2.comp (slow_bijective d hk).2
  intro x
  unfold D
  rw [map_mul,map_sub,map_mul,map_mul,power_eq,power_eq]
  change T (scalarSeq S (digits j) (scalarSeq S (digits k) x)) -
      Z (scalarSeq S (digits j) (scalarSeq S (digits k) x)) =
    liftEnd S B (scalarSeq S (digits k) x) - scalarSeq S (digits j) (liftEnd S C x)
  rw [right_clear ht hb,← scalarSeq_commute S _ hz,right_clear hz hc]

theorem lower (d : Dyadic S N) {T U Z : Space S → Space S}
    (ht : HasGraph T) (hu : HasGraph U) (hz : IsCentral Z) :
    bracketRank T U ≤ 2 * distance T Z := by
  obtain ⟨a,D,hs,hd⟩ := two_inputs d ht hz.1
  obtain ⟨k,C,hk,hc⟩ := clear d hu
  have he : distance T Z = imageRank (liftEnd S D) := changeInput hs hd
  have he' : bracketRank T U = imageRank (comm (liftEnd S D) (liftEnd S C)) := by
    apply changeInput (hs.comp (slow_bijective d hk).2)
    intro x
    let v := scalarSeq S a (scalarSeq S (digits k) x)
    change T (U v) - U (T v) = liftEnd S D (liftEnd S C x) - liftEnd S C (liftEnd S D x)
    calc
      _ = (T (U v) - Z (U v)) - U (T v - Z v) := by
        rw [graph_sub d hu,hz.2 _ hu,sub_sub_sub_cancel_right]
      _ = _ := by
        unfold v
        rw [← scalarSeq_commute S a hu,right_clear hu hc,hd,hd,
          ← scalarSeq_commute S _ (named_graph S D),right_clear hu hc]
  rw [he,he']
  exact lifted_bound D C

#print axioms upper
#print axioms comm_size
#print axioms lifted_bound
#print axioms lower

end Graviterra.Hat.Arithmetic
