import TetraStereo.Gaussian.HatArithmeticLimit

/-!
# Graviterra — all central graphs are scalar fractions

On the actual function-space realization, the arithmetic center is exactly
the scalar fractions with sublinear powers of two as denominators. This
includes an equivalent test by preservation of all arithmetic predicates
and the corresponding setwise statement for central units.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Set Filter

variable {S : System} {N : ℕ → ℕ}

def Fraction (N : ℕ → ℕ) (T : Space S → Space S) : Prop :=
  ∃ (j : ℕ → ℕ) (a : ℕ → ℤ), Slow S N j ∧
    ∀ x, scalarSeq S (digits j) (T x) = scalarSeq S a x

def IsCentral (T : Space S → Space S) : Prop :=
  HasGraph T ∧ ∀ F : Space S → Space S, HasGraph F → ∀ x, T (F x) = F (T x)

def Preserves (T : Space S → Space S) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Label S I) (x : I → Space S), x ∈ hat P → T ∘ x ∈ hat P

def Fixes (T : Space S → Space S) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Label S I), (fun x => T ∘ x) '' hat P = hat P

theorem Preserves.commutes {T : Space S → Space S} (h : Preserves T)
    (F : Space S → Space S) (hf : HasGraph F) (x : Space S) : T (F x) = F (T x) := by
  obtain ⟨P,hP⟩ := hf
  have v := h P
  rw [hP] at v
  exact Eq.symm (v (fun i => cond i (F x) x) rfl)

theorem scalar_iff (a : ℕ → ℤ) (hi : Injective (scalarSeq S a))
    {I : Type} [Fintype I] (P : Label S I) (x : I → Space S) :
    scalarSeq S a ∘ x ∈ hat P ↔ x ∈ hat P :=
  keep_iff_of_injective S (fun i => (a i : AddMonoid.End (S.V i))) P hi
    (scalarSeq_preserve S a ⟨P,rfl⟩) x

theorem Fraction.named (d : Dyadic S N) {T : Space S → Space S} (h : Fraction N T) :
    HasGraph T := by
  obtain ⟨j,a,hj,ha⟩ := h
  exact (graph_iff d T).mpr ⟨j,fun i => (a i : AddMonoid.End (S.V i)),hj,ha⟩

theorem Fraction.preserves (d : Dyadic S N) {T : Space S → Space S} (h : Fraction N T) :
    Preserves T := by
  obtain ⟨j,a,hj,ha⟩ := h
  intro I _ P x hx
  apply (scalar_iff _ (slow_bijective d hj).1 P _).mp
  rw [show scalarSeq S (digits j) ∘ T ∘ x = scalarSeq S a ∘ x from funext fun i => ha (x i)]
  exact scalarSeq_preserve S a ⟨P,rfl⟩ x hx

theorem central_iff (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (T : Space S → Space S) :
    IsCentral T ↔ Fraction N T := by
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨j,B,hj,hb⟩ := clear d ht
    have he (C : Operators S) : liftEnd S B * liftEnd S C = liftEnd S C * liftEnd S B := by
      apply AddMonoidHom.ext
      intro x
      change liftEnd S B (liftEnd S C x) = liftEnd S C (liftEnd S B x)
      rw [← hb,← hb,hc _ (named_graph S C),scalarSeq_commute S _ (named_graph S C)]
    obtain ⟨a,ha⟩ := integral_scalar d hn B he
    exact ⟨j,a,hj,fun x => (hb x).trans (DFunLike.congr_fun ha x)⟩
  intro h
  exact ⟨h.named d,Preserves.commutes (h.preserves d)⟩

theorem central_preservation (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : Space S → Space S) : IsCentral T ↔ HasGraph T ∧ Preserves T :=
  ⟨fun h => ⟨h.1,((central_iff d hn T).mp h).preserves d⟩,
    fun h => ⟨h.1,Preserves.commutes h.2⟩⟩

theorem fixed_iff (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : Space S → Space S) : HasGraph T ∧ Fixes T ↔ IsCentral T ∧ Bijective T := by
  constructor
  · rintro ⟨ht,hf⟩
    have hc : IsCentral T := (central_preservation d hn _).mpr ⟨ht,by
      intro I _ P x hx
      exact (hf P).subset (mem_image_of_mem _ hx)⟩
    have hs : Surjective T := by
      intro y
      have he := hf (⊤ : Label S Unit)
      rw [hat_top] at he
      obtain ⟨x,_,hx⟩ := he.symm.subset (mem_univ (fun _ : Unit => y))
      exact ⟨x (),congrFun hx ()⟩
    obtain ⟨j,B,hj,hb⟩ := clear d ht
    have he : ⇑(liftEnd S B) = scalarSeq S (digits j) ∘ T := (funext hb).symm
    have hsur : Surjective (liftEnd S B) := he.symm ▸ (slow_bijective d hj).2.comp hs
    exact ⟨hc,fun x y h => (liftEnd_surjective_iff S B).mp hsur
      ((hb x).symm.trans ((congrArg _ h).trans (hb y))),hs⟩
  rintro ⟨hc,hi,hs⟩
  refine ⟨hc.1,?_⟩
  obtain ⟨j,a,hj,ha⟩ := (central_iff d hn T).mp hc
  have hin : Injective (scalarSeq S a) := by
    intro x y h
    exact hi ((slow_bijective d hj).1 ((ha x).trans (h.trans (ha y).symm)))
  intro I _ P
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ((central_preservation d hn _).mp hc).2 P x hx
  intro y hy
  choose x hx using fun i => hs (y i)
  refine ⟨x,(scalar_iff a hin P x).mp ?_,funext hx⟩
  have he : scalarSeq S a ∘ x = scalarSeq S (digits j) ∘ y :=
    funext fun i => (ha (x i)).symm.trans (congrArg _ (hx i))
  rw [he]
  exact scalarSeq_preserve S _ ⟨P,rfl⟩ y hy

#print axioms Fraction.preserves
#print axioms central_iff
#print axioms central_preservation
#print axioms fixed_iff

end Graviterra.Hat.Arithmetic
