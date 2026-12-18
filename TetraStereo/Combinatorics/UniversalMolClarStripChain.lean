import TetraStereo.Combinatorics.UniversalMolClarStripComponents

/-! # Reading a component off its chain of cells

There are two inclusions for the active edge set. Every perimeter
bond is active. Every active bond of the component belongs to a cell
in the chain. No inclusion of all internal edges is required.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Z Q : Perm I}
  {A : Finset (Perm I)} {T : Finset (Sites I)} {a : Chart E}
  {B : Finset Point} {S : Finset (Face B)} {h : Face B → ℤ}

structure Chain (a : Chart E) (A : Finset (Perm I)) (S : Finset (Face B)) : Prop where
  segment : Segment S
  large : 2 < (sites a S).card
  closed : ∀ W ∈ A, internal W (sites a S)
  component : ∀ v ∈ sites a S, cluster A v = sites a S
  perimeter : ∀ v, v ∈ sites a S ↔ ∃ e, Wall (net a B) S e ∧ star v e
  wall : ∀ e, Wall (net a B) S e → Used A e
  confined : ∀ e, Sum.inr (R e) ∈ sites a S → Used A e → Touching (net a B) S e

theorem Chain.edges (C : Chain a A S) {e : Edge E} (m : Sum.inr (R e) ∈ sites a S)
    (u : Used A e) : Wall (net a B) S e ∨ PairIn (net a B) S e := by
  have t := C.confined e m u
  unfold Wall PairIn Out Into Touching at *
  tauto

variable (H : Region a Z Q S) (G : Solid a B) (line : Segment S)
    (env : Envelope a A P T S h) (base : P ∈ A) (ok : ∀ W ∈ A, Allowed E W)

include H G line env ok

theorem Region.mobile (r : I) :
    Sum.inr r ∈ sites a S ↔ Sum.inr r ∈ T ∧ Mobile A P r := by
  constructor
  · intro m
    rw [H.sites_eq G line,in_block] at m
    obtain ⟨t,V,v,g⟩ := env.wall _ (.inl (H.start m))
    obtain ⟨_,W,w,k⟩ := env.wall _ (.inr (H.stop m))
    refine ⟨t,?_⟩
    by_cases e : V r = P r
    · exact ⟨W,w,fun f => m (k.symm.trans (f.trans (e.symm.trans g)))⟩
    exact ⟨V,v,e⟩
  · rintro ⟨t,V,v,n⟩
    exact at_right (e := chosen (ok V v) r) (env.covers _ t ⟨V,v,n⟩ ⟨V,v,rfl⟩)

theorem Region.chain :
    Chain a A S := by
  have wall : ∀ e, Wall (net a B) S e → Used A e := fun e w => (env.wall e w).2
  have confined (e : Edge E) (m : Sum.inr (R e) ∈ sites a S) (u : Used A e) :
      Touching (net a B) S e := by
    obtain ⟨t,mv⟩ := (H.mobile G line env ok _).mp m
    exact env.covers e t mv u
  have closed : ∀ W ∈ A, internal W (sites a S) := by
    intro W hw
    have z : internal Z (sites a S) := by rw [H.sites_eq G line];intro r;simp
    exact forward_internal z fun r m => at_left (e := chosen (ok W hw) r)
      (confined _ m ⟨W,hw,rfl⟩)
  exact ⟨line,line.large G,closed,H.cluster G line wall closed,H.perimeter G line,wall,confined⟩

include base

theorem Region.identify (pool : internal P T) :
    sites a S = T ∩ block P (Mobile A P) := by
  ext v
  cases v with
  | inr r =>
    rw [mem_inter,in_block]
    exact H.mobile G line env ok r
  | inl l =>
    have c := (H.chain G line env ok).closed P base (P.symm l)
    have t := pool (P.symm l)
    rw [P.apply_symm_apply] at c t
    rw [c,mem_inter,t,in_left]
    exact H.mobile G line env ok _

assert_kernel_only Region.chain
assert_kernel_only Region.identify
end
end TetraStereo.Clar.Hex.Strip
