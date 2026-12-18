import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TetraStereo.Combinatorics.UniversalSpinCharacter
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A dimension criterion for arbitrary groups with unitary actions

An analogue of Hall's condition for equivariant maps. Every subspace must
have a collective image at least as large as itself. No group average,
topology, finite generation, or restriction on degeneracy is needed.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinCharacter
open Module LinearMap

variable {G V W : Type*} [Group G]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

def Preserves (ρ : G →* End ℂ V) : Prop :=
  ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y

variable (ρ : G →* End ℂ V) (σ : G →* End ℂ W)

private theorem proj_inter (hρ : Preserves ρ) (S : Submodule ℂ V)
    (hs : ∀ g x, x ∈ S → ρ g x ∈ S) :
    Intertwines ρ ρ S.starProjection.toLinearMap := by
  intro g x
  change S.starProjection (ρ g x) = ρ g (S.starProjection x)
  apply S.eq_starProjection_of_mem_of_inner_eq_zero (hs g _ (S.starProjection_apply_mem x))
  intro w hw
  have hw' : ρ g (ρ g⁻¹ w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← map_sub, ← hw', hρ]
  exact S.starProjection_inner_eq_zero x _ (hs _ _ hw)

private theorem unitary_split (hρ : Preserves ρ) (hσ : Preserves σ)
    (f : V →ₗ[ℂ] W) (hf : Intertwines ρ σ f) :
    ∃ d : W →ₗ[ℂ] V, Intertwines σ ρ d ∧ ∀ v, f (d (f v)) = f v := by
  let p := (ker f).starProjection.toLinearMap
  let q := f.range.starProjection.toLinearMap
  have hp : Intertwines ρ ρ p := by
    apply proj_inter ρ hρ
    intro g x hx
    rw [mem_ker, hf, mem_ker.mp hx, map_zero]
  have hq : Intertwines σ σ q := by
    apply proj_inter σ hσ
    rintro g _ ⟨x,rfl⟩
    exact ⟨ρ g x, hf g x⟩
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let d := (1 - p : End ℂ V) ∘ₗ s ∘ₗ f.range.orthogonalProjection.toLinearMap
  have filter (x : V) : f (p x) = 0 := (ker f).starProjection_apply_mem x
  have fd (w : W) : f (d w) = q w := by
    let z := f.range.orthogonalProjection w
    change f (s z - p (s z)) = z.val
    rw [map_sub, filter, sub_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs z)
  have pd (w : W) : p (d w) = 0 := by
    let z := s (f.range.orthogonalProjection w)
    have eq : p (p z) = p z := Submodule.starProjection_eq_self_iff.mpr (filter z)
    change p (z - p z) = 0
    rw [map_sub, eq, sub_self]
  refine ⟨d, ?_, fun v => (fd _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨v,rfl⟩)⟩
  intro g w
  let x := d (σ g w) - ρ g (d w)
  have hx : x ∈ ker f := by
    unfold x
    rw [mem_ker, map_sub, fd, hf, fd, hq, sub_self]
  have px : p x = x := Submodule.starProjection_eq_self_iff.mpr hx
  apply sub_eq_zero.mp
  change x = 0
  rw [← px]
  unfold x
  rw [map_sub, pd, hp, pd, map_zero, sub_zero]

omit [FiniteDimensional ℂ W] in
private theorem least_nullity (ρ : G →* End ℂ V) (σ : G →* End ℂ W) :
    ∃ f : V →ₗ[ℂ] W, Intertwines ρ σ f ∧
      ∀ h : V →ₗ[ℂ] W, Intertwines ρ σ h → ker h ≤ ker f → ker f ≤ ker h := by
  classical
  let P := fun n : ℕ => ∃ f : V →ₗ[ℂ] W, Intertwines ρ σ f ∧ finrank ℂ (ker f) = n
  have hP : ∃ n, P n := ⟨_, 0, by intro g v; simp, rfl⟩
  obtain ⟨f, hf, hm⟩ := Nat.find_spec hP
  refine ⟨f, hf, fun h hh hle => ?_⟩
  by_contra hn
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
  rw [hm] at strict
  exact (Nat.find_min' hP (show P _ from ⟨h, hh, rfl⟩)).not_gt strict


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem residual (f : V →ₗ[ℂ] W) (hf : Intertwines ρ σ f)
    (hm : ∀ h : V →ₗ[ℂ] W, Intertwines ρ σ h → ker h ≤ ker f → ker f ≤ ker h)
    (d : W →ₗ[ℂ] V) (hd : Intertwines σ ρ d) (hi : ∀ v, f (d (f v)) = f v)
    (a : V →ₗ[ℂ] W) (ha : Intertwines ρ σ a) (v : V) (hv : f v = 0) :
    f (d (a v)) = a v := by
  let q : End ℂ W := 1 - f ∘ₗ d
  let h := q ∘ₗ a
  have inter : Intertwines ρ σ (f + h) := by
    intro g x
    simp only [h, q, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      Module.End.one_apply, ha g, hd g, hf g, map_sub, map_add]
  have kle : ker (f + h) ≤ ker f := by
    intro x hx
    have hx' : f x + (a x - f (d (a x))) = 0 := hx
    have eq := congrArg (fun y => f (d y)) hx'
    simp only [map_add, map_sub, map_zero, hi, sub_self, add_zero] at eq
    exact eq
  have hh := hm (f + h) inter kle (show v ∈ ker f from hv)
  change f v + (a v - f (d (a v))) = 0 at hh
  rw [hv, zero_add, sub_eq_zero] at hh
  exact hh.symm


/-- All symmetry-compatible linear maps take S into T. -/
def Trapped (S : Submodule ℂ V) (T : Submodule ℂ W) : Prop :=
  ∀ a : V →ₗ[ℂ] W, Intertwines ρ σ a → ∀ x ∈ S, a x ∈ T

omit [FiniteDimensional ℂ W] in
private theorem restrict_count (f : V →ₗ[ℂ] W) (S : Submodule ℂ V) :
    finrank ℂ (S.map f) + finrank ℂ (S ⊓ ker f : Submodule ℂ V) = finrank ℂ S := by
  have e : (ker (f ∘ₗ S.subtype)).map S.subtype = S ⊓ ker f := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.2,hv⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
  have h := (f ∘ₗ S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  rw [← e, Submodule.finrank_map_subtype_eq]
  exact h

/-- A min-max formula for the number of dimensions that cannot be matched.
One equivariant map and one pair of subspaces simultaneously attain the bounds. -/
theorem unitary_minmax (hρ : Preserves ρ) (hσ : Preserves σ) :
    ∃ (f : V →ₗ[ℂ] W) (S : Submodule ℂ V) (T : Submodule ℂ W),
      Intertwines ρ σ f ∧ Trapped ρ σ S T ∧
      finrank ℂ S = finrank ℂ T + finrank ℂ (ker f) ∧
      ∀ (h : V →ₗ[ℂ] W) (X : Submodule ℂ V) (Y : Submodule ℂ W),
        Intertwines ρ σ h → Trapped ρ σ X Y →
        finrank ℂ X ≤ finrank ℂ Y + finrank ℂ (ker h) := by
  obtain ⟨f,hf,hm⟩ := least_nullity ρ σ
  obtain ⟨d,hd,hi⟩ := unitary_split ρ σ hρ hσ f hf
  let B := {x : V | ∃ (a : End ℂ V) (v : V), Intertwines ρ ρ a ∧ f v = 0 ∧ a v = x}
  let S := Submodule.span ℂ B
  have incl : ker f ≤ S := by
    intro v hv
    exact Submodule.subset_span ⟨1,v,by intro g w; rfl,hv,rfl⟩
  refine ⟨f,S,S.map f,hf,?_,?_,?_⟩
  · intro a ha
    suffices le : S ≤ (S.map f).comap a from fun x hx => le hx
    apply Submodule.span_le.mpr
    rintro x ⟨b,v,hb,hv,rfl⟩
    have hab : Intertwines ρ σ (a ∘ₗ b) := by
      intro g w
      rw [comp_apply, hb, ha, comp_apply]
    have hdab : Intertwines ρ ρ (d ∘ₗ a ∘ₗ b) := by
      intro g w
      rw [comp_apply, hab, hd]
      rfl
    exact ⟨d (a (b v)), Submodule.subset_span ⟨d ∘ₗ a ∘ₗ b,v,hdab,hv,rfl⟩,
      residual ρ σ f hf hm d hd hi _ hab v hv⟩
  · have e : (S ⊓ ker f : Submodule ℂ V) = ker f := inf_eq_right.mpr incl
    have h := restrict_count f S
    rw [e] at h
    exact h.symm
  · intro h X Y hh trap
    have le : X.map h ≤ Y := by
      rintro _ ⟨x,hx,rfl⟩
      exact trap h hh x hx
    exact (restrict_count h X).symm.le.trans (Nat.add_le_add
      (Submodule.finrank_mono le) (Submodule.finrank_mono inf_le_right))

assert_kernel_only unitary_minmax


/-- A symmetry return test for arbitrary groups acting unitarily.
The right side requires dimensions and the common linear commutation equations. -/
theorem unitary_iff (hρ : Preserves ρ) (hσ : Preserves σ) :
    (∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ g v) = σ g (e v)) ↔
    finrank ℂ V = finrank ℂ W ∧
      ∀ (S : Submodule ℂ V) (T : Submodule ℂ W), Trapped ρ σ S T →
        finrank ℂ S ≤ finrank ℂ T := by
  obtain ⟨f,S,T,hf,trap,hsharp,lower⟩ := unitary_minmax ρ σ hρ hσ
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e.finrank_eq, fun X Y h => ?_⟩
    have h' := lower e.toLinearMap X Y he h
    have he' : ker e.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
    rw [he', finrank_bot, add_zero] at h'
    exact h'
  · rintro ⟨dim,nonshrink⟩
    have hz : finrank ℂ (ker f) = 0 := by
      have hn := nonshrink S T trap
      omega
    have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    exact ⟨f.linearEquivOfInjective inj dim,hf⟩

assert_kernel_only unitary_iff


private def checks (s : Finset G) : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := {f | ∀ g ∈ s, ∀ v, f (ρ g v) = σ g (f v)}
  add_mem' := by
    intro f h hf hh g hg v
    simp only [LinearMap.add_apply, map_add, hf g hg v, hh g hg v]
  zero_mem' := by intro g _ v; simp
  smul_mem' := by
    intro c f hf g hg v
    simp only [LinearMap.smul_apply, map_smul, hf g hg v]

/-- A finite certificate even for infinite groups. At most dim V times dim W
group elements cut out exactly the full space of equivariant maps. -/
theorem finite_checks :
    ∃ s : Finset G, s.card ≤ finrank ℂ V * finrank ℂ W ∧
      ∀ f : V →ₗ[ℂ] W, Intertwines ρ σ f ↔ ∀ g ∈ s, ∀ v, f (ρ g v) = σ g (f v) := by
  classical
  suffices aux : ∀ n : ℕ, ∀ t : Finset G, finrank ℂ (checks ρ σ t) ≤ n →
      ∃ s : Finset G, s.card ≤ t.card + n ∧
        ∀ f ∈ checks ρ σ s, Intertwines ρ σ f by
    have ub := Submodule.finrank_le (checks ρ σ ∅)
    rw [Module.finrank_linearMap] at ub
    obtain ⟨s,hs,p⟩ := aux _ ∅ ub
    exact ⟨s, by simpa using hs, fun f => ⟨fun h g _ => h g,p f⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t le
    by_cases h : ∀ f ∈ checks ρ σ t, Intertwines ρ σ f
    · exact ⟨t,Nat.le_add_right _ _,h⟩
    unfold Intertwines at h
    obtain ⟨f,h⟩ := not_forall.mp h
    obtain ⟨hf,h⟩ := Classical.not_imp.mp h
    obtain ⟨g,h⟩ := not_forall.mp h
    obtain ⟨v,ne⟩ := not_forall.mp h
    have lt : checks ρ σ (insert g t) < checks ρ σ t := by
      refine lt_of_le_not_ge (fun _ hk i hi => hk i (Finset.mem_insert_of_mem hi)) ?_
      exact fun back => ne (back hf g (Finset.mem_insert_self g t) v)
    have dim := (Submodule.finrank_lt_finrank_of_lt lt).trans_le le
    obtain ⟨s,hs,p⟩ := ih _ dim _ le_rfl
    have c := Finset.card_insert_le g t
    exact ⟨s,by omega,p⟩

assert_kernel_only finite_checks

end TetraStereo.Combinatorics.SpinCharacter
