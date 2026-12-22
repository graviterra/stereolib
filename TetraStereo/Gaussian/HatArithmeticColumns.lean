import TetraStereo.Gaussian.HatArithmeticNested
import TetraStereo.Gaussian.HatArithmeticDiagonal
import Mathlib.Data.Finset.Prod

/-!
# Graviterra — isolating an entire coordinate without a maximal vector

For each tuple one can isolate a sufficiently large coordinate by a
rank-one map. A finite obstruction argument selects one coordinate for
all tuples. Spherical completeness then makes the coefficients of the
isolating column simultaneous. The predicate is any additive subgroup
invariant under all scalar-linear endomorphisms. No closedness is used.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Set Valued

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]
  (H : Split R V)

def column (c : I → R) (x : V) : I → V := fun i => c i • x

def Supported (s : Finset I) (P : AddSubgroup (I → V)) : Prop :=
  ∀ x ∈ P, ∀ i, i ∉ s → x i = 0

def eligible (R : Type) [CommRing R] [Module R V] (P : AddSubgroup (I → V))
    (s : Finset I) (j : I) (x : V) : Set (I → R) :=
  {c | c j = 1 ∧ (∀ i, i ∉ s → c i = 0) ∧ column c x ∈ P}

include H in
theorem Split.reach_total (x y : V) :
    (∃ T : Module.End R V, T x = y) ∨ ∃ T : Module.End R V, T y = x := by
  obtain ⟨a,u,l,hu,hl⟩ := H.piece x
  obtain ⟨b,v,m,hv,hm⟩ := H.piece y
  rcases le_total (H.value a) (H.value b) with e|e
  · obtain ⟨t,ht⟩ := H.detects _ _ e
    exact Or.inl ⟨l.smulRight (t • v),by rw [LinearMap.smulRight_apply,hl,hv,ht,mul_smul]⟩
  obtain ⟨t,ht⟩ := H.detects _ _ e
  exact Or.inr ⟨m.smulRight (t • u),by rw [LinearMap.smulRight_apply,hm,hu,ht,mul_smul]⟩

variable {s : Finset I} (P : AddSubgroup (I → V)) (hp : Invariant R (P : Set (I → V)))
include hp

lemma eligible_flat (s : Finset I) (j : I) (x : V) : Flat R (eligible R P s j x) := by
  rintro a ⟨ha,oa,ea⟩ b ⟨hb,ob,eb⟩ c ⟨hc,oc,ec⟩ t
  refine ⟨?_,fun i hi => ?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,ha,hb,hc,sub_self,smul_zero,add_zero]
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,oa i hi,ob i hi,oc i hi,sub_self,
      smul_zero,add_zero]
  have e : column (a + t • (b-c)) x =
      column a x + (t • (1 : Module.End R V)) ∘ (column b x - column c x) := by
    funext i
    change (a i + t * (b i - c i)) • x = a i • x + t • (b i • x - c i • x)
    rw [add_smul,mul_smul,sub_smul]
  rw [e]
  exact P.add_mem ea (hp _ _ (P.sub_mem eb ec))

lemma eligible_mono {s : Finset I} {j : I} {x y : V} (h : ∃ T : Module.End R V, T x = y) :
    eligible R P s j x ⊆ eligible R P s j y := by
  obtain ⟨T,rfl⟩ := h
  rintro c ⟨hc,ho,he⟩
  have e : column c (T x) = T ∘ column c x := funext fun i => (map_smul T _ _).symm
  exact ⟨hc,ho,e.symm ▸ hp T _ he⟩

include H

theorem uniform_index (hs : s.Nonempty) (supp : Supported s P) :
    ∃ j ∈ s, ∀ x ∈ P, (eligible R P s j (x j)).Nonempty := by
  classical
  by_contra no
  have f (j) (hj : j ∈ s) : ∃ x ∈ P, ¬(eligible R P s j (x j)).Nonempty := by
    by_contra h
    exact no ⟨j,hj,fun x hx => Classical.byContradiction fun e => h ⟨x,hx,e⟩⟩
  choose! x hx bad using f
  choose a u l hu hl using fun m i => H.piece (x m i)
  obtain ⟨⟨m,j⟩,hmj,hmin⟩ := (s ×ˢ s).exists_min_image (fun p => H.value (a p.1 p.2))
    (hs.product hs)
  obtain ⟨hm,hj⟩ := Finset.mem_product.mp hmj
  have dv (p i) (h : p ∈ s) (e : i ∈ s) : a m j ∣ a p i :=
    H.detects _ _ (hmin (p,i) (Finset.mem_product.mpr ⟨h,e⟩))
  obtain ⟨t,ht⟩ := dv j j hj hj
  have entry (i) : ∃ c : R, (i = j → c = 1) ∧ (i ∉ s → c = 0) ∧
      l m j (x m i) = c * a m j := by
    by_cases he : i = j
    · subst i
      exact ⟨1,fun _ => rfl,fun h => (h hj).elim,by rw [hl,one_mul]⟩
    by_cases hi : i ∈ s
    · obtain ⟨b,hb⟩ := dv m i hm hi
      exact ⟨b*l m j (u m i),fun h => (he h).elim,fun h => (h hi).elim,by
        rw [hu m i,map_smul,smul_eq_mul,hb,mul_assoc,mul_comm (a m j)]⟩
    exact ⟨0,fun h => (he h).elim,fun _ => rfl,by rw [supp _ (hx m hm) i hi,map_zero,zero_mul]⟩
  choose c hc ho he using entry
  apply bad j hj
  refine ⟨c,hc j rfl,ho,?_⟩
  let T := (l m j).smulRight (t • u j j)
  have e : column c (x j j) = T ∘ x m := by
    funext i
    change c i • x j j = l m j (x m i) • (t • u j j)
    rw [he,hu j j,ht,mul_smul,mul_smul]
  rw [e]
  exact hp T _ (hx m hm)

theorem uniform_column [Fintype I] (w : Valued R)
    (detect : ∀ a b, w.v a ≤ w.v b → a ∣ b) (sph : w.Spherical)
    (hs : s.Nonempty) (supp : Supported s P) :
    ∃ j ∈ s, ∃ c : I → R, c j = 1 ∧ (∀ i, i ∉ s → c i = 0) ∧
      ∀ x ∈ P, column c (x j) ∈ P := by
  obtain ⟨j,hj,h⟩ := uniform_index H P hp hs supp
  let E := fun x : ↥P => eligible R P s j (x.val j)
  have n : Nested E := by
    intro x y
    exact (H.reach_total (x.val j) (y.val j)).imp (eligible_mono P hp) (eligible_mono P hp)
  obtain ⟨c,hc⟩ := w.nested_finite detect sph E (fun x => h _ x.property)
    (fun x => eligible_flat P hp _ _ _) n
  exact ⟨j,hj,c,(hc 0).1,(hc 0).2.1,fun x hx => (hc ⟨x,hx⟩).2.2⟩

#print axioms Split.reach_total
#print axioms eligible_flat
#print axioms uniform_index
#print axioms uniform_column

end Graviterra.Hat.Arithmetic.Extension
