import TetraStereo.Gaussian.ProbeRadius

/-!
# Graviterra — a simultaneous ambiguity at every scalar kernel

For every integral scalar sequence, the intersection of its kernel
with every codeword has exactly half the kernel's rank. All these
kernels are at distance 1/2 from every codeword simultaneously. This
uses actual splitting into complementary images and scalar invariance
of each arithmetic label.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set Function

variable {S : System} {X Y : Set (Space S)} {A : AddMonoid.End (Space S)}
  (b : ℕ → ℤ)

def strip (S : System) (b : ℕ → ℤ) := {x | scalarSeq S b x = 0}

lemma strip_named (S : System) (b : ℕ → ℤ) : Hat.Single (strip S b) :=
  ⟨_,kernel_hat S (fun n => (b n : AddMonoid.End (S.V n)))⟩

lemma keeps_strip (h : Labeled A) (hi : Injective A) (x : Space S) :
    A x ∈ strip S b ↔ x ∈ strip S b := by
  change scalarSeq S b (A x) = 0 ↔ scalarSeq S b x = 0
  rw [scalarSeq_commute S b h]
  exact ⟨fun e => hi (e.trans (map_zero A).symm),fun e => by rw [e,map_zero]⟩

lemma strip_image (h : Labeled A) (hi : Injective A) (X : Set (Space S)) :
    A '' (X ∩ strip S b) = (A '' X) ∩ strip S b := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(keeps_strip b h hi _).mpr hk⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  exact ⟨x,⟨hx,(keeps_strip b h hi _).mp hk⟩,rfl⟩

lemma strip_fixed (h : Labeled A) (hi : Bijective A) :
    A '' strip S b = strip S b := by
  ext y
  obtain ⟨x,rfl⟩ := hi.2 y
  rw [hi.1.mem_set_image,keeps_strip b h hi.1]

lemma scalar_inside (hx : Hat.Single X) {x} (h : x ∈ X) : scalarSeq S b x ∈ X :=
  scalarSeq_preserve S b (single.mp hx) (fun _ : Unit => x) h

lemma negative (hx : Hat.Single X) {x} (h : x ∈ X) : -x ∈ X := by
  obtain ⟨P,rfl⟩ := hx
  rw [← zero_sub]
  exact hat_sub P (y := fun _ : Unit => x) (hat_zero P) h

lemma split_strip (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y)
    (z : Space S) (hz : z ∈ strip S b) :
    ∃ x ∈ X ∩ strip S b, ∃ y ∈ Y ∩ strip S b, x + y = z := by
  obtain ⟨x,hx',y,hy',rfl⟩ := h.2 z
  change scalarSeq S b (x + y) = 0 at hz
  rw [map_add] at hz
  have hv : scalarSeq S b x = 0 := by
    refine h.1.subset (show scalarSeq S b x ∈ X ∩ Y from ⟨scalar_inside b hx hx',?_⟩)
    rw [(show scalarSeq S b x = 0 - scalarSeq S b y from eq_sub_iff_add_eq.mpr hz),zero_sub]
    exact negative hy (scalar_inside b hy hy')
  rw [hv,zero_add] at hz
  exact ⟨x,⟨hx',hv⟩,y,⟨hy',hz⟩,rfl⟩

theorem strip_rank (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    weight (X ∩ strip S b) + weight (Y ∩ strip S b) = weight (strip S b) := by
  obtain ⟨P,hP⟩ := single_cap hx (strip_named S b)
  obtain ⟨Q,hQ⟩ := single_cap hy (strip_named S b)
  have hi : dim (P ⊓ Q) = 0 := by
    apply (un_zero_iff _).mp
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (hat_zero _))
    rw [un_inf,hP,hQ]
    exact fun _ hz => h.1.subset ⟨hz.1.1,hz.2.1⟩
  have hs : un (P ⊔ Q) = strip S b := by
    unfold un
    rw [hat_sup]
    ext z
    constructor
    · rintro ⟨x,hx',y,hy',e⟩
      have h₁ : scalarSeq S b (x ()) = 0 := (hP.subset (show x () ∈ un P from hx')).2
      have h₂ : scalarSeq S b (y ()) = 0 := (hQ.subset (show y () ∈ un Q from hy')).2
      change scalarSeq S b z = 0
      rw [← (show x () + y () = z from congrFun e ()),map_add,h₁,h₂,add_zero]
    intro hz
    obtain ⟨x,hx',y,hy',e⟩ := split_strip b hx hy h z hz
    exact ⟨fun _ => x,hP.symm.subset hx',fun _ => y,hQ.symm.subset hy',funext fun _ => e⟩
  rw [← hP,← hQ,weight_un,weight_un,← dim_modular,hi,add_zero,← weight_un,hs]

variable {K : Type} [Field K] {ρ : RatFunc K →+* AddMonoid.End (Space S)}
  (c : Code ρ X)

include c in
theorem Code.strip_profile {a : RatFunc K} (ha : a ≠ 0) :
    weight ((ρ a '' X) ∩ strip S b) = weight (strip S b)/2 ∧
    dist (ρ a '' X) (strip S b) = 1/2 := by
  have hx := (c.image ha).1
  have hg := c.labels RatFunc.X
  have inj := (invertible ρ RatFunc.X_ne_zero).1
  have h := strip_rank b (mapped hg hx) hx (c.shifted ha)
  rw [← strip_image b hg inj,same_weight hg inj (single_cap hx (strip_named S b))] at h
  rw [dist,(c.image ha).2]
  constructor <;> linarith only [h]

#print axioms strip_named
#print axioms strip_fixed
#print axioms split_strip
#print axioms strip_rank
#print axioms Code.strip_profile

end Graviterra.Probe
