import TetraStereo.Gaussian.HatReadout
import TetraStereo.Gaussian.HatEnd

/-!
# Graviterra — exact rank and preservation tests for stage operators

The literal kernel and image of a lifted operator are hats of the
finite kernels and images. Consequently injectivity, surjectivity and
full rank are equivalent. Equality of two lifts and preservation of any
label have exact characterizations by limiting finite defects.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {I : Type} (S : System) (T : Operators S)

def eachMap (I : Type) : Maps S I I := fun n =>
  { toFun := fun x => T n ∘ x
    map_zero' := by ext; exact map_zero _
    map_add' := by intros; ext; exact map_add _ _ _ }

lemma each_ok (I : Type) : Compatible (eachMap S T I) (fun x => liftEnd S T ∘ x) :=
  fun _ => rfl

def zeroSet : Label S Unit := pull (eachMap S T Unit) ⊥
def outputSet : Label S Unit := push (eachMap S T Unit) ⊤

lemma kernel_hat : un (zeroSet S T) = {x | liftEnd S T x = 0} := by
  unfold un zeroSet
  rw [hat_pull _ (each_ok S T Unit),hat_bot]
  ext x
  simp [funext_iff]

lemma image_hat : un (outputSet S T) = range (liftEnd S T) := by
  unfold un outputSet
  rw [hat_push _ (each_ok S T Unit),hat_top]
  ext x
  constructor
  · rintro ⟨f,_,hf⟩
    exact ⟨f (),congrFun hf ()⟩
  rintro ⟨y,rfl⟩
  exact ⟨fun _ => y,mem_univ _,rfl⟩

def kernelEquiv (n) : zeroSet S T n ≃ (T n).ker where
  toFun x := ⟨x.val (),congrFun (show T n ∘ x.val = 0 from x.property) ()⟩
  invFun x := ⟨fun _ => x.val,funext fun _ => x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def imageEquiv (n) : outputSet S T n ≃ (T n).range where
  toFun x := ⟨x.val (),by
    obtain ⟨f,_,hf⟩ := x.property
    exact ⟨f (),congrFun hf ()⟩⟩
  invFun y := ⟨fun _ => y.val,by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨fun _ => x,trivial,funext fun _ => hx⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem kernel_limit :
    Tendsto (fun n => size (S.V n) (T n).ker) (along S)
      (𝓝 (weight {x | liftEnd S T x = 0})) := by
  rw [← kernel_hat,weight_un]
  exact (dim_tendsto (zeroSet S T)).congr fun n => size_congr _ (kernelEquiv S T n)

theorem image_limit :
    Tendsto (fun n => size (S.V n) (T n).range) (along S)
      (𝓝 (weight (range (liftEnd S T)))) := by
  rw [← image_hat,weight_un]
  exact (dim_tendsto (outputSet S T)).congr fun n => size_congr _ (imageEquiv S T n)

theorem operator_nullity :
    weight (range (liftEnd S T)) + weight {x | liftEnd S T x = 0} = 1 := by
  apply tendsto_nhds_unique ((image_limit S T).add (kernel_limit S T))
  exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun n =>
    (size_self (S.V n)).symm.trans (size_map _ (T n))

lemma kernel_rank_zero (h : Injective (liftEnd S T)) :
    weight {x | liftEnd S T x = 0} = 0 := by
  rw [← kernel_hat,weight_un,← un_zero_iff,kernel_hat]
  ext x
  exact ⟨fun hx => h (hx.trans (map_zero _).symm),by rintro rfl; exact map_zero _⟩

theorem liftEnd_injective_iff : Injective (liftEnd S T) ↔
    Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0) :=
  ⟨fun hi => by simpa only [kernel_rank_zero S T hi] using kernel_limit S T,
   liftEnd_injective S T⟩

theorem liftEnd_bijective_iff : Bijective (liftEnd S T) ↔
    Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0) :=
  ⟨fun hb => (liftEnd_injective_iff S T).mp hb.1,liftEnd_bijective S T⟩

theorem liftEnd_surjective_iff : Surjective (liftEnd S T) ↔ Injective (liftEnd S T) := by
  constructor
  · intro hs
    have h := operator_nullity S T
    have hu : range (liftEnd S T) = un (⊤ : Label S Unit) := by
      rw [range_eq_univ.mpr hs,un,hat_top]
      rfl
    rw [hu,weight_un,dim_top] at h
    have hz : weight {x | liftEnd S T x = 0} = 0 := by simpa using h
    exact liftEnd_injective S T (by simpa only [hz] using kernel_limit S T)
  exact fun hi => liftEnd_surjective S T ((liftEnd_injective_iff S T).mp hi)

theorem liftEnd_zero_iff : liftEnd S T = 0 ↔
    Tendsto (fun n => size (S.V n) (T n).range) (along S) (𝓝 0) := by
  have he : weight (range (liftEnd S T)) = 0 ↔ liftEnd S T = 0 := by
    rw [← image_hat,weight_un,← un_zero_iff,image_hat]
    constructor
    · intro h
      exact AddMonoidHom.ext fun x => h.subset (mem_range_self x)
    intro h
    rw [h]
    exact range_const
  exact ⟨fun h => by simpa only [he.mpr h] using image_limit S T,
    fun ht => he.mp (tendsto_nhds_unique (image_limit S T) ht)⟩

theorem liftEnd_eq_iff (U : Operators S) : liftEnd S T = liftEnd S U ↔
    Tendsto (fun n => size (S.V n) (T n - U n).range) (along S) (𝓝 0) := by
  have e : liftEnd S (T-U) = liftEnd S T - liftEnd S U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_sub (realize S) (operate S T f) (operate S U f)
  rw [← sub_eq_zero,← e]
  exact liftEnd_zero_iff S _

theorem keep_hat_iff [Fintype I] (P : Label S I) :
    (∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) ↔
      Tendsto (spread (push (eachMap S T I) P) P) (along S) (𝓝 0) := by
  let Q := push (eachMap S T I) P
  have he : (∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) ↔ hat Q ⊆ hat P := by
    unfold Q
    rw [hat_push _ (each_ok S T I),image_subset_iff]
    exact ⟨fun h _ hu => h _ hu,fun h _ hu => h hu⟩
  rw [he,hat_subset]
  have hl := (dim_tendsto Q).sub (dim_tendsto (Q ⊓ P))
  exact ⟨fun h => by rw [h,sub_self] at hl; exact hl,
    fun ht => sub_eq_zero.mp (tendsto_nhds_unique hl ht)⟩

section
variable {S} {J : Type} (F : Maps S I J) (P : Label S I)

def restrictedKernel (n) : (restrict F P n).ker ≃ ↥((P ⊓ pull F ⊥) n) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [Fintype I] [Fintype J]

theorem map_nullity : dim P = dim (push F P) + dim (P ⊓ pull F ⊥) := by
  apply tendsto_nhds_unique (dim_tendsto P)
  apply ((dim_tendsto _).add (dim_tendsto _)).congr
  intro n
  have h := size_map (S.V n) (restrict F P n)
  rw [range_restrict,size_congr _ (restrictedKernel F P n)] at h
  exact h.symm

lemma push_equal_of_injective {φ} (hφ : Compatible F φ) (h₀ : φ 0 = 0)
    (hi : Injective φ) : dim (push F P) = dim P := by
  have he : hat (P ⊓ pull F ⊥) = hat (⊥ : Label S I) := by
    rw [hat_inf,hat_pull F hφ,hat_bot,hat_bot]
    ext x
    rw [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_singleton_iff]
    exact ⟨fun h => hi (h.2.trans h₀.symm),by rintro rfl; exact ⟨hat_zero _,h₀⟩⟩
  have hd := map_nullity F P
  rw [dim_eq_hat he,dim_bot,add_zero] at hd
  exact hd.symm

end

theorem keep_iff_of_injective [Fintype I] (P : Label S I) (hi : Injective (liftEnd S T))
    (h : ∀ u ∈ hat P, liftEnd S T ∘ u ∈ hat P) (v : I → Space S) :
    liftEnd S T ∘ v ∈ hat P ↔ v ∈ hat P := by
  let Q := push (eachMap S T I) P
  have hQ : hat Q = (fun x => liftEnd S T ∘ x) '' hat P := hat_push _ (each_ok S T I) _
  have hle : hat Q ⊆ hat P := by
    rw [hQ]
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hin : Injective (fun x : I → Space S => liftEnd S T ∘ x) :=
    fun _ _ he => funext fun i => hi (congrFun he i)
  have hd : dim Q = dim P := push_equal_of_injective _ _ (each_ok S T I)
    (funext fun _ => map_zero _) hin
  have he : hat Q = hat P := by
    by_contra ne
    exact (dim_strict hle ne).ne hd
  refine ⟨fun hv => ?_, h _⟩
  rw [← he,hQ] at hv
  obtain ⟨x,hx,hxv⟩ := hv
  exact hin hxv ▸ hx

lemma hat_zsmul (P : Label S I) (a : ℤ) {x} (hx : x ∈ hat P) : a • x ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨a • f,fun n w => (P n).zsmul_mem (hf n w) a, map_zsmul _ _ _⟩

theorem hat_smul [Fintype I] [Module ℚ (Space S)] (P : Label S I)
    (q : ℚ) {x} (hx : x ∈ hat P) : q • x ∈ hat P := by
  let F : Operators S := fun n => ((q.den : ℤ) : AddMonoid.End (S.V n))
  have e (v : Space S) : liftEnd S F v = (q.den : ℚ) • v := by
    obtain ⟨f,rfl⟩ := onto S v
    rw [← Int.cast_natCast,Int.cast_smul_eq_zsmul]
    exact map_zsmul (realize S) (q.den : ℤ) f
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hi : Injective (liftEnd S F) := by
    intro v w h
    rw [e,e] at h
    exact smul_right_injective _ hd h
  have e' (v : I → Space S) : liftEnd S F ∘ v = (q.den : ℚ) • v :=
    funext fun i => e (v i)
  have cast (z : ℤ) (v : I → Space S) : (z : ℚ) • v = z • v := by
    ext i
    change (z : ℚ) • v i = z • v i
    exact Int.cast_smul_eq_zsmul ℚ z _
  have h (u) (hu : u ∈ hat P) : liftEnd S F ∘ u ∈ hat P := by
    rw [e',← Int.cast_natCast,cast]
    exact hat_zsmul S P _ hu
  rw [← keep_iff_of_injective S F P hi h, e', ← mul_smul,Rat.den_mul_eq_num,cast]
  exact hat_zsmul S P _ hx

def subspace [Fintype I] [Module ℚ (Space S)] (P : Label S I) :
    Submodule ℚ (I → Space S) where
  carrier := hat P
  add_mem' := hat_add P
  zero_mem' := hat_zero P
  smul_mem' := fun q _ hx => hat_smul S P q hx

#print axioms kernel_limit
#print axioms image_limit
#print axioms operator_nullity
#print axioms liftEnd_bijective_iff
#print axioms liftEnd_surjective_iff
#print axioms liftEnd_eq_iff
#print axioms keep_hat_iff
#print axioms map_nullity
#print axioms keep_iff_of_injective
#print axioms hat_smul
#print axioms subspace

end Graviterra.Hat
