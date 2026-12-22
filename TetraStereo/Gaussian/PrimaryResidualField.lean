import TetraStereo.Gaussian.PrimaryRational
import TetraStereo.Gaussian.PrimarySupport

/-!
# Graviterra — polynomial invertibility on the literal residual part

Rank of the kernel on the nth image is the nth increment of the kernel
profile. The increments tend to zero. On the common polynomial image
this gives injectivity by strict rank. The restricted image has full
relative rank and is contained in the residual part, giving surjectivity
by the same strictness. This is a global calculation on a faithful
carrier. Conditional pointwise ranks are not assumed strict.
-/

noncomputable section
namespace Graviterra.Primary.Ranked
open LinearMap Polynomial Filter Chain
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
  {T : Module.End K V} {G : Submodule K V}

theorem stable_free (f : ι → K[X]) (x : V) (hx : x ∈ freePart T f) :
    T x ∈ freePart T f := by
  simp only [freePart,Submodule.mem_iInf,productImage] at hx ⊢
  intro s
  let p := ∏ i ∈ s.1, f i ^ s.2
  obtain ⟨y,hy⟩ := hx s
  refine ⟨T y,?_⟩
  have e : aeval T p * T = T * aeval T p := by
    simpa only [map_mul,aeval_X] using congrArg (aeval T) (mul_comm p X)
  rw [← hy]
  exact congrArg (fun a : Module.End K V => a y) e

def Cofinal (f : ι → K[X]) :=
  ∀ p : K[X], p ≠ 0 → ∃ s : Finset ι × ℕ, p ∣ (∏ i ∈ s.1, f i ^ s.2)

theorem absorb {f : ι → K[X]} (cover : Cofinal f) (p : K[X]) (hp : p ≠ 0) :
    freePart T f ≤ LinearMap.range (aeval T p) := by
  obtain ⟨s,q,hq⟩ := cover p hp
  apply (iInf_le (productImage T f) s).trans
  rw [productImage,hq,map_mul]
  exact LinearMap.range_comp_le_range _ _

variable (R : Ranked T)

theorem image_rank (p : K[X]) (n : ℕ) :
    R.r (LinearMap.range (aeval T (p^n))) + (R.profile p).w n = 1 := by
  have h := R.nullity (p^n) R.ok_top
  rw [R.top,top_inf_eq,Submodule.map_top,map_pow] at h
  rw [map_pow,add_comm]
  exact h.symm

theorem image_step (p : K[X]) (n : ℕ) :
    R.r (LinearMap.range (aeval T (p^n)) ⊓ ker (aeval T p)) = (R.profile p).step n := by
  have ok := R.image (p^n) R.ok_top
  rw [Submodule.map_top] at ok
  have h := R.nullity p ok
  have eq : (LinearMap.range (aeval T (p^n))).map (aeval T p) =
      LinearMap.range (aeval T (p^(n+1))) := by
    rw [LinearMap.range_eq_map,← Submodule.map_comp,pow_succ',map_mul,LinearMap.range_eq_map]
    rfl
  rw [eq] at h
  unfold Profile.step
  linarith only [h,R.image_rank p n,R.image_rank p (n+1)]

theorem vanishing (p : K[X]) (absorb : ∀ n : ℕ, G ≤ LinearMap.range (aeval T (p^n))) :
    R.r (G ⊓ ker (aeval T p)) = 0 := by
  apply le_antisymm _ (R.bot.ge.trans (R.mono bot_le))
  apply ge_of_tendsto (R.profile p).step_summable.tendsto_atTop_zero
  apply Eventually.of_forall
  intro n
  rw [← R.image_step]
  exact R.mono (inf_le_inf_right _ (absorb n))

theorem invertible (strict : R.Strict) (good : R.ok G)
    (stable : ∀ x ∈ G, T x ∈ G) (p : K[X]) (intersection : R.ok (G ⊓ ker (aeval T p)))
    (absorb : ∀ n : ℕ, G ≤ LinearMap.range (aeval T (p^n))) :
    IsUnit (aeval (T.restrict stable) p) := by
  have hz := R.vanishing p absorb
  have zero : G ⊓ ker (aeval T p) = ⊥ := by
    by_contra h
    exact (strict R.ok_bot intersection (bot_lt_iff_ne_bot.mpr h)).ne (R.bot.trans hz.symm)
  have le : G.map (aeval T p) ≤ G := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← OrbitField.restrict_eval stable p (⟨x,hx⟩ : G)]
    exact Subtype.property _
  have onto : G.map (aeval T p) = G := by
    by_contra h
    have he := R.nullity p good
    rw [hz,zero_add] at he
    exact (strict (R.image p good) good (lt_of_le_of_ne le h)).ne he.symm
  rw [Module.End.isUnit_iff]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have mem : (x : V) ∈ G ⊓ ker (aeval T p) :=
      ⟨x.property,mem_ker.mpr ((OrbitField.restrict_eval stable p x).symm.trans
        (congrArg Subtype.val (mem_ker.mp hx)))⟩
    rw [zero,Submodule.mem_bot] at mem
    exact Subtype.ext mem
  intro x
  obtain ⟨y,hy,e⟩ := (show x.val ∈ G.map (aeval T p) from onto.symm ▸ x.property)
  exact ⟨⟨y,hy⟩,Subtype.ext ((OrbitField.restrict_eval stable p _).trans e)⟩

def rational (strict : R.Strict) (infima : R.Infima ι)
    (meet : ∀ {L M}, R.ok L → R.ok M → R.ok (L ⊓ M)) (f : ι → K[X]) (cover : Cofinal f)
    (ne : freePart T f ≠ ⊥) : OrbitField T (freePart T f) (RationalField K) := by
  have ok : R.ok (freePart T f) := infima.meet _ (product_anti T f) (R.ok_product f)
  apply OrbitField.of_units ne (stable_free f)
  intro p hp
  exact R.invertible strict ok _ p (meet ok (R.kernel p))
    (fun n => absorb cover _ (pow_ne_zero n hp))

end Graviterra.Primary.Ranked

#print axioms Graviterra.Primary.Ranked.image_step
#print axioms Graviterra.Primary.Ranked.vanishing
#print axioms Graviterra.Primary.Ranked.invertible
#print axioms Graviterra.Primary.Ranked.rational
