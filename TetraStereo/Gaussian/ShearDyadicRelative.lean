import TetraStereo.Gaussian.ShearDyadicOverCenter
import TetraStereo.Gaussian.ShearDyadicSetup

/-!
# Graviterra — the coefficient and comparison fields may differ

A central field of coefficients acts on the old diagram. Its rational
functions in the shear then act there as well. Every nonconstant function
admits the same comparison scheme with the original field. In particular
no embedding between the two fields is required.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms CubicFunction Polynomial
open scoped nonZeroDivisors

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (ρ : RatFunc K →+* AddMonoid.End V)
  (F : Family H (fun z => ρ z))

local notation "ι" => algebraMap K[X] (RatFunc K)

theorem field_bijective {z : RatFunc K} (hz : z ≠ 0) : Bijective (ρ z) := by
  have L : LeftInverse (ρ z⁻¹) (ρ z) := by
    intro x
    change (ρ z⁻¹ * ρ z) x = x
    rw [← _root_.map_mul,inv_mul_cancel₀ hz,_root_.map_one]
    rfl
  have R : RightInverse (ρ z⁻¹) (ρ z) := by
    intro x
    change (ρ z * ρ z⁻¹) x = x
    rw [← _root_.map_mul,mul_inv_cancel₀ hz,_root_.map_one]
    rfl
  exact ⟨L.injective,R.surjective⟩

include F in
theorem keep {I : Type} [Fintype I] (T : Ranks H) {P : Set (I → V)} (hp : H.alg.has P)
    (hc : ∀ a, ∀ v ∈ P, ρ (RatFunc.C a) ∘ v ∈ P)
    (hx : ∀ v ∈ P, ρ RatFunc.X ∘ v ∈ P) (z : RatFunc K) :
    ∀ v ∈ P, ρ z ∘ v ∈ P := by
  have polynomial_keep (p : K[X]) : ∀ v ∈ P, ρ (ι p) ∘ v ∈ P := by
    induction p using Polynomial.induction_on with
    | C a => exact hc a
    | add p q h g =>
      intro v hv
      rw [_root_.map_add,_root_.map_add]
      have t := H.diff hp (h v hv) (H.diff hp (H.zero hp) (g v hv))
      rw [zero_sub,sub_neg_eq_add] at t
      exact t
    | monomial k a ih =>
      rw [pow_succ,← mul_assoc,_root_.map_mul _ _ X,RatFunc.algebraMap_X,_root_.map_mul]
      exact fun v hv => ih _ (hx v hv)
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * ι q.val = ι p at e
  have hq : ι q.val ≠ 0 := fun hz => mem_nonZeroDivisors_iff_ne_zero.mp q.property
    (RatFunc.algebraMap_injective K (hz.trans (_root_.map_zero _).symm))
  let L := AddEquiv.ofBijective (ρ (ι q.val)) (field_bijective ρ hq)
  have eq := stabilized T (L := L) (F.has _) hp (polynomial_keep q.val)
  intro v hv
  obtain ⟨w,hw,he⟩ := eq.symm.subset (polynomial_keep p v hv)
  have same : w = ρ z ∘ v := by
    funext i
    apply L.injective
    refine (congrFun he i).trans ?_
    change ρ (ι p) (v i) = (ρ (ι q.val) * ρ z) (v i)
    rw [← _root_.map_mul,mul_comm,e]
  rwa [← same]

variable (M : Setup H D C q U)

include M F in
theorem relative
    (base : ∀ c, Central H (C c)) (hc : ∀ a, Central H (ρ (RatFunc.C a)))
    (hx : ∀ i, ρ RatFunc.X ^ (3^i) = U i) (stable : ∀ z, Preserves D (ρ z))
    {z : RatFunc K} (hz : Nonconstant z) :
    Setup H D C q (CubicFunction.orbit ρ z) := by
  have x0 : ρ RatFunc.X = U 0 := by simpa using hx 0
  have sep (a : E) (i : ℕ) (x : V) (e : C a x = ρ (variablePower i z) x) : x = 0 := by
    have g := separation M ρ F hc hx (nonconstant_orbit hz i) (Y := C a) (.inr (base a))
    apply g.invertible.1
    change C a x - ρ (variablePower i z) x = C a 0 - ρ (variablePower i z) 0
    rw [e,sub_self,_root_.map_zero,_root_.map_zero,sub_zero]
  have joint : Family H (mix C q (CubicFunction.orbit ρ z)) := by
    constructor
    · rintro (i|i)
      · exact M.ordinary.has (q i)
      exact F.has _
    · rintro (i|i) (j|j)
      · exact M.ordinary.commute (q i) (q j)
      · exact (base (q i)).2 _ (F.has _)
      · exact fun x => ((base (q j)).2 _ (F.has _) x).symm
      exact F.commute _ _
    rintro (i|i) (j|j) h
    · exact M.ordinary.sep _ _ (M.inj.ne (fun e => h (congrArg Sum.inl e)))
    · exact sep _ _
    · exact fun x e => sep _ _ x e.symm
    exact F.sep _ _ ((orbit_injective hz).ne (fun e => h (congrArg Sum.inr e)))
  refine ⟨M.ranks,M.old,M.inj,M.ordinary,joint,?_,M.keepC,fun i => stable _,?_⟩
  · exact fun c i => (base c).2 _ (F.has _)
  intro i
  obtain ⟨L,hl,ho,hu,hL⟩ := M.orbit i
  refine ⟨L,hl,ho,?_,hL⟩
  let Z : AddMonoid.End V := L.toAddMonoidHom
  have s : Z * ρ RatFunc.X = ρ RatFunc.X ^ (3^i) * Z := by
    rw [hx i,x0]
    exact AddMonoidHom.ext hu
  have comm (a : K) : Z * ρ (RatFunc.C a) = ρ (RatFunc.C a) * Z :=
    AddMonoidHom.ext (fun x => ((hc a).2 L hl x).symm)
  rw [orbit_zero]
  exact DFunLike.congr_fun (CubicFunction.transport ρ i Z comm s z)

#print axioms field_bijective
#print axioms keep
#print axioms relative

end Graviterra.Shear.OrbitTest
end
