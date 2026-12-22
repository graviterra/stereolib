import TetraStereo.Gaussian.ScalarResidue
import TetraStereo.Gaussian.ScalarTransport
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — ordinary scalars are arithmetic, central, and preserve all labels

The integral action is represented by a sequence of integer multipliers.
A fraction acts by one equation between these multipliers. This proves
both the arithmetic graph condition and stability of all arithmetic labels.
-/

noncomputable section
namespace Graviterra.Dyadic

open Set Function Hat ScalarTable ScalarTerms
variable {S : Hat.System} (B : Alphabet S)

def representatives (x : Int2) : ℕ → ℤ := fun n => ((ev (B.depth n) x).val : ℤ)

lemma integral_eq (x : Int2) : integral B x = scalarSeq S (representatives B x) := by
  apply congrArg (liftEnd S)
  funext n
  apply AddMonoidHom.ext
  intro v
  change (ev (B.depth n) x).val • v = ((ev (B.depth n) x).val : ℤ) • v
  exact (natCast_zsmul v _).symm

theorem description (z : Field2) :
    ∃ a b : ℕ → ℤ, Bijective (scalarSeq S b) ∧
      ∀ x, scalarSeq S b (ordinary B z x) = scalarSeq S a x := by
  obtain ⟨a,b,hb,hz⟩ := ScalarFractions.ratio (D := Int2) z
  refine ⟨representatives B a, representatives B b,?_,?_⟩
  · rw [← integral_eq]
    exact bij_end (integral_unit B b hb)
  intro x
  rw [← integral_eq,← integral_eq,← ordinary_base,← ordinary_base]
  have eq := congrArg (ordinary B) ((mul_comm _ z).trans hz)
  rw [map_mul] at eq
  exact DFunLike.congr_fun eq x

theorem arithmetic (z : Field2) :
    (ambient S).alg.has (ScalarTerms.graph (ordinary B z)) := by
  obtain ⟨a,b,hb,he⟩ := description B z
  have eq : ScalarTerms.graph (ordinary B z) =
      {u : Bool → Space S | scalarSeq S a (u false) = scalarSeq S b (u true)} := by
    ext u
    change ordinary B z (u false) = u true ↔ _
    rw [← hb.1.eq_iff,he]
    rfl
  rw [eq]
  exact named_equation S (fun n => (a n : AddMonoid.End (S.V n)))
    (fun n => (b n : AddMonoid.End (S.V n)))

theorem ordinary_central (z : Field2) {T : Space S → Space S}
    (ht : (ambient S).alg.has (ScalarTerms.graph T)) (x : Space S) :
    ordinary B z (T x) = T (ordinary B z x) := by
  obtain ⟨a,b,hb,he⟩ := description B z
  apply hb.1
  rw [he,Hat.central S b ht,he,Hat.central S a ht]

theorem ordinary_preserves (z : Field2) : Preserves (table S) (ordinary B z) := by
  intro I _ P hp u hu
  obtain ⟨a,b,hb,he⟩ := description B z
  let L := AddEquiv.ofBijective (scalarSeq S b) hb
  have eq := stabilized (L := L) (ranks S) (has_scalar S b) hp (preserve S b hp)
  have ha := preserve S a hp u hu
  obtain ⟨v,hv,heq⟩ := eq.symm.subset ha
  have same : ordinary B z ∘ u = v := by
    funext i
    exact hb.1 ((he _).trans (congrFun heq i).symm)
  rwa [same]

theorem ordinary_family : Family (ambient S) (fun x => ordinary B x) where
  has := arithmetic B
  commute a b := ordinary_central B a (arithmetic B b)
  sep a b h x he := by
    have hj := (ordinary_bij B (a-b) (sub_ne_zero.mpr h)).1
    apply hj
    rw [(ordinary B (a-b)).map_zero,map_sub]
    exact sub_eq_zero.mpr he

#print axioms description
#print axioms arithmetic
#print axioms ordinary_central
#print axioms ordinary_preserves
#print axioms ordinary_family

end Graviterra.Dyadic
end
