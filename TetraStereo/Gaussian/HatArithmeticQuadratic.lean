import TetraStereo.Gaussian.HatArithmeticExamples
import TetraStereo.Gaussian.HatArithmeticValue

/-!
# Graviterra — a square root of minus two is maximally noncentral

No scalar fraction can approximate an arithmetic square root of minus
two. After clearing denominators the quadratic norm has negligible
valuation. This gives a direct inverse witness for every difference.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function Set
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

lemma imageRank_le (T : Space S → Space S) : imageRank T ≤ 1 := by
  unfold imageRank weight rank
  split
  · rename_i h
    simpa using dim_bound h.choose
  exact zero_le_one

lemma imageRank_full {T : Space S → Space S} (ht : Surjective T) : imageRank T = 1 := by
  have hu : range T = un (⊤ : Label S Unit) := by rw [range_eq_univ.mpr ht,un,hat_top]; rfl
  rw [imageRank,hu,weight_un,dim_top]
  simp

def quadraticNorm (a s : ℕ → ℤ) := a*a + (s*s + s*s)

theorem norm_unit (d : Dyadic S N) (hn : Tendsto N (along S) atTop) {j : ℕ → ℕ}
    (hj : Slow S N j) (a : ℕ → ℤ) :
    Bijective (scalarSeq S (quadraticNorm a (digits j))) := by
  let b := quadraticNorm a (digits j)
  have ht : Tendsto (fun i => 1/(N i:ℝ)) (along S) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  unfold Slow at hj
  have hm := ((tendsto_const_nhds (x := (2:ℝ))).mul hj).add ht
  rw [mul_zero,add_zero] at hm
  apply liftEnd_bijective S (fun i => (b i : AddMonoid.End (S.V i)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm ?_ ?_
  · intro i
    exact size_nonneg _ _
  intro i
  change size (S.V i) (b i : AddMonoid.End (S.V i)).ker ≤ 2*((j i:ℝ)/N i)+1/N i
  rw [(d.free i).scalar_exact (d.pos i),truncated,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hq : bits (N i) (b i) ≤ 2*j i + 1 := by
    dsimp only [b,quadraticNorm,Pi.add_apply,Pi.mul_apply,digits]
    rw [← two_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact quadratic _ _ _
  exact_mod_cast hq

theorem quadratic_distance (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : AddMonoid.End (Space S)) (ht : HasGraph T) (hsq : T*T = -(1+1))
    {Z : Space S → Space S} (hz : IsCentral Z) : distance T Z = 1 := by
  obtain ⟨j,a,hj,ha⟩ := (central_iff d hn _).mp hz
  let s := scalarSeq S (digits j)
  let v := scalarSeq S a
  have hZ (x) : Z (s x) = v x := right_clear hz.1 ha x
  have hT (x) : T (T x) = -(x+x) := DFunLike.congr_fun hsq x
  have h₁ (x) : s (T x) = T (s x) := scalarSeq_commute S _ ht x
  have h₂ (x) : s (v x) = v (s x) := scalarSeq_commute S _ (scalarSeq_graph S a) x
  have h₃ (x) : T (v x) = v (T x) := (scalarSeq_commute S _ ht x).symm
  apply imageRank_full
  intro y
  obtain ⟨x,hx⟩ := (norm_unit d hn hj a).2 (-y)
  rw [quadraticNorm,map_add,map_mul,map_add,map_mul] at hx
  change v (v x) + (s (s x) + s (s x)) = -y at hx
  refine ⟨s (T (s x) + v x),?_⟩
  change T (s (T (s x) + v x)) - Z (s (T (s x) + v x)) = y
  rw [hZ,map_add s,h₁,h₂,map_add T,hT,h₃,map_add v,← neg_neg y,← hx]
  abel

#print axioms imageRank_le
#print axioms imageRank_full
#print axioms norm_unit
#print axioms quadratic_distance

end Graviterra.Hat.Arithmetic
