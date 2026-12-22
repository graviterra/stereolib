import TetraStereo.Gaussian.ScalarColumnDistribution
import TetraStereo.Gaussian.ScalarColumnSimple

/-!
# Graviterra — algebraic scalars and point masses

A monic old recurrence of order d produces gain one at length d+1.
Passing length d forces all mass to occur at degree d. In a simple
diagram this holds for the minimal polynomial of any algebraic scalar.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
namespace DegreeLaw

def atom (k : ℕ) : DegreeLaw where
  mass := fun i => if i = k then 1 else 0
  infinity := 0
  finite_nonneg := fun _ => by split <;> simp
  infinity_nonneg := le_rfl
  total := by
    rw [sub_zero]
    exact hasSum_ite_eq k 1

theorem point_transform (k n : ℕ) : (atom k).transform n = max ((n:ℝ) - (k:ℝ)) 0 := by
  classical
  simp only [transform,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range]
  split
  · next h => exact (max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h.le))).symm
  · next h => exact (max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_gt h)))).symm

theorem eq_atom {p : DegreeLaw} {d : ℕ} (h : p.transform d = 0)
    (e : 1 ≤ p.transform (d+1)) : p = atom d := by
  have a : p.mass d = p.transform (d+1) := by
    have f := step p d
    rw [h,sub_zero,cdf,Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => (no_mass p d).mp h i (Finset.mem_range.mp hi)),zero_add] at f
    exact f.symm
  have b : p.mass d ≤ 1 - p.infinity := by
    simpa only [Finset.sum_singleton,p.total.tsum_eq] using
      p.total.summable.sum_le_tsum {d} (fun i _ => p.finite_nonneg i)
  have one : p.mass d = 1 := le_antisymm (b.trans (sub_le_self _ p.infinity_nonneg)) (e.trans_eq a.symm)
  refine DegreeLaw.ext (funext fun i => ?_) (by change p.infinity = 0; linarith [p.infinity_nonneg])
  change p.mass i = if i = d then 1 else 0
  split
  · next h => exact h ▸ one
  next h =>
    have m := p.total.summable.sum_le_tsum {i,d} (fun j _ => p.finite_nonneg j)
    rw [Finset.sum_pair h,one,p.total.tsum_eq] at m
    exact le_antisymm (by linarith only [p.infinity_nonneg,m]) (p.finite_nonneg i)

end DegreeLaw

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {d : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))

include hd cl l hc keep named

theorem point_mass (ha : IsAlgebraic B c) (eq : (minpoly B c).natDegree = d+1)
    (den : Density D (f c) d) : distribution hd cl l hc keep = DegreeLaw.atom d := by
  apply DegreeLaw.eq_atom
  · rw [representation]
    exact (passing hd hc cl l).mp den
  rw [representation,← eq]
  obtain ⟨b,hb⟩ := min_recurrence ha
  have hp := equation_old (coeffMaps f b) l (fun i => named (b i))
  apply le_trans _ (le_potential hd cl l hc hp)
  rw [gain,unit_column f hb hc (hd hp),equation_rank _ (hd hp),mul_one,add_sub_cancel_left]

theorem simple_atom (hs : ColumnInvariant.Simple D) (cen : ColumnInvariant.Center D f B)
    (ha : IsAlgebraic B c) (eq : (minpoly B c).natDegree = d+1) :
    distribution hd cl l hc keep = DegreeLaw.atom d :=
  point_mass hd cl l hc keep named ha eq
    ((degree_iff hd cl l hc keep hs cen named ha).mpr (eq.symm ▸ Nat.lt_succ_self d))

#print axioms DegreeLaw.point_transform
#print axioms DegreeLaw.eq_atom
#print axioms point_mass
#print axioms simple_atom

end Graviterra.ScalarIteration
end
