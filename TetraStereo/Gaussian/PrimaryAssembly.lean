import TetraStereo.Gaussian.PrimaryLaw
import TetraStereo.Gaussian.PrimaryMixture

/-!
# Graviterra — assembly of primary and generic image ranks

The interface of the theorem isolates the geometric inputs. On each
primary restriction one supplies a common algebra of the old constant
coefficients with a nilpotent variable and the ranks of scalar powers on
constant summands. On finite direct sums of restrictions the omitted
image rank is bounded by the missing domain rank. Neither the companion
mixture nor the limit over lengths and distinct polynomials is assumed.
-/

noncomputable section
namespace Graviterra.Primary
open Filter Finset Topology

/-- Data for a single old pencil on one primary kernel of level h + 1.
The ambient algebra can be a matrix algebra over a ring of operators.
For i ≤ h its comparison evaluation is on the length i + 1 companion. -/
structure Compression (P : Profile) (h : ℕ) (sample : ℕ → ℝ) where
  R : Type*
  [ring : Ring R]
  C : Thickening R
  nil : C.n^(h+1) = 0
  actual : RankRule R
  model : ℕ → RankRule R
  coeff : R → ℝ
  test : R
  powers : ∀ k < h+1, ∀ a ∈ C.constant,
    actual.val (C.n^k*a) = (P.w (h+1) - P.w k) * coeff a
  shifts : ∀ i ≤ h, ∀ k < h+1, ∀ a ∈ C.constant,
    (model i).val (C.n^k*a) = (1 - share k i) * coeff a
  read : ∀ i ≤ h, (model i).val test = sample i

attribute [local instance] Compression.ring

namespace Compression
variable {P : Profile} {sample : ℕ → ℝ} {h : ℕ}
def value (B : Compression P h sample) := B.actual.val B.test

theorem exact (B : Compression P h sample) : B.value = P.truncate h sample := by
  unfold value
  rw [P.finite_transfer B.C h B.nil B.actual B.model B.coeff B.powers B.shifts]
  exact P.truncate_congr h B.read
end Compression

variable {ι : Type*}

namespace Law

def mean (D : Law ι) (g : ℝ) (f : ι → ℕ → ℝ) : ℝ :=
  D.weights.generic*g + ∑' p, ∑' i, D.weights.atom p i * f p i

/-- The inputs for one rank. The last inequality is the elementary
domain deficit bound on finite joint restrictions. -/
structure System (D : Law ι) (g : ℝ) (f : ι → ℕ → ℝ) where
  rank : ℝ
  arity : ℝ
  nonneg : ∀ p i, 0 ≤ f p i
  bound : ∀ p i, f p i ≤ arity
  part : ∀ p h, Compression (D.primary p) h (f p)
  bounds : ∀ (s : Finset ι) (h : ℕ),
    let y := D.weights.generic*g + ∑ p ∈ s, (part p h).value
    y ≤ rank ∧ rank ≤ y +
      arity * (1 - D.weights.generic - ∑ p ∈ s, (D.primary p).w (h+1))

variable {D D' : Law ι} {g : ℝ} {f : ι → ℕ → ℝ}
namespace System
variable (S : System D g f)

/-- First pass to all lengths for each of finitely many irreducibles. -/
theorem part_limit (p : ι) :
    Tendsto (fun h => (S.part p h).value) atTop
      (𝓝 (∑' i, D.weights.atom p i * f p i)) :=
  (D.primary p).transfer_limit (S.nonneg p) (S.bound p) _
    (fun h => (S.part p h).exact)

def partialRank (s : Finset ι) (D : Law ι) (g : ℝ) (f : ι → ℕ → ℝ) :=
  D.weights.generic*g + ∑ p ∈ s, ∑' i, D.weights.atom p i * f p i

theorem finite_bounds (s : Finset ι) :
    partialRank s D g f ≤ S.rank ∧ S.rank ≤ partialRank s D g f +
      S.arity * (1 - D.weights.generic - ∑ p ∈ s, D.weights.mass p) := by
  have hsum : Tendsto (fun h => ∑ p ∈ s, (S.part p h).value) atTop
      (𝓝 (∑ p ∈ s, ∑' i, D.weights.atom p i * f p i)) :=
    tendsto_finset_sum s fun p _ => S.part_limit p
  have hm : Tendsto (fun h => ∑ p ∈ s, (D.primary p).w (h+1)) atTop
      (𝓝 (∑ p ∈ s, D.weights.mass p)) :=
    tendsto_finset_sum s fun p _ =>
      ((D.primary p).tendsto_mass.comp (tendsto_add_atTop_nat 1))
  have ht := hsum.const_add (D.weights.generic*g)
  have he := ((tendsto_const_nhds (x := 1 - D.weights.generic)).sub hm).const_mul S.arity
  exact ⟨le_of_tendsto ht (Eventually.of_forall fun h => (S.bounds s h).1),
    ge_of_tendsto (ht.add he) (Eventually.of_forall fun h => (S.bounds s h).2)⟩

/-- Exhaust all distinct polynomial types. The omitted rank bound tends
to zero because the generic weight was computed as the complement. -/
theorem rank_eq : S.rank = D.mean g f := by
  have hm := D.weights.mass_series.hasSum
  have htail : Tendsto
      (fun s : Finset ι => S.arity * (1 - D.weights.generic - ∑ p ∈ s, D.weights.mass p))
      atTop (𝓝 0) := by
    have t := ((tendsto_const_nhds (x := 1 - D.weights.generic)).sub hm).const_mul S.arity
    simpa only [Weights.generic, sub_sub_cancel, sub_self, mul_zero] using t
  have hl : Tendsto (fun s : Finset ι => partialRank s D g f) atTop (𝓝 S.rank) := by
    have hlow := (tendsto_const_nhds (x := S.rank)).sub htail
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun s => sub_le_iff_le_add.mpr (S.finite_bounds s).2)
      (fun s => (S.finite_bounds s).1)
  have hseries : HasSum (fun p => ∑' i, D.weights.atom p i * f p i)
      (S.rank - D.weights.generic*g) := by
    have h := hl.sub_const (D.weights.generic*g)
    exact h.congr fun s => by
      rw [partialRank, add_sub_cancel_left]
  rw [mean, hseries.tsum_eq, add_sub_cancel]

/-- Two systems can use entirely different representing rings and maps.
Matching kernel profiles and old generic and companion tests force the
same rank. -/
theorem same (S' : System D' g f)
    (he : ∀ p k, (D.primary p).w k = (D'.primary p).w k) : S.rank = S'.rank := by
  have e := Law.ext_w he
  rw [S.rank_eq, S'.rank_eq, e]

theorem projected {g' : ℝ} {f' : ι → ℕ → ℝ} (S' : System D g' f')
    (result : ℝ) (h : result = S'.rank - S.rank) :
    result = D.mean g' f' - D.mean g f := by
  rw [h, S.rank_eq, S'.rank_eq]

end System
end Law
end Graviterra.Primary

#print axioms Graviterra.Primary.Compression.exact
#print axioms Graviterra.Primary.Law.System.rank_eq
#print axioms Graviterra.Primary.Law.System.same
#print axioms Graviterra.Primary.Law.System.projected
