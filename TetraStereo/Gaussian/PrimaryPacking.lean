import TetraStereo.Gaussian.PrimaryKernels
import TetraStereo.Gaussian.PrimarySpecialize
import TetraStereo.Gaussian.PrimaryAllocation

/-!
# Graviterra — finite schedules realized by companion equations

Here V is the whole output of arity a, with its rank normalized to one.
For each polynomial use two old complementary subspaces and consecutive
lengths. On each subspace the test repeats that subspace as its input,
compares the named operator with the transposed companion, and reads
the first coordinate. The total rank of the inputs in units of one
wire equals the chosen integer schedule. All outputs add directly.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open Polynomial LinearMap Finset Chain Companion
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {T U : Module.End K V}

def gate (T : Module.End K V) (E : Submodule K V) (p : Sample K) : ℕ → Submodule K V
  | 0 => ⊥
  | k+1 =>
    let b := powSample p k
    (box E b.n ⊓ ker (diagonal T b.n - shift b.p b.n)).map (LinearMap.proj 0)

theorem gate_eq {E : Submodule K V} (stable : ∀ x ∈ E, T x ∈ E) (p : Sample K) (k : ℕ) :
    gate T E p k = E ⊓ level (aeval T p.p) k := by
  cases k with
  | zero =>
    rw [gate,level,pow_zero]
    change ⊥ = E ⊓ ker (LinearMap.id : V →ₗ[K] V)
    simp
  | succ k =>
    let b := powSample p k
    have e : level (aeval T p.p) (k+1) = ker (aeval T b.p) := by
      rw [level,← map_pow]
      rfl
    rw [e]
    change (box E b.n ⊓ ker (diagonal T b.n - shift b.p b.n)).map (LinearMap.proj 0) = _
    apply le_antisymm
    · apply le_inf
      · rintro _ ⟨x,hx,rfl⟩
        exact mem_box.mp hx.1 0
      rw [← readout T b.monic b.degree]
      exact Submodule.map_mono inf_le_right
    intro x hx
    have mem (i : ℕ) : (T^i) x ∈ E := by
      induction i with
      | zero => simpa using hx.1
      | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact stable _ ih
    exact ⟨orbit T b.n x,⟨mem_box.mpr (fun i => mem i.val),
      (agreement_orbit T b.monic b.degree x).mpr hx.2⟩,orbit_zero (n := b.n) T x⟩

theorem direct (R : Ranked T) (f : ι → K[X])
    (pair : Pairwise fun i j => IsCoprime (f i) (f j))
    (Y : ι → Submodule K V) (ok : ∀ i, R.ok (Y i))
    (inside : ∀ i, Y i ≤ ker (aeval T (f i))) (s : Finset ι) :
    R.ok (s.sup Y) ∧ s.sup Y ≤ ker (aeval T (∏ i ∈ s, f i)) ∧
      R.r (s.sup Y) = ∑ i ∈ s, R.r (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using R.kernel 1,by simp,by simpa using R.bot⟩
  | @insert a s ha ih =>
    have h : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right (fun i hi => pair (by rintro rfl; exact ha hi))
    have dis := (disjoint_ker_aeval_of_isCoprime T h).mono (inside a) ih.2.1
    have e := R.modular (ok a) ih.1
    rw [dis.eq_bot,R.bot,add_zero,ih.2.2] at e
    rw [Finset.sup_insert,prod_insert ha,sum_insert ha,
      ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T h]
    exact ⟨R.sup (ok a) ih.1,sup_le_sup (inside a) ih.2.1,e⟩

structure Split (R : Ranked T) (p : Sample K) (a n : ℕ) where
  left : Submodule K V
  right : Submodule K V
  separate : IsCompl left right
  stableL : ∀ x ∈ left, T x ∈ left
  stableR : ∀ x ∈ right, T x ∈ right
  massL : R.r left = 1 - fraction a (p.n+1) n
  massR : R.r right = fraction a (p.n+1) n
  oldL : ∀ j, R.ok (left ⊓ level (aeval T p.p) j)
  oldR : ∀ j, R.ok (right ⊓ level (aeval T p.p) j)
  profileL : ∀ j, R.r (left ⊓ level (aeval T p.p) j) = R.r left * (R.profile p.p).w j
  profileR : ∀ j, R.r (right ⊓ level (aeval T p.p) j) = R.r right * (R.profile p.p).w j

namespace Split
variable {R : Ranked T} {p : Sample K} {a n : ℕ} (L : Split R p a n)

def output (U : Module.End K V) :=
  let k := n / (a*(p.n+1))
  gate U L.left p k ⊔ gate U L.right p (k+1)

def cost :=
  let k := n / (a*(p.n+1))
  (a:ℝ) * ((p.n:ℝ)+1) * (R.r L.left * k + R.r L.right * ((k:ℝ)+1))

theorem cost_eq (ha : 0 < a) : L.cost = n := by
  have e := (fraction_data ha (Nat.succ_pos p.n) n).2.2
  rw [Nat.cast_succ] at e
  rw [cost,L.massL,L.massR]
  linarith

theorem out_ok : R.ok (L.output T) := by
  simp only [output,gate_eq L.stableL,gate_eq L.stableR]
  exact R.sup (L.oldL _) (L.oldR _)

theorem inside : L.output T ≤ ker (aeval T (p.p ^ (n / (a*(p.n+1)) + 1))) := by
  simp only [output,gate_eq L.stableL,gate_eq L.stableR,map_pow]
  exact sup_le (inf_le_right.trans (level_mono _ (Nat.le_succ _))) inf_le_right

theorem rank_eq (ha : 0 < a) :
    (a:ℝ) * R.r (L.output T) = (R.profile p.p).response a (p.n+1) n := by
  let k := n / (a*(p.n+1))
  let X := level (aeval T p.p) k
  let Y := level (aeval T p.p) (k+1)
  have dis : Disjoint (L.left ⊓ X) (L.right ⊓ Y) :=
    L.separate.disjoint.mono inf_le_left inf_le_left
  have h := R.modular (L.oldL k) (L.oldR (k+1))
  rw [dis.eq_bot,R.bot,add_zero,L.profileL,L.profileR,L.massL,L.massR] at h
  obtain ⟨hn,hl,e⟩ := fraction_data ha (Nat.succ_pos p.n) n
  have b := (R.profile p.p).blend_eq a (Nat.succ_pos p.n) k hn hl.le
  unfold k at b
  rw [e] at b
  simp only [output,gate_eq L.stableL,gate_eq L.stableR]
  rw [h,b]
  ring

theorem empty (sl : ∀ x ∈ L.left, U x ∈ L.left) (sr : ∀ x ∈ L.right, U x ∈ L.right)
    (free : ∀ k, level (aeval U p.p) k = ⊥) : L.output U = ⊥ := by
  simp [output,gate_eq sl,gate_eq sr,free]

end Split

variable {R : Ranked T} (f : ι → Sample K) (pair : Pairwise fun i j =>
  IsCoprime (f i).p (f j).p) {a : ℕ} [DecidableEq ι] (m : Multiset ι)
  (L : ∀ i, Split R (f i) a (m.count i))

def combined (U : Module.End K V) := m.toFinset.sup (fun i => (L i).output U)

theorem total_cost (ha : 0 < a) :
    (∑ i ∈ m.toFinset, (L i).cost) = (m.card:ℝ) := by
  simp_rw [Split.cost_eq _ ha]
  rw [← Nat.cast_sum,Multiset.toFinset_sum_count_eq]

theorem combined_rank (ha : 0 < a) :
    (a:ℝ) * R.r (combined f m L T) =
      Prices.payoff ((R.law (fun i => (f i).p) pair).gain (fun i => (f i).n+1) a) m := by
  let g := fun i => (f i).p ^ (m.count i / (a*((f i).n+1))+1)
  have e := (direct R g (fun _ _ h => (pair h).pow)
    (fun i => (L i).output T) (fun i => (L i).out_ok) (fun i => (L i).inside) m.toFinset).2.2
  rw [combined,e,mul_sum]
  exact sum_congr rfl (fun i _ => (L i).rank_eq ha)

theorem combined_empty (sl : ∀ i, ∀ x ∈ (L i).left, U x ∈ (L i).left)
    (sr : ∀ i, ∀ x ∈ (L i).right, U x ∈ (L i).right)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥) :
    combined f m L U = ⊥ :=
  bot_unique (Finset.sup_le (fun i _ => ((L i).empty (sl i) (sr i) (free i)).le))

end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.gate_eq
#print axioms Graviterra.Primary.Packing.direct
#print axioms Graviterra.Primary.Packing.total_cost
#print axioms Graviterra.Primary.Packing.combined_rank
#print axioms Graviterra.Primary.Packing.combined_empty
