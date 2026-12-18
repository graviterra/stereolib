import TetraStereo.Combinatorics.UniversalSpinQuotient

/-!
# Recovering the full ground representation from actual lattice orders

Input on the scalar side: labelled weighted lists of permutations for a
spin observable and three Hamiltonians, the action of the symmetry group
on the sites, and quotient orders from the block construction. No
energies, spin assignments, characters or spectral projectors are inputs.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice
open Equiv Module LinearMap

/-- A weighted list of site permutations, with repetitions allowed. -/
structure Expansion (I L : Type) where
  w : L → ℂ
  p : L → Perm I

variable {I P X Y L K G : Type} [Fintype I] [Fintype P] [Fintype X] [Fintype Y]
  [Fintype L] [Fintype K] (B : Blocks I P X Y)

namespace Expansion
variable (a : Expansion I L)

/-- Untwisted scalar sequence from the quotient orders. -/
def m (n : ℕ) := oracleMoment B.count a.w a.p n 1
def tw (g : Perm I) (n : ℕ) := oracleMoment B.count a.w a.p n g
def both (c : Expansion I K) := oracleMixed B.count c.w c.p a.w a.p
def ground (E : ℂ) := Lowest (2 ^ Fintype.card I) (a.m B) E
def admits (E : ℂ) (q : Polynomial ℂ) :=
  Admits (2 ^ Fintype.card I) (a.m B) E q

/-- A graph of scalar results. Each accepted filter at the least
accepted energy returns the same value. -/
def characterAt (g : Perm I) (E value : ℂ) :=
  a.ground B E ∧ ∃ q, a.admits B E q ∧ filtered (a.tw B g) E q = value

end Expansion

/-- Scalar test. The filters and all three energies are quantified here.
The dimension used by the spectral test comes just from the site set. -/
def detected (c : Expansion I K) (a b d : Expansion I L)
    (site : G → Perm I) (s : ℂ) : Prop :=
  ∃ ea, a.ground B ea ∧ ∃ eb, b.ground B eb ∧ ∃ ed, d.ground B ed ∧
  ∃ q p t u,
    c.admits B s q ∧ a.admits B ea p ∧ b.admits B eb t ∧ d.admits B ed u ∧
    jointFiltered (a.both B c) s ea q p = filtered (a.m B) ea p ∧
    jointFiltered (b.both B c) s eb q t = 0 ∧
    jointFiltered (d.both B c) s ed q u = filtered (d.m B) ed u ∧
    ∃ g, filtered (a.tw B (site g)) ea p ≠ filtered (d.tw B (site g)) ed u

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (basis : Basis (I → Bool) ℂ V) (ρ : Perm I →* Module.End ℂ V)
  (act : ∀ g x, ρ g (basis x) = basis (x ∘ (g⁻¹ : Perm I)))

omit [FiniteDimensional ℂ V] in
include basis in
theorem size_eq : finrank ℂ V = 2 ^ Fintype.card I := by
  classical
  rw [finrank_eq_card_basis basis,Fintype.card_fun,Fintype.card_bool]

omit [FiniteDimensional ℂ V] in
theorem bottom_unique {H : Module.End ℂ V} {e f : ℂ}
    (he : Bottom H e) (hf : Bottom H f) : e = f :=
  Complex.ext (le_antisymm (he.2.2 _ hf.2.1) (hf.2.2 _ he.2.1)) (he.1.trans hf.1.symm)

namespace Expansion
variable (a : Expansion I L) (H : Module.End ℂ V)
  (ha : H = ∑ j, a.w j • ρ (a.p j))

include basis act ha in
theorem moments_eq : a.m B = moments H :=
  oracle_moments ρ B.count (fun g => B.trace g basis ρ act) a.w a.p H ha

omit [FiniteDimensional ℂ V] in
include basis act ha in
theorem twisted_eq (g : Perm I) :
    a.tw B g = fun n => trace ℂ V (ρ g * H ^ n) :=
  funext fun n => oracle_trace ρ B.count (fun k => B.trace k basis ρ act) a.w a.p H ha n g

omit [FiniteDimensional ℂ V] in
include basis act ha in
theorem common_eq (c : Expansion I K) (C : Module.End ℂ V)
    (hc : C = ∑ j, c.w j • ρ (c.p j)) :
    a.both B c = mixed C H :=
  oracle_mixed ρ B.count (fun g => B.trace g basis ρ act) c.w c.p a.w a.p C H hc ha

include basis act ha in
theorem ground_iff (hs : H.IsSymmetric) (E : ℂ) :
    a.ground B E ↔ Bottom H E := by
  rw [ground,← size_eq basis,a.moments_eq B basis ρ act H ha,lowest_iff H hs]

include basis act ha in
theorem character_iff (hs : H.IsSymmetric) (g : Perm I) (hg : Commute H (ρ g))
    (E value : ℂ) :
    a.characterAt B g E value ↔
    Bottom H E ∧ trace ℂ (Module.End.eigenspace H E)
      ((ρ g).restrict (preserves H E _ hg)) = value := by
  rw [characterAt, a.ground_iff B basis ρ act H ha hs, ← reading_restrict H E hs _ hg]
  simp only [admits, ← size_eq basis, a.moments_eq B basis ρ act H ha,
    a.twisted_eq B basis ρ act H ha]
  constructor
  · rintro ⟨bot,q,hq,eq⟩
    exact ⟨bot,(filtered_eq H hs hq (ρ g)).symm.trans eq⟩
  · rintro ⟨bot,eq⟩
    obtain ⟨q,hq⟩ := (admits_iff H hs E).mpr bot.2.1
    exact ⟨bot,q,hq,(filtered_eq H hs hq (ρ g)).trans eq⟩

end Expansion

variable [Group G] [Fintype G] {C : Module.End ℂ V} {R : G →* Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem bottom_eq {H : Module.End ℂ V} {f : ℂ} (hf : Bottom H f) (e : ℂ) :
    Bottom H e ↔ e = f :=
  ⟨fun he => bottom_unique he hf, fun eq => eq.symm ▸ hf⟩

include basis act in
/-- Compare the scalar test with the actual ground subspaces. The
physical hypotheses on the right are the stated model, without a
postulate about either the presence or the absence of the chosen spin. -/
theorem reconstruction
    (a b d : Snapshot C R) (hc : C.IsSymmetric)
    (c : Expansion I K) (u v w : Expansion I L)
    (site : G → Perm I) (symm : ∀ g, R g = ρ (site g))
    (sumC : C = ∑ j, c.w j • ρ (c.p j))
    (sumA : a.op = ∑ j, u.w j • ρ (u.p j))
    (sumB : b.op = ∑ j, v.w j • ρ (v.p j))
    (sumD : d.op = ∑ j, w.w j • ρ (w.p j)) (s : ℂ) :
    detected B c u v w site s ↔ Concealed a b d s := by
  unfold detected
  simp only [u.ground_iff B basis ρ act _ sumA a.hermitian,
    v.ground_iff B basis ρ act _ sumB b.hermitian,
    w.ground_iff B basis ρ act _ sumD d.hermitian,
    bottom_eq a.lowest, bottom_eq b.lowest, bottom_eq d.lowest, exists_eq_left]
  simp only [Expansion.admits, ← size_eq basis, c.moments_eq B basis ρ act _ sumC,
    u.moments_eq B basis ρ act _ sumA, v.moments_eq B basis ρ act _ sumB,
    w.moments_eq B basis ρ act _ sumD, u.common_eq B basis ρ act _ sumA c _ sumC,
    v.common_eq B basis ρ act _ sumB c _ sumC, w.common_eq B basis ρ act _ sumD c _ sumC,
    u.twisted_eq B basis ρ act _ sumA, w.twisted_eq B basis ρ act _ sumD, ← symm]
  exact (joint_concealed_iff_exists a b d hc).symm

assert_kernel_only Expansion.ground_iff
assert_kernel_only Expansion.character_iff
assert_kernel_only reconstruction

end TetraStereo.Combinatorics.SpinReturn.Lattice
