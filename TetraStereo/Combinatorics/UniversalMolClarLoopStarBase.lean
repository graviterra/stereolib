import TetraStereo.Combinatorics.UniversalMolClarLoopProfile

/-! # Equal overlap supports for three arbitrary bipartite matchings

On the support of P, the Q and R singlets have identical amplitudes
exactly when their compatibility columns with P coincide. The family
P + u(Q−R) then has a common normalizer for all unit phases. The
normalization and equalities below are in the physical spin basis.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {P Q R : Perm I} {i : I}

def Coincident (P Q R : Perm I) := ∀ z, fits P z → (fits Q z ↔ fits R z)

structure Fork (P Q R : Perm I) (i : I) : Prop where
  collide : Coincident P Q R
  distinct : Q i ≠ R i

theorem Fork.swap (f : Fork P Q R i) : Fork P R Q i :=
  ⟨fun z h => (f.collide z h).symm,f.distinct.symm⟩

theorem Fork.left (f : Fork P Q R i) : P i ≠ Q i := by
  intro e
  let z (j : I) := decide (j = P i)
  have h : fits Q (make P z) := by
    intro j
    change z (Q j) = z (P j)
    unfold z
    simp [show Q j = P i ↔ j = i by rw [e,Q.injective.eq_iff]]
  have r := (f.collide _ (fun _ => rfl)).mp h i
  change z (R i) = z (P i) at r
  simp [z] at r
  exact f.distinct (e.symm.trans r.symm)

theorem Fork.right (f : Fork P Q R i) : P i ≠ R i := f.swap.left

theorem fork_exists (h : Coincident P Q R) (ne : Q ≠ R) : ∃ i, Fork P Q R i := by
  by_contra! bad
  exact ne (Equiv.ext fun i => by_contra fun n => bad i ⟨h,n⟩)

def accepts (P : Perm I) (x : Bits I) := fits P (flipped x)
def anchor (I : Type*) : Bits I := Sum.elim (fun _ => false) (fun _ => true)

theorem anchor_fits (P : Perm I) : accepts P (anchor I) := fun _ => rfl
theorem accepts.at_site {x : Bits I} (h : accepts P x) (i) :
    x (.inl (P i)) = !(x (.inr i)) := h i

variable [Fintype I]

def residual (Q R : Perm I) (x : Bits I) := Bonds.bond Q x - Bonds.bond R x
def raw (P Q R : Perm I) (u : ℂ) (x : Bits I) := Bonds.bond P x + u * residual Q R x
def d (I : Type*) [Fintype I] := Dimer.d ^ Fintype.card I

theorem bond_real (P : Perm I) (x : Bits I) : conj (Bonds.bond P x) = Bonds.bond P x := by
  simp only [encoded,map_mul,map_pow,Dimer.d_real,sign_real]
  split <;> simp

theorem bond_of {x : Bits I} (h : accepts P x) : Bonds.bond P x = d I * signed x := by
  unfold accepts at h
  rw [encoded,if_pos h,mul_one]
  rfl

theorem bond_off {x : Bits I} (h : ¬accepts P x) : Bonds.bond P x = 0 := by
  unfold accepts at h
  rw [encoded,if_neg h,mul_zero]

theorem bond_ne {x : Bits I} (h : accepts P x) : Bonds.bond P x ≠ 0 := by
  rw [bond_of h]
  exact mul_ne_zero (pow_ne_zero _ Dimer.d_ne)
    (mt Complex.normSq_eq_zero.mpr (by rw [sign_sq];norm_num))

theorem Coincident.eq (h : Coincident P Q R) {x : Bits I} (p : accepts P x) :
    Bonds.bond Q x = Bonds.bond R x := by
  simp only [encoded,h _ p]

theorem raw_anchor (P Q R : Perm I) (u : ℂ) :
    raw P Q R u (anchor I) = Bonds.bond P (anchor I) := by
  simp only [raw,residual,bond_of (anchor_fits _),sub_self,mul_zero,add_zero]

variable {u v : ℂ}

theorem Coincident.raw_z (h : Coincident P Q R) (hu : u * conj u = 1) :
    SameZ (vector (raw P Q R u)) (vector (raw P Q R 1)) := by
  intro x
  simp only [gram,vector,Fintype.sum_unique,raw,residual]
  by_cases p : accepts P x
  · simp [h.eq p]
  simp only [bond_off p,zero_add,one_mul,map_mul]
  rw [mul_mul_mul_comm,mul_comm (conj u) u,hu,one_mul]

variable [DecidableEq I]

def mass (P Q R : Perm I) := energy (vector (raw P Q R 1))
def normal (P Q R : Perm I) : ℂ := (Real.sqrt (mass P Q R) : ℂ)⁻¹
def prep (P Q R : Perm I) (u : ℂ) := scale (normal P Q R) (vector (raw P Q R u))

theorem mass_pos (P Q R : Perm I) : 0 < mass P Q R := by
  simp only [mass,energy,Fintype.sum_unique,vector]
  refine sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨anchor I,mem_univ _,?_⟩
  rw [raw_anchor]
  exact Complex.normSq_pos.mpr (bond_ne (anchor_fits _))

theorem normal_sq (P Q R : Perm I) : Complex.normSq (normal P Q R) = (mass P Q R)⁻¹ := by
  rw [normal,map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (mass_pos P Q R).le]

theorem Coincident.normalized (h : Coincident P Q R) (hu : u * conj u = 1) :
    energy (prep P Q R u) = 1 := by
  apply Complex.ofReal_injective
  rw [← read_energy,prep,read_scale,(h.raw_z hu).agree diagonal_eye,read_energy,normal_sq,
    ← Complex.ofReal_mul]
  exact congrArg _ (inv_mul_cancel₀ (mass_pos P Q R).ne')

theorem Coincident.same_z (h : Coincident P Q R) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    SameZ (prep P Q R u) (prep P Q R v) := by
  intro x
  rw [prep,prep,state_scale,state_scale,scaled,scaled,h.raw_z hu,h.raw_z hv]

assert_kernel_only fork_exists
assert_kernel_only mass_pos
assert_kernel_only Coincident.normalized
assert_kernel_only Coincident.same_z
end
end TetraStereo.Clar.Star
