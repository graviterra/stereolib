import TetraStereo.Combinatorics.UniversalSpinSeam

/-!
# Recognizing an exclusive spin return from mixed scalar moments

Take the same spin observable at all three controls. A polynomial filter
in each variable recovers the dimension of the common eigenspace, even
at multiple roots of either characteristic polynomial. Purity requires
the whole energy space to survive. Absence requires zero survivors.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Module Module.End LinearMap

/-- Apply an energy filter to every row, then a spin filter to the column. -/
def jointFiltered (m : ℕ → ℕ → ℂ) (s E : ℂ) (q r : Polynomial ℂ) : ℂ :=
  filtered (fun i => filtered (m i) E r) s q

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (C H : Module.End ℂ V) {s E : ℂ} {q r : Polynomial ℂ}

def mixed (i j : ℕ) : ℂ := trace ℂ V (C ^ i * H ^ j)

/-- Scalar filtering computes a product trace without requiring commutation. -/
theorem joint_trace (hc : C.IsSymmetric) (hh : H.IsSymmetric)
    (hq : Admits (finrank ℂ V) (moments C) s q)
    (hr : Admits (finrank ℂ V) (moments H) E r) :
    jointFiltered (mixed C H) s E q r = trace ℂ V (projector C s * projector H E) := by
  have hrow : (fun i => filtered (mixed C H i) E r) =
      fun i => trace ℂ V (projector H E * C ^ i) := by
    funext i
    unfold mixed
    rw [filtered_eq H hh hr, reading_trace, trace_mul_comm]
  rw [jointFiltered, hrow, filtered_eq C hc hq, reading_trace, trace_mul_comm]

/-- For commuting operators the product retracts onto the actual intersection.
This distinction is essential for the dimension interpretation. -/
theorem joint_dimension (hc : C.IsSymmetric) (hh : H.IsSymmetric)
    (hcomm : Commute H C)
    (hq : Admits (finrank ℂ V) (moments C) s q)
    (hr : Admits (finrank ℂ V) (moments H) E r) :
    jointFiltered (mixed C H) s E q r =
      (finrank ℂ (eigenspace H E ⊓ eigenspace C s : Submodule ℂ V) : ℂ) := by
  let W := eigenspace H E ⊓ eigenspace C s
  let T := projector C s * projector H E
  have into (x : V) : T x ∈ W :=
    ⟨preserves H E _ (commutes C s H hcomm.symm).symm _ (projector_into H E hh x),
      projector_into C s hc _⟩
  let f := T.codRestrict W into
  have id : f.comp W.subtype = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change projector C s (projector H E x.val) = x.val
    rw [projector_on H E x.property.1, projector_on C s x.property.2]
  rw [joint_trace C H hc hh hq hr]
  change trace ℂ V (W.subtype.comp f) = (finrank ℂ W : ℂ)
  rw [trace_comp_comm' f W.subtype, id, trace_one]

theorem filtered_dimension (hh : H.IsSymmetric)
    (hr : Admits (finrank ℂ V) (moments H) E r) :
    filtered (moments H) E r = (finrank ℂ (eigenspace H E) : ℂ) := by
  have eq := (residual_eq H hh E r).mp hr.2.2.2
  rw [filtered, select_trace H hh eq, inv_mul_cancel_left₀ hr.2.1]

theorem joint_pure_iff (hc : C.IsSymmetric) (hh : H.IsSymmetric)
    (hcomm : Commute H C)
    (hq : Admits (finrank ℂ V) (moments C) s q)
    (hr : Admits (finrank ℂ V) (moments H) E r) :
    eigenspace H E ≤ eigenspace C s ↔
      jointFiltered (mixed C H) s E q r = filtered (moments H) E r := by
  rw [joint_dimension C H hc hh hcomm hq hr, filtered_dimension H hh hr,
    Nat.cast_inj (R := ℂ)]
  constructor
  · intro h
    rw [inf_eq_left.mpr h]
  · intro h
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left h)

theorem joint_absent_iff (hc : C.IsSymmetric) (hh : H.IsSymmetric)
    (hcomm : Commute H C)
    (hq : Admits (finrank ℂ V) (moments C) s q)
    (hr : Admits (finrank ℂ V) (moments H) E r) :
    Disjoint (eigenspace H E) (eigenspace C s) ↔
      jointFiltered (mixed C H) s E q r = 0 := by
  rw [joint_dimension C H hc hh hcomm hq hr, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero, disjoint_iff]

variable {G : Type} [Group G] {C : Module.End ℂ V} {R : G →* Module.End ℂ V}
  (a b d : Snapshot C R) {p t u : Polynomial ℂ}

/-- The return itself can be tested on scalar arrays, including
an intermediate ground level carrying more than one spin. -/
theorem joint_returns_iff (hc : C.IsSymmetric)
    (hq : Admits (finrank ℂ V) (moments C) s q)
    (ha : Admits (finrank ℂ V) (moments a.op) a.energy p)
    (hb : Admits (finrank ℂ V) (moments b.op) b.energy t)
    (hd : Admits (finrank ℂ V) (moments d.op) d.energy u) :
    Returns C a.op b.op d.op s a.energy b.energy d.energy ↔
      jointFiltered (mixed C a.op) s a.energy q p = filtered (moments a.op) a.energy p ∧
      jointFiltered (mixed C b.op) s b.energy q t = 0 ∧
      jointFiltered (mixed C d.op) s d.energy q u = filtered (moments d.op) d.energy u := by
  rw [Returns, joint_pure_iff C a.op hc a.hermitian a.spin hq ha,
    joint_absent_iff C b.op hc b.hermitian b.spin hq hb,
    joint_pure_iff C d.op hc d.hermitian d.spin hq hd]

omit [FiniteDimensional ℂ V] in
/-- A return itself forces the proposed spin eigenvalue to exist. -/
theorem returned_eigenvalue
    (ret : Returns C a.op b.op d.op s a.energy b.energy d.energy) :
    C.HasEigenvalue s := by
  exact ne_bot_of_le_ne_bot a.lowest.2.1 ret.1

/-- No spectral filter need be supplied. The spin and all energy
filters are quantified over the scalar moment tests. -/
theorem joint_returns_iff_exists (hc : C.IsSymmetric) :
    Returns C a.op b.op d.op s a.energy b.energy d.energy ↔
    ∃ q p t u,
      Admits (finrank ℂ V) (moments C) s q ∧
      Admits (finrank ℂ V) (moments a.op) a.energy p ∧
      Admits (finrank ℂ V) (moments b.op) b.energy t ∧
      Admits (finrank ℂ V) (moments d.op) d.energy u ∧
      jointFiltered (mixed C a.op) s a.energy q p = filtered (moments a.op) a.energy p ∧
      jointFiltered (mixed C b.op) s b.energy q t = 0 ∧
      jointFiltered (mixed C d.op) s d.energy q u = filtered (moments d.op) d.energy u := by
  constructor
  · intro ret
    obtain ⟨q,hq⟩ := (admits_iff C hc s).mpr (returned_eigenvalue a b d ret)
    obtain ⟨p,hp⟩ := (admits_iff a.op a.hermitian a.energy).mpr a.lowest.2.1
    obtain ⟨t,ht⟩ := (admits_iff b.op b.hermitian b.energy).mpr b.lowest.2.1
    obtain ⟨u,hu⟩ := (admits_iff d.op d.hermitian d.energy).mpr d.lowest.2.1
    exact ⟨q,p,t,u,hq,hp,ht,hu,(joint_returns_iff a b d hc hq hp ht hu).mp ret⟩
  · rintro ⟨q,p,t,u,hq,hp,ht,hu,test⟩
    exact (joint_returns_iff a b d hc hq hp ht hu).mpr test

/-- A single scalar certificate both tests spin return and separates
the endpoint group actions. For arbitrary proposals, a spin or energy
absent from the spectrum fails the corresponding admission test. -/
theorem joint_concealed_iff_exists [Fintype G] (hc : C.IsSymmetric) :
    Concealed a b d s ↔
    ∃ q p t u,
      Admits (finrank ℂ V) (moments C) s q ∧
      Admits (finrank ℂ V) (moments a.op) a.energy p ∧
      Admits (finrank ℂ V) (moments b.op) b.energy t ∧
      Admits (finrank ℂ V) (moments d.op) d.energy u ∧
      jointFiltered (mixed C a.op) s a.energy q p = filtered (moments a.op) a.energy p ∧
      jointFiltered (mixed C b.op) s b.energy q t = 0 ∧
      jointFiltered (mixed C d.op) s d.energy q u = filtered (moments d.op) d.energy u ∧
      ∃ g, filtered (fun n => trace ℂ V (R g * a.op ^ n)) a.energy p ≠
           filtered (fun n => trace ℂ V (R g * d.op ^ n)) d.energy u := by
  constructor
  · intro h
    obtain ⟨q,p,t,u,hq,hp,ht,hu,ha,hb,hd⟩ := (joint_returns_iff_exists a b d hc).mp h.1
    exact ⟨q,p,t,u,hq,hp,ht,hu,ha,hb,hd,(concealed_moments a b d s h.1 hp hu).mp h⟩
  · rintro ⟨q,p,t,u,hq,hp,ht,hu,ha,hb,hd,test⟩
    have ret := (joint_returns_iff a b d hc hq hp ht hu).mpr ⟨ha,hb,hd⟩
    exact (concealed_moments a b d s ret hp hu).mpr test

assert_kernel_only returned_eigenvalue
assert_kernel_only joint_returns_iff_exists
assert_kernel_only joint_concealed_iff_exists

assert_kernel_only joint_trace
assert_kernel_only joint_dimension
assert_kernel_only filtered_dimension
assert_kernel_only joint_pure_iff
assert_kernel_only joint_absent_iff
assert_kernel_only joint_returns_iff

section Oracle
open Equiv
variable {I L K : Type} [Fintype L] [Fintype K]
  (ρ : Perm I →* Module.End ℂ V) (O : Perm I → ℂ)

/-- Weighted extension of any scalar function on permutations. -/
def oracleMoment (w : L → ℂ) (p : L → Perm I) : ℕ → Perm I → ℂ
  | 0, g => O g
  | n + 1, g => ∑ j, w j * oracleMoment w p n (g * p j)

omit [FiniteDimensional ℂ V] in
/-- The right factor stays in place throughout the recurrence. -/
theorem oracle_tail (T : Module.End ℂ V)
    (hO : ∀ g, O g = trace ℂ V (ρ g * T)) (w : L → ℂ) (p : L → Perm I)
    (A : Module.End ℂ V) (hsum : A = ∑ j, w j • ρ (p j)) (n : ℕ) (g : Perm I) :
    oracleMoment O w p n g = trace ℂ V (ρ g * A ^ n * T) := by
  induction n generalizing g with
  | zero => rw [oracleMoment, pow_zero, mul_one, hO]
  | succ n ih =>
    have e : ρ g * A = ∑ j, w j • ρ (g * p j) := by
      rw [hsum, Finset.mul_sum]
      simp only [map_mul, mul_smul_comm]
    rw [oracleMoment, pow_succ', ← mul_assoc (ρ g) A, e, Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, ih, smul_eq_mul]

omit [FiniteDimensional ℂ V] in
theorem oracle_trace (hO : ∀ g, O g = trace ℂ V (ρ g))
    (w : L → ℂ) (p : L → Perm I) (A : Module.End ℂ V)
    (hsum : A = ∑ j, w j • ρ (p j)) (n : ℕ) (g : Perm I) :
    oracleMoment O w p n g = trace ℂ V (ρ g * A ^ n) := by
  simpa only [mul_one] using
    oracle_tail ρ O 1 (by simpa only [mul_one] using hO) w p A hsum n g

theorem oracle_moments (hO : ∀ g, O g = trace ℂ V (ρ g))
    (w : L → ℂ) (p : L → Perm I) (A : Module.End ℂ V)
    (hsum : A = ∑ j, w j • ρ (p j)) :
    (fun n => oracleMoment O w p n 1) = moments A := by
  funext n
  rw [oracle_trace ρ O hO w p A hsum, map_one, one_mul]
  rfl

/-- At fixed energy order j, apply the spin recurrence to the entire
function of the initial permutation. The two alphabets can differ. -/
def oracleMixed (u : K → ℂ) (r : K → Perm I) (w : L → ℂ) (p : L → Perm I)
    (i j : ℕ) : ℂ :=
  oracleMoment (oracleMoment O w p j) u r i 1

omit [FiniteDimensional ℂ V] in
theorem oracle_mixed (hO : ∀ g, O g = trace ℂ V (ρ g))
    (u : K → ℂ) (r : K → Perm I) (w : L → ℂ) (p : L → Perm I)
    (A B : Module.End ℂ V)
    (ha : A = ∑ k, u k • ρ (r k)) (hb : B = ∑ l, w l • ρ (p l)) :
    oracleMixed O u r w p = mixed A B := by
  funext i j
  rw [oracleMixed, oracle_tail ρ _ (B ^ j) (oracle_trace ρ O hO w p B hb j) u r A ha,
    map_one, one_mul]
  rfl

assert_kernel_only oracle_tail
assert_kernel_only oracle_trace
assert_kernel_only oracle_moments
assert_kernel_only oracle_mixed

end Oracle

end TetraStereo.Combinatorics.SpinReturn
