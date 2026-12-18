import TetraStereo.Combinatorics.UniversalMolClarTorCostConjugates

/-! # Sharp physical resource laws on the connected fifty-spin patch family

For h patches each logical letter I,Z,Y,X has respective physical
spin weights 0,2,3,4 and off-axis charges 0,0,2,2. These two
filtrations are exact simultaneously. Four-spin diagonal laws
together with X pairs force arbitrary rivals into the code.

The target may have any admissible bounds on its complex rank and
on the rank of its real part, both in the physical computational
basis. The marginal conclusions compare ordinary partial traces
against arbitrary physical density operators.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (reMatrix IsReal)
variable {h r s m : ℕ}

theorem ambient_marginals (P : Op h → Prop) :
    AmbientStrict (marginals h m) P ↔ AmbientStrict (joint h m (50*h)) P := by
  constructor
  · exact fun q M N a b u v e => q M N a b u v ((marginals_joint a.1 b.1).mpr e)
  · exact fun q M N a b u v e => q M N a b u v ((marginals_joint a.1 b.1).mp e)

theorem ambient_ranks (hr : 1 ≤ r) (hs : 1 ≤ s) :
    AmbientStrict (marginals h m) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      3*h + min h (min (1 + Nat.log 2 r) (aligned h s)) ≤ m := by
  rw [ambient_marginals,ambient_joint_ranks hr hs,and_iff_left (by omega)]
  rfl

theorem ambient_real (hr : 1 ≤ r) :
    AmbientStrict (marginals h m) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      3*h + min h (aligned h r) ≤ m := by
  rw [ambient_marginals,ambient_joint_real hr,and_iff_left (by omega)]

theorem ambient_real_pure :
    AmbientStrict (marginals h m) (fun M => M.rank ≤ 1 ∧ IsReal M) ↔ 3*h + h%2 ≤ m := by
  rw [ambient_real le_rfl,← order_real,order_one]

theorem ambient_complex (hr : 1 ≤ r) :
    AmbientStrict (marginals h m) (fun M => M.rank ≤ r) ↔
      3*h + min h (1+Nat.log 2 r) ≤ m := by
  rw [ambient_marginals,ambient_joint_complex hr,and_iff_left (by omega)]

theorem ambient_pure (p : 1 ≤ h) :
    AmbientStrict (marginals h m) (fun M => M.rank ≤ 1) ↔ 3*h+1 ≤ m := by
  rw [ambient_complex le_rfl,show 1+Nat.log 2 1 = 1 by decide,min_eq_right p]

theorem ambient_mixed : AmbientStrict (marginals h m) (fun _ => True) ↔ 4*h ≤ m := by
  rw [ambient_marginals,ambient_joint_mixed,and_iff_left (by omega)]

theorem single_patch : AmbientStrict (marginals 1 m) (fun _ => True) ↔ 4 ≤ m :=
  ambient_mixed

/-- With only X and Z, real pure states can require the entire
real experiment even when full Pauli data need fewer sites. -/
theorem ambient_real_target {f : ℕ} :
    (∀ (v : Label h → ℂ) (n) (B : Ens (Torus.State h) n), RealVec v →
      read (vector v) eye = 1 → read B eye = 1 →
      Observes true m f (Torus.prepare (vector v)) B → gram (Torus.prepare (vector v)) = gram B)
    ↔ 4*h ≤ m ∧ 2*h ≤ f := by
  constructor
  · intro u
    by_contra! l
    obtain ⟨v,w,p,_,a,b,n,d⟩ := axis_lower (h := h) (t := 2*h-1) (by omega)
    apply n
    apply u _ _ _ p a
    · rwa [read_energy,prepare_energy,← read_energy]
    apply simulate
    intro z g i k
    have bad : m < 4*h ∨ f < 2*h := by omega
    have q : totalFlips z < 2*h :=
      bad.elim (fun e => real_cost (yes.mp g) (i.trans_lt e)) (k.trans_lt ·)
    exact read_eq.mpr (axis_iff.mp d z (any z) (by omega))
  · intro b v n B p a c d
    have j : read (Torus.prepare (vector v)) eye = 1 := by
      rwa [read_energy,prepare_energy,← read_energy]
    have e := ambient_real_products.mpr b _ _ _ _ j c d
    exact strict_real_target (by omega) p (x_iff.mpr (products_iff.mp e))

assert_kernel_only bivariate
assert_kernel_only settings_iff
assert_kernel_only pauli_iff
assert_kernel_only real_products_iff
assert_kernel_only target_iff
assert_kernel_only marked_lower
assert_kernel_only real_ambiguity
assert_kernel_only Locality.confinement
assert_kernel_only ambient_real_products
assert_kernel_only ambient_real_target
assert_kernel_only ambient_joint_ranks
assert_kernel_only ambient_joint_real
assert_kernel_only ambient_joint_complex
assert_kernel_only ambient_joint_mixed
assert_kernel_only ambient_ranks
assert_kernel_only ambient_real
assert_kernel_only ambient_real_pure
assert_kernel_only ambient_complex
assert_kernel_only ambient_pure
assert_kernel_only ambient_mixed
assert_kernel_only single_patch
end
end TetraStereo.Clar.TorCost
