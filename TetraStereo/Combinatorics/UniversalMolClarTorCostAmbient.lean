import TetraStereo.Combinatorics.UniversalMolClarTorCostFour

/-! # Sharp simultaneous cutoffs against arbitrary physical rivals

All target restrictions are written as predicates on the
physical density matrix. Positivity and trace one are the
only assumptions on the competitor.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (density reMatrix IsReal)
open scoped ComplexOrder
variable {h r s m f : ℕ}

theorem min_order (h r s : ℕ) : 4 ≤ order h r s ∨ h = 0 := by
  have p := aligned_parity h s
  rw [Nat.even_iff] at p
  unfold order depth Ranks.ordinary
  omega

theorem recovered {r : Bool} {i n : ℕ} {A : Ens (Label h) i} {B : Ens (Torus.State h) n}
    (d : Observes r m f (Torus.prepare A) B) (a : 4 ≤ m ∨ h = 0) (b : 2*h ≤ f) :
    Torus.prepare (Torus.recover B) = B := by
  by_cases p : h = 0
  · subst h
    exact Locality.confinement_empty
  exact Locality.confinement (a.resolve_right p) (by omega) d

theorem prepared_rival {M N : Op h} (a : Prepared M) (b : N.PosSemidef)
    (e : joint h m f M N) (hm : 4 ≤ m ∨ h = 0) (hf : 2*h ≤ f) : Prepared N := by
  obtain ⟨i,A,rfl⟩ := a.factor
  obtain ⟨B,v⟩ := Spectral.positive_factor b
  rw [v] at e ⊢
  have k := recovered (joint_iff.mp e) hm hf
  exact k ▸ prepared (Torus.recover B)

theorem ambient_of_code {t : ℕ} {P : Op h → Prop} (l : 4 ≤ t ∨ h = 0)
    (c : CodeStrict (joint h m f) P ↔ t ≤ m ∧ 2*h ≤ f) :
    AmbientStrict (joint h m f) P ↔ t ≤ m ∧ 2*h ≤ f := by
  constructor
  · exact fun q => c.mp fun M N a b p _ => q M N a b p
  intro r M N a b p u e
  have z := prepared_rival p b.1 e (l.imp_left (·.trans r.1)) r.2
  exact c.mpr r M N a b p z u e

theorem ambient_joint_ranks (hr : 1 ≤ r) (hs : 1 ≤ s) :
    AmbientStrict (joint h m f) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      order h r s ≤ m ∧ 2*h ≤ f :=
  ambient_of_code (min_order _ _ _) (joint_ranks hr hs)

theorem ambient_joint_real (hr : 1 ≤ r) :
    AmbientStrict (joint h m f) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      3*h + min h (aligned h r) ≤ m ∧ 2*h ≤ f :=
  ambient_of_code (by rw [← order_real];exact min_order _ _ _) (joint_real hr)

theorem ambient_joint_complex (hr : 1 ≤ r) :
    AmbientStrict (joint h m f) (fun M => M.rank ≤ r) ↔
      3*h + min h (1+Nat.log 2 r) ≤ m ∧ 2*h ≤ f :=
  ambient_of_code (by omega) (joint_complex hr)

theorem ambient_joint_mixed :
    AmbientStrict (joint h m f) (fun _ => True) ↔ 4*h ≤ m ∧ 2*h ≤ f :=
  ambient_of_code (by omega) joint_mixed

theorem ambient_real_products :
    (∀ (i n) (A : Ens (Label h) i) (B : Ens (Torus.State h) n),
      read (Torus.prepare A) eye = 1 → read B eye = 1 →
      Observes true m f (Torus.prepare A) B → RealProducts (Torus.prepare A) B) ↔
    4*h ≤ m ∧ 2*h ≤ f := by
  constructor
  · intro u
    apply joint_real_iff.mp
    intro i n A B a b
    exact u i n A _ ((Spectral.state_iff _).mp ((state_prepared A).mpr a))
      ((Spectral.state_iff _).mp ((state_prepared B).mpr b))
  intro p i n A B a b e
  have k := recovered e (by omega) p.2
  have u : Observes true m f (Torus.prepare A) (Torus.prepare (Torus.recover B)) := k.symm ▸ e
  have v : read (Torus.prepare (Torus.recover B)) eye = 1 := by rwa [k]
  exact k ▸ joint_real_iff.mpr p i n _ _ ((state_prepared A).mp ((Spectral.state_iff _).mpr a))
    ((state_prepared _).mp ((Spectral.state_iff _).mpr v)) u

assert_kernel_only prepared_rival
assert_kernel_only ambient_joint_ranks
assert_kernel_only ambient_joint_real
assert_kernel_only ambient_joint_complex
assert_kernel_only ambient_joint_mixed
assert_kernel_only ambient_real_products
end
end TetraStereo.Clar.TorCost
