import TetraStereo.Combinatorics.UniversalMolClarPhysicalReduction

/-! # The exact supplemental marginal order in every single-loss case

After the full computational distribution is known, a single
four-site X/X/Z/Z expectation is enough. Three-spin reductions
do not suffice, even for two real columns per mixture.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j : Sites I}

def After (E : I → I → Prop) (t : ℕ) :=
  ∀ (r s) (A : Ens (Bits I) r) (B : Ens (Bits I) s),
    Support.Drawn E A → read A eye = 1 → Support.Drawn E B → read B eye = 1 →
    SameZ A B → UpTo t A B → Tables A B

theorem collision.insufficient (f : collision P Q R S) (n : duo P Q ≠ duo R S) {t : ℕ}
    (m : After E t) : 4 ≤ t := by
  obtain ⟨A,B,_,_,ha,ma,hb,mb,z,u,k⟩ := f.obstruction n
  by_contra! l
  exact k (m _ _ A B ha ma hb mb z (fun T r => u T (by omega)))

theorem repair_iff (loss : SingleLoss (duo P Q) (duo R S))
    {T : Type*} {L : T → Obs (Bits I)} (p : ∀ i, Refines (L i)) :
    Supplement E L ↔ ∃ i, contrast (ray P Q R S) (ray R S P Q) (L i) ≠ 0 := by
  rw [standard loss p]
  simp only [contrast,ne_eq,sub_eq_zero,ray]

theorem pulse_repair (loss : SingleLoss (duo P Q) (duo R S)) (h : i ≠ j)
    (k : variation (ray P Q R S) (ray R S P Q) (xmask i j) ≠ 0) :
    ∃ a b, outside i j a ∧ outside i j b ∧ a ≠ b ∧ Quantum.weight (pulse i j a b) = 4 ∧
      Supplement E (fun _ : Unit => matrix (pulse i j a b)) := by
  have f : collision P Q R S := loss.same
  obtain ⟨a,b,p,q,n,t,g⟩ := f.saturates h k
  refine ⟨a,b,p,q,n,t,(repair_iff loss (fun _ => refines_pauli (pulse_real _ _ _ _))).mpr ?_⟩
  refine ⟨(),fun e => ?_⟩
  rw [e,norm_zero] at g
  exact (mul_pos (by norm_num : (0:ℝ) < 2) (Star.overlap_pos _ _)).ne g

theorem pulse_exists (loss : SingleLoss (duo P Q) (duo R S)) :
    ∃ i j a b : Sites I, i ≠ j ∧ outside i j a ∧ outside i j b ∧ a ≠ b ∧
      Quantum.weight (pulse i j a b) = 4 ∧ Supplement E (fun _ : Unit => matrix (pulse i j a b)) := by
  have f : collision P Q R S := loss.same
  obtain ⟨a,m,e⟩ := (f.variation_max loss.ne).1
  obtain ⟨i,j,h,rfl⟩ := masks m
  obtain ⟨u,v,p⟩ := pulse_repair loss h (e.trans_ne (Star.overlap_pos _ _).ne')
  exact ⟨i,j,u,v,h,p⟩

theorem after_iff (loss : SingleLoss (duo P Q) (duo R S)) (t : ℕ) :
    After E t ↔ 4 ≤ t := by
  have f : collision P Q R S := loss.same
  refine ⟨f.insufficient loss.ne,?_⟩
  obtain ⟨i,j,a,b,_,_,_,_,w,u⟩ := pulse_exists loss
  intro k r s A B ha ma hb mb z m
  exact u _ _ _ _ ha ma hb mb z (fun _ => up_to_iff.mp m _ (w.trans_le k))

assert_kernel_only collision.insufficient
assert_kernel_only pulse_repair
assert_kernel_only pulse_exists
assert_kernel_only after_iff
end
end TetraStereo.Clar.Physical
