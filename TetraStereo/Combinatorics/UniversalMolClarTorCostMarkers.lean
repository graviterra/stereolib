import TetraStereo.Combinatorics.UniversalMolClarTorCostGHZ
import TetraStereo.Combinatorics.UniversalMolClarRanksTables

/-! # A flat pure pair with an antipodal real contrast

Put a factor i at the all-zero word, and either i or -i at the
all-one word. All moduli stay flat. On the real alphabet, the
difference is exactly the GHZ contrast times the uniform mass.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h : ℕ}

def marker (b : Bool) (x : Label h) : ℂ :=
  if x = (fun _ => false) then Complex.I else
  if x = (fun _ => true) then (if b then -Complex.I else Complex.I) else 1

def marked (h : ℕ) (b : Bool) (x : Label h) : ℂ := flat h x * marker b x

theorem marked_flat (h : ℕ) (b : Bool) : sameModuli (flat h) (marked h b) := by
  intro x
  rw [marked,map_mul]
  unfold marker
  split_ifs <;> simp

theorem marked_unit (h : ℕ) (b : Bool) : read (vector (marked h b)) eye = 1 := by
  rw [← (coefficient_table.mpr (marked_flat h b)).agree diagonal_eye,read_energy,flat_unit]
  norm_num

theorem marked_pure (h : ℕ) (b : Bool) :
    Spectral.density (Torus.prepare (vector (marked h b))) ∈ pureSet (flat h) :=
  pure_iff.mpr ⟨_,marked_flat h b,(embed_density _).symm⟩

theorem endpoints_ne (p : 0 < h) :
    (fun _ : Fin h => false) ≠ (fun _ => true) := by
  intro e
  exact Bool.false_ne_true (congrFun e ⟨0,p⟩)

theorem marker_identity (p : 0 < h) (x y : Label h) :
    gram (realPart (vector (marker false))) x y - gram (realPart (vector (marker true))) x y =
      gram (vector (ghz 1)) x y - gram (vector (ghz (-1))) x y := by
  rw [realPart_pair,realPart_pair,gram_bar,gram_bar]
  have c (z : Label h) : z = (fun _ => false) ∨ z = (fun _ => true) ∨
      (z ≠ (fun _ => false) ∧ z ≠ (fun _ => true)) := by tauto
  have n := endpoints_ne p
  rcases c x with rfl|rfl|⟨a,b⟩ <;> rcases c y with rfl|rfl|⟨d,e⟩ <;>
    simp_all [gram,vector,ghz,marker,n.symm,Complex.I_mul_I]

theorem marker_read (p : 0 < h) (M : Obs (Label h)) :
    read (realPart (vector (marker false))) M - read (realPart (vector (marker true))) M =
      read (vector (ghz 1)) M - read (vector (ghz (-1))) M := by
  simp only [Quantum.read,Quantum.pair,← sum_sub_distrib,← sub_mul,marker_identity p]

theorem real_read {i : ℕ} (A : Ens (Label h) i) {w : Quantum.Word (Fin h)} (g : RealWord w) :
    read (realPart A) (matrix w) = read A (matrix w) := by
  rw [read_eq,table_part,evenTable]
  have z : (yset w).card = 0 := by unfold RealWord at g; simp [yset,g]
  rw [z,if_pos (by simp)]

theorem marked_read (p : 0 < h) {w : Quantum.Word (Fin h)} (g : RealWord w) :
    read (vector (marked h false)) (matrix w) - read (vector (marked h true)) (matrix w) =
      (Complex.normSq (flat h (fun _ => false)) : ℂ) *
        (read (vector (ghz 1)) (matrix w) - read (vector (ghz (-1))) (matrix w)) := by
  have u (b : Bool) : vector (marked h b) = scale (flat h (fun _ => false)) (vector (marker b)) := rfl
  rw [u,u,read_scale,read_scale,← mul_sub,← marker_read p,real_read _ g,real_read _ g]

assert_kernel_only marked_pure
assert_kernel_only marked_read
end
end TetraStereo.Clar.TorCost
