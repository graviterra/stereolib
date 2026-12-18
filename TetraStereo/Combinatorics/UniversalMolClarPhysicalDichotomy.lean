import TetraStereo.Combinatorics.UniversalMolClarPhysicalParity

/-! # The total variation dichotomy and lossless four-site parity

For a pair of repeated binary columns, every informative two-X
setting has the same total variation, the positive singlet overlap.
One four-site parity of that very setting captures all of it.
The parity is also optimal among X/Z Pauli words of any weight.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j : Sites I} {x : Bits I}

def ray (P Q R S : Drawing E) := vector (state P Q R S)

def Sharp {r s} (A : Ens (Bits I) r) (B : Ens (Bits I) s) (i j : Sites I) (d : ℝ) :=
  ∃ a b, outside i j a ∧ outside i j b ∧ a ≠ b ∧ Quantum.weight (pulse i j a b) = 4 ∧
    ‖contrast A B (matrix (pulse i j a b))‖ = 2*d

theorem Sharp.swap {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s} {d : ℝ}
    (k : Sharp A B i j d) : Sharp B A i j d := by
  obtain ⟨a,b,p,q,n,t,g⟩ := k
  exact ⟨a,b,p,q,n,t,(norm_sub_rev _ _).trans g⟩

theorem Sharp.le {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s} {d : ℝ}
    (k : Sharp A B i j d) : d ≤ variation A B (xmask i j) := by
  obtain ⟨a,b,_,_,_,_,g⟩ := k
  exact le_of_mul_le_mul_left (g.symm.trans_le ((pulse_observed _ _ _ _).variation A B))
    (by norm_num : (0:ℝ) < 2)

theorem collision.sharp (f : collision P Q R S) (h : i ≠ j)
    (u : Isolated P Q R S i j x) :
    Sharp (ray P Q R S) (ray R S P Q) i j (Star.overlap P.val Q.val) := by
  obtain ⟨y,v⟩ := f.touches u.1
  obtain ⟨a,b,p,q,n,s,d⟩ := f.witness h u v
  exact ⟨a,b,p,q,n,pulse_weight h p q n,pulse_effect f p q n s u.1 v d⟩

theorem collision.saturates (f : collision P Q R S) (h : i ≠ j)
    (k : variation (ray P Q R S) (ray R S P Q) (xmask i j) ≠ 0) :
    Sharp (ray P Q R S) (ray R S P Q) i j (Star.overlap P.val Q.val) := by
  rcases f.isolation h k with ⟨_,p⟩|⟨_,p⟩
  · exact f.sharp h p
  have g : collision R S P Q := Eq.symm f
  rw [f.overlap]
  exact (g.sharp h p).swap

theorem collision.dichotomy (f : collision P Q R S) (h : i ≠ j) :
    variation (ray P Q R S) (ray R S P Q) (xmask i j) = 0 ∨
    (variation (ray P Q R S) (ray R S P Q) (xmask i j) = Star.overlap P.val Q.val ∧
     Sharp (ray P Q R S) (ray R S P Q) i j (Star.overlap P.val Q.val)) := by
  by_cases z : variation (ray P Q R S) (ray R S P Q) (xmask i j) = 0
  · exact .inl z
  have u := f.saturates h z
  exact .inr ⟨le_antisymm (f.variation_le h) u.le,u⟩

theorem collision.variation_eq (f : collision P Q R S) {a : Bits I} (m : flips a = 2)
    (k : variation (ray P Q R S) (ray R S P Q) a ≠ 0) :
    variation (ray P Q R S) (ray R S P Q) a = Star.overlap P.val Q.val := by
  obtain ⟨i,j,h,rfl⟩ := masks m
  exact ((f.dichotomy h).resolve_left k).1

theorem collision.variation_max (f : collision P Q R S) (n : duo P Q ≠ duo R S) :
    IsGreatest {d | ∃ a, flips a = 2 ∧ variation (ray P Q R S) (ray R S P Q) a = d}
      (Star.overlap P.val Q.val) := by
  constructor
  · obtain ⟨a,z,m,e⟩ := f.attained n
    refine ⟨a,m,f.variation_eq m ?_⟩
    intro p
    have eq := sub_eq_zero.mpr (variation_zero.mp p z)
    change gap (vector (state P Q R S)) (vector (state R S P Q)) a z = 0 at eq
    rw [e] at eq
    exact (by simp : (1:ℂ)/2^(Fintype.card I+2) ≠ 0) eq
  rintro _ ⟨a,m,rfl⟩
  obtain ⟨i,j,h,rfl⟩ := masks m
  exact f.variation_le h

theorem collision.pauli_max (f : collision P Q R S) (n : duo P Q ≠ duo R S) :
    IsGreatest {d | ∃ w : Quantum.Word (Sites I), (∀ k, w k ≠ Y) ∧
      ‖Physical.contrast (ray P Q R S) (ray R S P Q) (matrix w)‖ = d}
      (2 * Star.overlap P.val Q.val) := by
  constructor
  · obtain ⟨a,m,e⟩ := (f.variation_max n).1
    obtain ⟨i,j,h,rfl⟩ := masks m
    obtain ⟨u,v,_,_,_,_,s⟩ := f.saturates h (e.trans_ne (Star.overlap_pos _ _).ne')
    exact ⟨pulse i j u v,pulse_real _ _ _ _,s⟩
  rintro _ ⟨w,p,rfl⟩
  exact f.pauli_le p

assert_kernel_only collision.saturates
assert_kernel_only collision.dichotomy
assert_kernel_only collision.variation_eq
assert_kernel_only collision.variation_max
assert_kernel_only collision.pauli_max
end
end TetraStereo.Clar.Physical
