import TetraStereo.Combinatorics.UniversalMolClarTorusUniform

/-! # Pure rays and their coefficient moduli

A ray is represented by its ordinary rank-one density matrix. The
coefficient moduli are the only information the Z table supplies,
even if all total singlets are admitted as competitors.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {h : ℕ} {w c d : Label h → ℂ}

def pureSet (w : Label h → ℂ) : Set (Matrix (State h) (State h) ℂ) :=
  {M | ∃ f, Support.Invariant f ∧ SameZ (vector (superpose w)) (vector f) ∧
    M = density (vector f)}

def sameModuli (w c : Label h → ℂ) := ∀ s, Complex.normSq (c s) = Complex.normSq (w s)

theorem coefficient_table : SameZ (vector w) (vector c) ↔ sameModuli w c := by
  simp only [SameZ,Support.row_mass,vector,Fintype.sum_unique,Complex.ofReal_inj,sameModuli]
  exact forall_congr' fun _ => eq_comm

theorem rank_one (A : Ens (Label h) 1) : A = vector (ket A 0) := by
  funext s j
  rw [Subsingleton.elim j 0]
  rfl

theorem pure_table {f : State h → ℂ} :
    Support.Invariant f ∧ SameZ (vector (superpose w)) (vector f) ↔
      ∃ c, sameModuli w c ∧ f = superpose c := by
  rw [← Support.total_vector,← prepare_pure,mixed_fiber]
  constructor
  · rintro ⟨A,⟨p,e⟩,_⟩
    rw [rank_one A,prepare_pure] at p
    rw [rank_one A] at e
    exact ⟨_,coefficient_table.mp e,funext fun x => congrFun (congrFun p.symm x) 0⟩
  rintro ⟨c,m,rfl⟩
  exact ⟨vector c,⟨prepare_pure _,coefficient_table.mpr m⟩,fun A p =>
    prepare_injective (p.1.trans (prepare_pure c).symm)⟩

theorem prepared_density (c : Label h → ℂ) :
    density (vector (superpose c)) = embed h (density (vector c)) := by
  rw [embed_density,prepare_pure]

theorem pure_iff {M : Matrix (State h) (State h) ℂ} :
    M ∈ pureSet w ↔ ∃ c, sameModuli w c ∧ M = embed h (density (vector c)) := by
  constructor
  · rintro ⟨f,p,e,rfl⟩
    obtain ⟨c,m,rfl⟩ := pure_table.mp ⟨p,e⟩
    exact ⟨c,m,prepared_density c⟩
  rintro ⟨c,m,rfl⟩
  obtain ⟨p,e⟩ := (pure_table (f := superpose c)).mpr ⟨c,m,rfl⟩
  exact ⟨_,p,e,(prepared_density c).symm⟩

theorem ray_entry (c : Label h → ℂ) (s t : Label h) :
    density (vector c) s t = conj (c t) * c s := by
  simp [density_apply,Inertia.gram,vector]

theorem ray_phase (c : Label h → ℂ) {u : ℂ} (p : Complex.normSq u = 1) :
    density (vector (u • c)) = density (vector c) := by
  ext s t
  rw [ray_entry,ray_entry,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,
    mul_mul_mul_comm,← Complex.normSq_eq_conj_mul_self,p,Complex.ofReal_one,one_mul]

def origin (h : ℕ) : Label h := fun _ => false
abbrev Free (h : ℕ) := {s : Label h // s ≠ origin h}
abbrev Phase := {z : ℂ // Complex.normSq z = 1}
abbrev Parameters (h : ℕ) := Free h → Phase

theorem free_count (h : ℕ) : Fintype.card (Free h) = 2^h - 1 := by
  unfold Free
  rw [Fintype.card_subtype_compl (fun s => s = origin h),Fintype.card_subtype_eq,label_count]

theorem pinned_eq (n : w (origin h) ≠ 0) (a : c (origin h) = w (origin h))
    (b : d (origin h) = w (origin h)) (e : density (vector c) = density (vector d)) :
    c = d := by
  funext s
  have u := Matrix.ext_iff.mpr e s (origin h)
  rw [ray_entry,ray_entry,a,b] at u
  exact mul_left_cancel₀ (by simpa using n : conj (w (origin h)) ≠ 0) u

assert_kernel_only pure_table
assert_kernel_only pure_iff
assert_kernel_only free_count
assert_kernel_only pinned_eq
end
end TetraStereo.Clar.Torus
