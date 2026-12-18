import TetraStereo.Combinatorics.UniversalMolClarSpectralInertia

/-! # Strict completeness and the signed kernel criterion

All traces and ranks refer to ordinary matrices. The competitor
is an arbitrary density matrix. The trace constraint in the
kernel is explicit, whether or not the identity is measured.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H]

def Determines (P : Matrix H H ℂ → Prop) (R : Matrix H H ℂ → Matrix H H ℂ → Prop) :=
  ∀ M N, State M → State N → P M → R M N → M = N

def Measures (F : Matrix H H ℂ → Prop) (M N : Matrix H H ℂ) :=
  ∀ O, F O → (M * O).trace = (N * O).trace

def Complete (F P : Matrix H H ℂ → Prop) := Determines P (Measures F)

def Null (F : Matrix H H ℂ → Prop) (M : Matrix H H ℂ) :=
  M.trace = 0 ∧ ∀ O, F O → (M * O).trace = 0

theorem determines_iff {P : Matrix H H ℂ → Prop} {R : Matrix H H ℂ → Matrix H H ℂ → Prop}
    {Q : ∀ {i}, Ens H i → Prop} {E : ∀ {i j}, Ens H i → Ens H j → Prop}
    (p : ∀ {i} (A : Ens H i), P (density A) ↔ Q A)
    (e : ∀ {i j} (A : Ens H i) (B : Ens H j), R (density A) (density B) ↔ E A B) :
    Determines P R ↔
      ∀ {i j : ℕ} (A : Ens H i) (B : Ens H j),
        read A eye = 1 → read B eye = 1 → Q A → E A B → gram A = gram B := by
  constructor
  · intro h i j A B a b q g
    exact density_eq_iff.mp (h _ _ ((state_iff A).mpr a) ((state_iff B).mpr b)
      ((p A).mpr q) ((e A B).mpr g))
  intro h M N m n f g
  obtain ⟨A,a⟩ := positive_factor m.1
  obtain ⟨B,b⟩ := positive_factor n.1
  rw [a] at m f g ⊢
  rw [b] at n g ⊢
  exact density_eq_iff.mpr (h _ _ ((state_iff A).mp m) ((state_iff B).mp n)
      ((p A).mp f) ((e A B).mp g))

variable {F : Matrix H H ℂ → Prop} {M N : Matrix H H ℂ} {i j : ℕ}

theorem null_sub (F : Matrix H H ℂ → Prop) (M N : Matrix H H ℂ) :
    Null F (M - N) ↔ M.trace = N.trace ∧ Measures F M N := by
  simp only [Null,Measures,sub_mul,Matrix.trace_sub,sub_eq_zero]

theorem Measures.symm (e : Measures F M N) : Measures F N M :=
  fun O o => (e O o).symm

theorem Measures.rescale {A : Ens H i} {B : Ens H j}
    (e : Measures F (density A) (density B)) (c : ℂ) :
    Measures F (density (scale c A)) (density (scale c B)) := by
  intro O o
  change (density (scale c A) * Matrix.of O).trace = (density (scale c B) * Matrix.of O).trace
  rw [← read_trace,← read_trace,read_scale,read_scale,read_trace,read_trace]
  exact congrArg (fun x => (Complex.normSq c : ℂ) * x) (e _ o)

variable [DecidableEq H]

theorem normalize_null (h : M.IsHermitian) (nz : M ≠ 0) (z : Null F M) :
    ∃ P N, State P ∧ State N ∧ P ≠ N ∧ Measures F P N ∧
      P.rank ≤ positiveCount h ∧ N.rank ≤ negativeCount h := by
  obtain ⟨A,B,e⟩ := spectral_split h
  rw [e,null_sub] at z
  have tr : read A eye = read B eye := by rw [read_eye_trace,read_eye_trace,z.1]
  have ne : gram A ≠ gram B := fun d => nz (e.trans (sub_eq_zero.mpr (density_eq_iff.mpr d)))
  obtain ⟨c,_,a,b,u⟩ := normalize_two _ _ tr ne
  exact ⟨_,_,(state_iff _).mpr a,(state_iff _).mpr b,mt density_eq_iff.mp u,z.2.rescale c,
    density_rank_le _,density_rank_le _⟩

theorem kernel_criterion (F : Matrix H H ℂ → Prop) (r : ℕ) :
    Complete F (fun M => M.rank ≤ r) ↔
      ∀ (M : Matrix H H ℂ) (h : M.IsHermitian), M ≠ 0 → Null F M →
        r < positiveCount h ∧ r < negativeCount h := by
  constructor
  · intro u M h nz z
    obtain ⟨P,N,p,n,ne,m,a,b⟩ := normalize_null h nz z
    exact ⟨lt_of_not_ge fun le => ne (u P N p n (a.trans le) m),
      lt_of_not_ge fun le => ne.symm (u N P n p (b.trans le) m.symm)⟩
  intro u P N p n le m
  by_contra ne
  have h := p.1.isHermitian.sub n.1.isHermitian
  have z := (null_sub F P N).mpr ⟨p.2.trans n.2.symm,m⟩
  exact (u _ h (sub_ne_zero.mpr ne) z).1.not_ge ((positive_le h rfl n.1).trans le)

assert_kernel_only determines_iff
assert_kernel_only normalize_null
assert_kernel_only kernel_criterion
end
end TetraStereo.Clar.Quantum.Spectral
