import TetraStereo.Combinatorics.UniversalMolClarTorCostLower

/-! # Physical matrices, ordinary ranks and reduced states

The density convention transposes the amplitude Gram. Consequently
the reduced matrix below has the conventional order of its labels.
The two ranks are those of the physical density matrix and of its
entrywise real part, taken over their respective scalar fields.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (density reMatrix IsReal density_eq_iff)
open scoped Matrix ComplexOrder
variable {h i n m f : ℕ}

abbrev Op (h : ℕ) := Matrix (Torus.State h) (Torus.State h) ℂ

def Prepared (M : Op h) :=
  ∃ X : Matrix (Label h) (Label h) ℂ, X.PosSemidef ∧ M = embed h X

def CodeStrict (R : Op h → Op h → Prop) (P : Op h → Prop) :=
  ∀ M N, Spectral.State M → Spectral.State N → Prepared M → Prepared N → P M → R M N → M = N

def AmbientStrict (R : Op h → Op h → Prop) (P : Op h → Prop) :=
  ∀ M N, Spectral.State M → Spectral.State N → Prepared M → P M → R M N → M = N

def joint (h m f : ℕ) (M N : Op h) := ∀ w : Pattern h,
  Quantum.weight w ≤ m → other Z w ≤ f →
    (M * Matrix.of (matrix w)).trace = (N * Matrix.of (matrix w)).trace

def reduction (M : Op h) (S : Finset (Sites (Idx h))) : Op h :=
  Matrix.of fun x y => ∑ a, ∑ b, if keptLabels S x y a b then M a b else 0

def marginals (h m : ℕ) (M N : Op h) :=
  ∀ S, S.card ≤ m → reduction M S = reduction N S

theorem joint_iff {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} :
    joint h m f (density A) (density B) ↔ Observes false m f A B := by
  simp only [joint,Observes,← Spectral.read_trace]
  exact ⟨fun e w _ => e w,fun e w => e w (any w)⟩

theorem reduction_density (A : Ens (Torus.State h) i) (S : Finset (Sites (Idx h)))
    (x y : Torus.State h) : reduction (density A) S x y = partialTrace A S y x := by
  rw [reduction,Matrix.of_apply,partialTrace,sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have e : keptLabels S x y a b ↔ keptLabels S y x b a := by
    exact forall_congr' fun j => by split <;> first | exact and_comm | exact eq_comm
  simp only [e,Spectral.density_apply]

theorem reductions_iff {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} :
    marginals h m (density A) (density B) ↔ UpTo m A B := by
  constructor
  · intro e S q
    funext x y
    rw [← reduction_density,← reduction_density,e S q]
  intro e S q
  ext x y
  rw [reduction_density,reduction_density,e S q]

theorem marginals_joint {M N : Op h} (a : M.PosSemidef) (b : N.PosSemidef) :
    marginals h m M N ↔ joint h m (50*h) M N := by
  obtain ⟨A,u⟩ := Spectral.positive_factor a
  obtain ⟨B,v⟩ := Spectral.positive_factor b
  rw [u,v,joint_iff,reductions_iff,up_to_iff]
  exact ⟨fun e w _ p _ => e w p,fun e w p => e w (any w) p (all_flips w)⟩

theorem prepared (A : Ens (Label h) i) : Prepared (density (Torus.prepare A)) :=
  ⟨_,Spectral.density_pos A,(embed_density A).symm⟩

theorem Prepared.factor {M : Op h} (a : Prepared M) :
    ∃ (i : ℕ) (A : Ens (Label h) i), M = density (Torus.prepare A) := by
  obtain ⟨X,p,rfl⟩ := a
  obtain ⟨A,q⟩ := Spectral.positive_factor p
  rw [q]
  exact ⟨_,A,embed_density A⟩

theorem state_prepared (A : Ens (Label h) i) :
    Spectral.State (density (Torus.prepare A)) ↔ read A eye = 1 := by
  rw [Spectral.state_iff,read_energy,prepare_energy,← read_energy]

theorem rank_prepared (A : Ens (Label h) i) :
    (density (Torus.prepare A)).rank = (density A).rank := by rw [← embed_density,embed_rank]

theorem part_prepared (A : Ens (Label h) i) :
    Torus.prepare (Ranks.realPart A) = Ranks.realPart (Torus.prepare A) :=
  Ranks.RealCode.part (V := code) (fun x y => code_real x y) _

theorem real_rank_prepared (A : Ens (Label h) i) :
    (reMatrix (density (Torus.prepare A))).rank = (reMatrix (density A)).rank := by
  rw [← Spectral.rank_realPart,← part_prepared,rank_prepared,Spectral.rank_realPart]

theorem real_prepared (A : Ens (Label h) i) :
    IsReal (density (Torus.prepare A)) ↔ IsReal (density A) := by
  rw [← Spectral.real_iff,← Spectral.real_iff,Ranks.real_iff_part,Ranks.real_iff_part,
    ← part_prepared,prepare_faithful]

assert_kernel_only joint_iff
assert_kernel_only marginals_joint
assert_kernel_only rank_prepared
assert_kernel_only real_rank_prepared
assert_kernel_only real_prepared
end
end TetraStereo.Clar.TorCost
