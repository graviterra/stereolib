import TetraStereo.Combinatorics.UniversalMolClarTorCostTight

/-! # Code membership forced by four-spin tests

Only diagonal moments on at most four sites and two-site X
correlations are needed. Neither normalization nor a matching
or singlet promise on the competing physical ensemble is used.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}

variable {A : Ens (Label h) i} {B : Ens (Torus.State h) n} {r : Bool} {m f : ℕ}

theorem balance_code (A : Ens (Label h) i) : Balance (Torus.prepare A) :=
  fun k => Support.member_zero (Support.drawn_iff.mp (prepare_inside A) k)

theorem balance_rival (e : ∀ j k,
    read (Torus.prepare A) (matrix (xPair j k)) = read B (matrix (xPair j k))) : Balance B := by
  have bp := (Support.drawn_iff.mp (prepare_inside A)).x_words
  have q := Support.only_iff.mp (transfer_x e bp)
  exact fun k => Support.collective_iff.mpr (q k)

theorem prepares (a : Balance B) (g : ∀ j, Exact j (law B)) :
    Torus.prepare (Torus.recover B) = B := by
  have s (k) : OnCode (Quantum.ket B k) := by
    intro x u
    have e : law B x ≠ 0 := fun n => u ((law_eq_zero _ _).mp n k)
    exact active_all.mp fun j => g j x e
  have t : Support.InSpan (Support.graph (inside h)) B := by
    intro k
    refine (Support.support_iff (Support.chart_two (interiorChart h))).mpr ⟨?_,a k⟩
    intro x u
    obtain ⟨z,w⟩ := s k x u
    exact Support.member_support (code_inside z) x w
  funext x k
  change Quantum.ket (Torus.prepare (Torus.recover B)) k x = Quantum.ket B k x
  rw [prepare_column]
  exact congrFun (Torus.reconstruct (sections (t k) (s k))) x

theorem recover_from_pairs (d : TestsOn univ (law (Torus.prepare A)) (law B))
    (e : ∀ j k, read (Torus.prepare A) (matrix (xPair j k)) = read B (matrix (xPair j k))) :
    Torus.prepare (Torus.recover B) = B :=
  prepares (balance_rival e) (support_rival (balance_code A) (balance_rival e) d)

theorem xx {C : Ens (Torus.State h) i} (hm : 2 ≤ m) (hf : 2 ≤ f)
    (d : Observes r m f C B) (j k) :
    read C (matrix (xPair j k)) = read B (matrix (xPair j k)) := by
  have w : Quantum.weight (xPair j k) ≤ 2 := by
    by_cases e : j = k
    · simp [xPair,e,Quantum.weight]
    rw [xPair,if_neg e]
    exact weight_both j k X
  refine d _ ?_ (w.trans hm) ?_
  · intro _ l
    by_cases e : j = k
    · simp [xPair,e]
    simp only [xPair,if_neg e,both]
    split <;> decide
  · have := split_weight (a := Z) (by decide) (xPair j k)
    omega

theorem confinement (hm : 4 ≤ m) (hf : 2 ≤ f)
    (d : Observes r m f (Torus.prepare A) B) : Torus.prepare (Torus.recover B) = B :=
  recover_from_pairs (four_z hm d) (xx (by omega) hf d)

theorem confinement_empty {B : Ens (Torus.State 0) n} :
    Torus.prepare (Torus.recover B) = B := by
  apply prepares _ (fun j => Fin.elim0 j)
  intro k
  funext x
  simp [Support.collective,Idx,Sites]

assert_kernel_only recover_from_pairs
assert_kernel_only confinement
assert_kernel_only confinement_empty
end
end TetraStereo.Clar.TorCost.Locality
