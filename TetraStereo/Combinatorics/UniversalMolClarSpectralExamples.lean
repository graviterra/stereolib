import TetraStereo.Combinatorics.UniversalMolClarSpectralLevels

/-! # Sharp spectra for products of arbitrary local dimensions

Embedding the two-level examples retains a nonzero difference.
The rank and inertia inequalities force equality on both sides,
even though only upper bounds were used in the embedding.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H] [DecidableEq H] {J : Type*} [Fintype J] [DecidableEq J]
  {G : J → Type*} [∀ j, Fintype (G j)] {d k : ℕ}

def Extremal (d : ℕ) (P N : Matrix H H ℂ) :=
  State P ∧ State N ∧ P ≠ N ∧ P.rank = 2^(d-1) ∧ N.rank = 2^(d-1) ∧
  (reMatrix P).rank = realFloor d ∧ (reMatrix N).rank = realFloor d ∧
  ∃ h : (P-N).IsHermitian, positiveCount h = 2^(d-1) ∧ negativeCount h = 2^(d-1)

theorem embed_extremal {p : Word J → Prop} {P N : Operator J} (hd : 1 ≤ d)
    (early : ∀ w, (yset w).card < d → p w) (h : Sharp d p P N)
    (f : ∀ j, Bool → G j) (inj : ∀ j, Function.Injective (f j))
    (F : ArrayOp G → Prop)
    (lift : ∀ {i n} (A : Ens (Spin J) i) (B : Ens (Spin J) n),
      (∀ w, p w → table A w = table B w) →
      Measures F (density (encode (Ranks.product (Ranks.includePair f)) A))
        (density (encode (Ranks.product (Ranks.includePair f)) B))) :
    ∃ X Y, Extremal d X Y ∧ Measures F X Y := by
  obtain ⟨⟨a,b,ne,m,_⟩,r,s,u,v,_⟩ := h
  obtain ⟨A,ea⟩ := positive_factor a.1
  obtain ⟨B,eb⟩ := positive_factor b.1
  rw [measures_paulis _ _ _ a.1.isHermitian b.1.isHermitian,ea,eb,mom_density,mom_density] at m
  let V := Ranks.product (Ranks.includePair f)
  let X := density (encode V A)
  let Y := density (encode V B)
  have real : Ranks.RealCode V := Ranks.product_real (Ranks.include_real f)
  have ax : State X := by
    rw [ea,state_iff] at a
    exact (state_iff _).mpr ((Ranks.include_mass f inj A).trans a)
  have ny : State Y := by
    rw [eb,state_iff] at b
    exact (state_iff _).mpr ((Ranks.include_mass f inj B).trans b)
  have dif : X ≠ Y := by
    intro e
    apply ne
    rw [ea,eb,density_eq_iff]
    exact (faithful (Ranks.include_ortho f inj) A B).mp (density_eq_iff.mp e)
  have g : SkewBelow d X Y := (measures_levels _ _ _).mpr
    (Ranks.include_agrees f (fun w l => m w (early w l)))
  have l := levels_below ax.1 ny.1 dif hd g
  have q := levels_below ny.1 ax.1 dif.symm hd g.symm
  have ca := (budget_iff A _ _).mpr
    (show (density A).rank ≤ 2^(d-1) ∧ (reMatrix (density A)).rank ≤ realFloor d from
      by rw [← ea,r,u];exact ⟨le_rfl,le_rfl⟩)
  have cb := (budget_iff B _ _).mpr
    (show (density B).rank ≤ 2^(d-1) ∧ (reMatrix (density B)).rank ≤ realFloor d from
      by rw [← eb,s,v];exact ⟨le_rfl,le_rfl⟩)
  have x := (budget_iff _ _ _).mp (ca.encoded real)
  have y := (budget_iff _ _ _).mp (cb.encoded real)
  have z := ax.1.isHermitian.sub ny.1.isHermitian
  have sig := levels_inertia (G := G) z (sub_ne_zero.mpr dif) hd (fun O o => by
    rw [sub_mul,Matrix.trace_sub,sub_eq_zero]
    exact g O o)
  exact ⟨X,Y,⟨ax,ny,dif,x.1.antisymm l.1,y.1.antisymm q.1,x.2.antisymm l.2,y.2.antisymm q.2,z,
    ((positive_le z rfl ny.1).trans x.1).antisymm sig.1,
    ((negative_le z rfl ax.1).trans y.1).antisymm sig.2⟩,lift A B m⟩

omit [Fintype J] [DecidableEq J] in
theorem two_levels (G : J → Type*) [∀ j, Nontrivial (G j)] :
    ∃ f : ∀ j, Bool → G j, ∀ j, Function.Injective (f j) := by
  choose a b n using fun j => exists_pair_ne (G j)
  refine ⟨fun j v => if v then b j else a j,?_⟩
  intro j v w
  cases v <;> cases w <;> simp [n j,(n j).symm]

variable (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]

theorem sharp_prices (hd : 1 ≤ d) (le : d ≤ k) :
    ∃ X Y, Extremal d X Y ∧ Measures (prices G (2*k + (d-1))) X Y := by
  obtain ⟨f,inj⟩ := two_levels G
  obtain ⟨P,N,h⟩ := sharp_cost hd le
  apply embed_extremal hd (fun _ l => .inr l) h f inj
  intro i n A B e
  rw [measures_prices]
  exact Ranks.include_affordable f inj (fun w l => e w (.inl (by omega)))

theorem sharp_levels {S : Finset (Fin k)} (ne : S ≠ ∅) :
    ∃ X Y, Extremal S.card X Y ∧ Measures (levels G (fun T => T ≠ S)) X Y := by
  obtain ⟨f,inj⟩ := two_levels G
  obtain ⟨P,N,h⟩ := sharp_support ne
  apply embed_extremal (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
    (fun _ l e => l.ne (congrArg Finset.card e)) h f inj
  intro i n A B e
  rw [measures_levels]
  exact Ranks.include_agrees f e

assert_kernel_only embed_extremal
assert_kernel_only sharp_prices
assert_kernel_only sharp_levels
end
end TetraStereo.Clar.Quantum.Spectral
