import TetraStereo.Combinatorics.UniversalMolClarFourCone

/-! # One state defeats all shorter lists of scalar readings

At every strictly positive vector of weights on the rank-one atoms,
a missing linear direction can be added with sufficiently small scale.
-/
namespace TetraStereo.Clar.Four
open Finset Quantum Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H : Type*} [Fintype H]

theorem shift_pos (w a : H → ℝ) (p : ∀ j, 0 < w j) :
    ∃ e : ℝ, 0 < e ∧ ∀ j, 0 ≤ (w + e • a) j := by
  by_cases ne : Nonempty H
  · let b := fun j => w j / (|a j|+1)
    obtain ⟨i,_,m⟩ := univ.exists_min_image b univ_nonempty
    have t : 0 < b i := div_pos (p i) (by positivity)
    refine ⟨b i,t,fun j => ?_⟩
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < |a j| + 1)).mp (m j (mem_univ _))
    change 0 ≤ w j + b i * a j
    have l := mul_le_mul_of_nonneg_left (neg_le_abs (a j)) t.le
    linarith
  exact ⟨1,zero_lt_one,fun j => (ne ⟨j⟩).elim⟩

theorem shift (w a : H → ℝ) (p : ∀ j, 0 < w j) :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ j, 0 ≤ (w + e • a) j := by
  obtain ⟨e,pos,k⟩ := shift_pos w a p
  exact ⟨e,pos.ne',k⟩

variable {I T : Type*} [Fintype I] {E : I → I → Prop} {w : Pair E → ℝ}

abbrev Reading (I : Type*) := Obs (Bits I) →ₗ[ℝ] ℝ
def Resolves (E : I → I → Prop) (X : Obs (Bits I)) (L : T → Reading I) :=
  ∀ Y, Data E Y → (∀ i, L i X = L i Y) → X = Y

def augment (E : I → I → Prop) (L : T → Reading I) :=
  (LinearMap.pi fun j : Option T => Option.elim j mass L).comp (cone E)

theorem lower_at [Fintype T] (c : Chart E) (p : ∀ j, 0 < w j) (h : mass (cone E w) = 1)
    {L : T → Reading I} (ok : Resolves E (cone E w) L) :
    Fintype.card (Drawing E)^2 - 1 ≤ Fintype.card T := by
  have inj : Function.Injective (augment E L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨e,ne,good⟩ := shift w a p
    have z : augment E L (w + e • a) = augment E L w := by rw [map_add,map_smul,ha,smul_zero,add_zero]
    have u : mass (cone E (w + e • a)) = mass (cone E w) := congrFun z none
    have eq := ok _ (data _ good (u.trans h)) fun i => (congrFun z (some i)).symm
    have t := (cone_inj c eq).symm
    exact (smul_eq_zero.mp (add_left_cancel (t.trans (add_zero _).symm))).resolve_left ne
  have k := LinearMap.finrank_le_finrank_of_injective (f := augment E L) inj
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_option] at k
  rw [show Fintype.card (Pair E) = Fintype.card (Drawing E)^2 by simp [Pair,pow_two]] at k
  omega

theorem interior (c : Chart E) (ne : Nonempty (Drawing E)) :
    ∃ w : Pair E → ℝ, (∀ i, 0 < w i) ∧ mass (cone E w) = 1 := by
  let A := encode (Product.code E) (mix (fun _ => (1:ℝ)))
  have g : gram A = cone E 1 := cone_gram (fun _ => 1) (fun _ => zero_le_one)
  have pos : 0 < energy A := (energy_nonneg A).lt_of_ne fun e => by
    have bad : cone E 1 = cone E 0 := g.symm.trans ((energy_zero e.symm).trans (map_zero _).symm)
    obtain ⟨i⟩ := ne
    exact one_ne_zero (congrFun (cone_inj c bad) (i,i) : (1:ℝ) = 0)
  refine ⟨(energy A)⁻¹ • (1 : Pair E → ℝ),fun _ => ?_,?_⟩
  · simp [inv_pos.mpr pos]
  rw [map_smul,map_smul,←g,mass_gram,smul_eq_mul,inv_mul_cancel₀ pos.ne']

assert_kernel_only shift_pos
assert_kernel_only lower_at
assert_kernel_only interior
end
end TetraStereo.Clar.Four
