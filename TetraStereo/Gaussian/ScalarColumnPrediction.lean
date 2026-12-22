import TetraStereo.Gaussian.ScalarColumnDistribution
import TetraStereo.Gaussian.ScalarColumnScores

/-!
# Graviterra — a converse for finite prediction on old quotients

A relation may predict X on a quotient with an exceptional input
subspace. The finite-length test bounds this agreement. Conversely
one column giving defect a supplies one such relation whose excess
is at least a. The converse uses one avoiding reference action.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def excess (X : Space S →+ Space S) (n : ℕ)
    (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)) :=
  ((n:ℝ)+1) * (rank (agreement R X) - rank Z) - (rank (start R) - rank Z)

def Predictions (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    D.has R → D.has Z → VerticalIn R Z → excess X n R Z ≤ 0

theorem agreement_le (hd : InAmbient (ambient S) D) (hr : D.has R)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) (n : ℕ) :
    rank (agreement R X) ≤ rank (list X (paths R n)) := by
  have hl := labeled hx (hd (old hr n))
  have e : agreement R X ⊆ select first '' list X (paths R n) :=
    fun _ hv => ⟨_,travels hr keep hv n,rfl⟩
  have f := select_has (ambient S).alg (first (J := J) (n := n))
  have h : rank (agreement R X) ≤ rank (select first '' list X (paths R n)) :=
    mono (ranks S) (agreement_has (hd hr) hx) (image_has f hl) e
  exact h.trans ((le_add_of_nonneg_right (nonneg (ranks S) (part_has f hl))).trans_eq
    (nullity (ranks S) f hl).symm)

theorem of_vertical {I : Type} {P : Set (I → Space S)} (i o : J → I)
    (hz : (ambient S).alg.has Z) (det : VerticalIn (saturation i o P Z) Z) :
    ∀ v ∈ P, select i v ∈ Z → select o v ∈ Z := by
  intro v hv h
  let y : J ⊕ J → Space S := Sum.elim (0 - select i v) 0
  let w := select (Sum.elim i o) v + y
  have mem : w ∈ saturation i o P Z :=
    ⟨_,⟨v,hv,rfl⟩,y,⟨(ambient S).diff hz ((ambient S).zero hz) h,(ambient S).zero hz⟩,rfl⟩
  have e : w ∘ Sum.inl = 0 := by
    change select i v + (0 - select i v) = 0
    simp
  have a : select o v + 0 ∈ Z := det w mem e
  rwa [add_zero] at a

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (hu : Admissible D U)
include hd cl l hx keep

theorem excess_bound (hr : D.has R) (hz : D.has Z) (det : VerticalIn R Z) (n : ℕ) :
    excess X n R Z ≤ Fintype.card J * potential D X n := by
  apply le_trans _ (gain_bound hd hx cl l (old hr n))
  have a := mul_le_mul_of_nonneg_left (agreement_le hd hr hx keep n)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [excess,gain]
  linarith only [a,cost (hd hr) (hd hz) det n]

include hu
theorem detects {P : Set (Index n J → Space S)} (hp : D.has P) :
    ∃ (T : Set ((Fin n × J) ⊕ (Fin n × J) → Space S)) (Z : Set (Fin n × J → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ gain X P ≤ excess X n T Z := by
  obtain ⟨Z,hz,ht,det,f⟩ := quotient_formula prev next hd l cl hu hp
  obtain ⟨_,e⟩ := f X hx keep
  refine ⟨_,_,ht,hz,det,?_⟩
  have eq : list U (restrictInput P prev Z) = list U P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz prev next
      (of_vertical prev next (hd hz) det) v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have d := (all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (restrict_has prev hp hz)
  rw [eq] at d
  rw [excess,← e,saturated_start prev next (hd hz),rank_saturated prev (hd hp) (hd hz),gain]
  unfold list at *
  linarith only [d]

theorem predictions_iff : Density D X n ↔ Predictions D X n := by
  constructor
  · intro den J _ R Z hr hz det
    have e := excess_bound hd cl l hx keep hr hz det n
    rwa [(passing hd hx cl l).mp den,mul_zero] at e
  intro h J _ P hp
  obtain ⟨_,_,ht,hz,v,e⟩ := detects hd cl l hx keep hu hp
  exact sub_nonpos.mp (e.trans (h ht hz v))

theorem prediction_witness (n : ℕ) :
    ∃ (T : Set ((Fin n × Unit) ⊕ (Fin n × Unit) → Space S)) (Z : Set (Fin n × Unit → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ potential D X n ≤ excess X n T Z := by
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
  rw [← e]
  exact detects hd cl l hx keep hu hp

#print axioms agreement_le
#print axioms of_vertical
#print axioms excess_bound
#print axioms detects
#print axioms predictions_iff
#print axioms prediction_witness

end Graviterra.ScalarIteration
end
