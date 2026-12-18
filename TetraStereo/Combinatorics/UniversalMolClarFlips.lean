import TetraStereo.Combinatorics.UniversalMolClarSignals
import TetraStereo.Combinatorics.UniversalMolClarSolid

/-! # Connectivity by single-face changes

Take a positive maximum of the height of the matching difference.
On a plateau the second, calibrated potential selects a face where
all outgoing edges belong to the first matching. Changing that face
lowers the sum of the absolute heights by one.
-/
namespace TetraStereo.Clar.Hex
open Finset Equiv Dual Matching Relation
open scoped Classical
noncomputable section

variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}

def Triangle (p r : Point) :=
  p.1 ≤ r.1 ∧ p.2 ≤ r.2 ∧ r.1+r.2 ≤ p.1+p.2+1

def FaceStep (a : Chart E) (P Q : Drawing E) :=
  P ≠ Q ∧ ∃ p : Point, ∀ i, Q.val i ≠ P.val i → Triangle p (a.R i)

theorem start_tri {r l : Point} (h : Neighbor l r) : Triangle (start r l) r := by
  rcases around h with e|e|e <;> rw [e] <;> simp [Triangle,west,south] <;> omega

theorem flip_symm {P Q : Drawing E} (h : FaceStep a P Q) : FaceStep a Q P := by
  obtain ⟨n,p,h⟩ := h
  exact ⟨Ne.symm n,p,fun i e => h i (Ne.symm e)⟩

variable [Fintype I] {P Q : Drawing E} {u : Face B → ℤ}

def Difference (a : Chart E) (P Q : Drawing E) (u : Face B → ℤ) :=
  u none = 0 ∧ ∀ e, drop (net a B) u e = price P.val e - price Q.val e

def volume (u : Face B → ℤ) := ∑ f, (u f).natAbs

theorem crest (G : Solid a B) (h : Difference a P Q u) (up : ∃ f, 0 < u f) :
    ∃ f, 0 < u f ∧ ∀ e, (net a B).s e = f → price P.val e = 1 := by
  let D := net a B
  obtain ⟨v,cal⟩ := calibrated G P.property
  obtain ⟨i,hi⟩ := up
  obtain ⟨g,_,mg⟩ := univ.exists_max_image u ⟨i,mem_univ _⟩
  let T := univ.filter fun f => u f = u g
  obtain ⟨f,hf,mf⟩ := T.exists_max_image v ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eg : u f = u g := (mem_filter.mp hf).2
  have pos : 0 < u f := by rw [eg];exact hi.trans_le (mg i (mem_univ _))
  refine ⟨f,pos,fun e es => ?_⟩
  have m : u (D.t e) ≤ u f := (mg _ (mem_univ _)).trans_eq eg.symm
  have d : u f - u (D.t e) = price P.val e - price Q.val e := by
    rw [← es];exact h.2 e
  by_contra ne
  have z : price P.val e = 0 := by unfold price at *;split at ne <;> simp_all
  have nn := nonneg Q.val e
  have et : u (D.t e) = u f := by omega
  have le := mf (D.t e) (mem_filter.mpr ⟨mem_univ _,et.trans eg⟩)
  have r (x : Face B) (hx : u x = u f) : x ≠ none := by
    rintro rfl
    exact pos.ne (h.1.symm.trans hx)
  have c : 3 * price P.val e = 1 + (v (D.s e) - v (D.t e)) :=
    cal e (r _ (congrArg u es)) (r _ et)
  have e' : D.s e = f := es
  rw [e',z] at c
  omega

theorem descend (G : Solid a B) (h : Difference a P Q u) (up : ∃ f, 0 < u f) :
    ∃ R : Drawing E, FaceStep a P R ∧
      ∃ w : Face B → ℤ, Difference a R Q w ∧ volume w < volume u := by
  obtain ⟨f,hf,out⟩ := crest G h up
  have nf : f ≠ none := by rintro rfl;exact hf.ne h.1.symm
  obtain ⟨p,rfl⟩ := Option.ne_none_iff_exists'.mp nf
  let D := net a B
  let a₀ (g : Face B) : ℤ := if g = some p then 1 else 0
  let v (e : Edge E) := price P.val e - drop D a₀ e
  have nn (e) : 0 ≤ v e := by
    have n := nonneg P.val e
    by_cases es : D.s e = some p
    · have o := out e es
      simp only [v,drop,a₀,es,o,if_true]
      split <;> decide
    · simp only [v,drop,a₀,if_neg es]
      split <;> omega
  have reg : Regular v 1 := (priced P.property).sub (conserving G _)
  obtain ⟨R,hr,eq⟩ := realize nn reg
  refine ⟨⟨R,hr⟩,⟨?_,p,?_⟩,fun g => u g - a₀ g,⟨by simp [a₀,h.1],?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (incident a (some p)).card by
      rw [three_right G _ nf];decide)
    obtain ⟨e,_,es⟩ := (mem_filter.mp hi).2
    have et : D.t e ≠ some p := fun et => different a e (B := B) (es ▸ nf)
      (es.trans et.symm)
    intro bad
    have k : price P.val e = price R e := congrArg (fun X : Drawing E => price X.val e) bad
    have r : price P.val e - ((if D.s e = some p then 1 else 0) -
        (if D.t e = some p then 1 else 0)) = price R e := eq e
    rw [if_pos es,if_neg et] at r
    omega
  · intro i hi
    let e := chosen P.property i
    have hp : price P.val e = 1 := if_pos rfl
    have t : price R e = 0 := if_neg hi
    have es : D.s e = some p := by
      by_contra ne
      have y := eq e
      simp only [v,drop,a₀,hp,t,if_neg ne] at y
      split at y <;> omega
    have ep := (face_eq _ p).mp es
    rw [← ep]
    exact start_tri (a.near _ _ (P.property i))
  · intro e
    have d : u (D.s e) - u (D.t e) = price P.val e - price Q.val e := h.2 e
    change (u (D.s e) - a₀ (D.s e)) - (u (D.t e) - a₀ (D.t e)) = price R e - price Q.val e
    rw [← eq]
    unfold v drop
    omega
  · apply sum_lt_sum
    · intro g _
      dsimp only
      unfold a₀
      by_cases eg : g = some p
      · rw [eg,if_pos rfl];omega
      · rw [if_neg eg,sub_zero]
    · exact ⟨some p,mem_univ _,by simp only [a₀,if_true];omega⟩

theorem connected (G : Solid a B) (P Q : Drawing E) : EqvGen (FaceStep a) P Q := by
  suffices step : ∀ n : ℕ, ∀ P Q : Drawing E, ∀ u : Face B → ℤ,
      Difference a P Q u → volume u = n → EqvGen (FaceStep a) P Q by
    obtain ⟨w,hw,eq⟩ := integrate G
      (show Regular (fun e => price P.val e - price Q.val e) 0 from
        (priced P.property).sub (priced Q.property))
    exact step _ P Q w ⟨hw,eq⟩ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have side (X Y : Drawing E) (u : Face B → ℤ) (h : Difference a X Y u)
        (ne : volume u = n) (pos : ∃ f, 0 < u f) : EqvGen (FaceStep a) X Y := by
      obtain ⟨Z,xz,w,g,l⟩ := descend G h pos
      exact .trans _ _ _ (.rel _ _ xz) (ih _ (l.trans_eq ne) Z Y w g rfl)
    intro X Y u h e
    by_cases pos : ∃ f, 0 < u f
    · exact side X Y u h e pos
    by_cases neg : ∃ f, u f < 0
    · have diff : Difference a Y X (-u) := by
        refine ⟨by simp [h.1],fun e => ?_⟩
        have k := h.2 e
        simp only [drop,Pi.neg_apply] at k ⊢
        omega
      obtain ⟨f,hf⟩ := neg
      exact .symm _ _ (side Y X (-u) diff (by simpa [volume] using e)
        ⟨f,by simp [hf]⟩)
    push Not at pos neg
    have z (f) : u f = 0 := le_antisymm (pos f) (neg f)
    have xy : X = Y := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have h' := h.2 (chosen X.property i)
      have p : price X.val (chosen X.property i) = 1 := if_pos rfl
      rw [drop,z,z,p] at h'
      exact (forces (show 0 < price Y.val (chosen X.property i) by omega)).symm
    subst Y
    exact .refl _

assert_kernel_only crest
assert_kernel_only descend
assert_kernel_only connected
end
end TetraStereo.Clar.Hex
