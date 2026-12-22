import TetraStereo.Gaussian.ScalarRows

/-!
# Graviterra — metric estimates for varying a finite observation

The only geometric hypotheses are those used in the projection and
graph rank theorems. In particular modularity and uniform continuity of
the projected test ranks follow from those hypotheses.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P Q R : Set (I → V)} {n : ℕ}
  (T : Ranks H) [Fintype I] [Fintype J]

def rect (P : Set (I → V)) (Q : Set (J → V)) : Set (I ⊕ J → V) :=
  {w | w ∘ Sum.inl ∈ P ∧ w ∘ Sum.inr ∈ Q}

lemma rect_has {B : Set (J → V)} (hp : H.alg.has P) (hb : H.alg.has B) :
    H.alg.has (rect P B) :=
  H.alg.cap (H.alg.pull Sum.inl hp) (H.alg.pull Sum.inr hb)

theorem rect_d {B : Set (J → V)} (hp : H.alg.has P) (hb : H.alg.has B) :
    S.G.d (rect P B) = S.G.d P + S.G.d B := by
  have l : left (rect P B) = P := by
    ext u
    exact ⟨fun ⟨v,h,e⟩ => e ▸ h.1, fun h => ⟨Sum.elim u 0,⟨h,H.zero hb⟩,rfl⟩⟩
  have k : kernel (rect P B) = B := by
    ext v
    exact ⟨fun h => h.2,fun h => ⟨H.zero hp,h⟩⟩
  rw [S.G.nullity (H.label (rect_has hp hb)),l,k]

def addMap : (I ⊕ I → V) →+ (I → V) := select Sum.inl + select Sum.inr

omit [Fintype I] in
lemma add_eq (P Q : Set (I → V)) :
    addMap '' rect P Q = plus P Q := by
  ext w
  exact ⟨fun ⟨z,hz,e⟩ => ⟨_,hz.1,_,hz.2,e⟩,fun ⟨u,hu,v,hv,e⟩ => ⟨Sum.elim u v,⟨hu,hv⟩,e⟩⟩

include T

theorem modular (hp : H.alg.has P) (hq : H.alg.has Q) :
    S.G.d (plus P Q) + S.G.d (P ∩ Q) = S.G.d P + S.G.d Q := by
  have hg : H.alg.has (plot (addMap (I := I))) := by
    have hh := equal_sum T (fun i : I => Sum.inl (.inl i) : I → (I ⊕ I) ⊕ I)
      (fun i => .inl (.inr i)) Sum.inr
    convert hh using 1
    ext u
    exact eq_comm
  have hold := rect_has hp hq
  let K := part (addMap (V := V) (I := I)) (rect P Q)
  have l : left K = P ∩ Q := by
    ext u
    constructor
    · rintro ⟨w,hw,rfl⟩
      have he : w ∘ Sum.inl + w ∘ Sum.inr = 0 := hw.2
      have hu := H.diff hq (H.zero hq) hw.1.2
      rw [zero_sub,← eq_neg_of_add_eq_zero_left he] at hu
      exact ⟨hw.1.1,hu⟩
    intro hu
    have hneg := H.diff hq (H.zero hq) hu.2
    rw [zero_sub] at hneg
    exact ⟨Sum.elim u (-u),⟨⟨hu.1,hneg⟩,add_neg_cancel u⟩,rfl⟩
  have k : kernel K = {0} := by
    ext v
    constructor
    · intro hv
      have he : (0 : I → V) + v = 0 := hv.2
      exact (zero_add v).symm.trans he
    intro hv
    have he : v = 0 := hv
    rw [he]
    exact ⟨⟨H.zero hp,H.zero hq⟩,zero_add _⟩
  have eq : S.G.d K = S.G.d (P ∩ Q) := by
    rw [S.G.nullity (H.label (part_has hg hold)),l,k,T.empty,add_zero]
  have e := nullity T hg hold
  rw [rect_d hp hq,add_eq,eq] at e
  exact e.symm

theorem intersect_loss (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    S.G.d (P ∩ R) - S.G.d (Q ∩ R) ≤ S.G.d P - S.G.d (P ∩ Q) := by
  have h := modular T (H.alg.cap hp hr) (H.alg.cap hp hq)
  have hu := mono T (plus_has T (H.alg.cap hp hr) (H.alg.cap hp hq)) hp (by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp hx.1 (H.diff hp (H.zero hp) hy.1))
  have hi := mono T (H.alg.cap (H.alg.cap hp hr) (H.alg.cap hp hq)) (H.alg.cap hq hr)
    (fun _ e => ⟨e.2.2,e.1.2⟩)
  linarith only [h,hu,hi]

omit T [Fintype I] in
def dist (S : Space V κ) (P Q : Set (I → V)) :=
  S.G.d P + S.G.d Q - 2 * S.G.d (P ∩ Q)

theorem projected_difference {B : (I → V) → (J → V)}
    (hb : H.alg.has (plot B)) (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    S.G.d (B '' (P ∩ R)) - S.G.d (B '' (Q ∩ R)) ≤ dist S P Q := by
  have a := nullity T hb (H.alg.cap hp hr)
  have b := nullity T hb (H.alg.cap hq hr)
  have e (A : Set (I → V)) : part B (A ∩ R) = A ∩ part B R := by
    ext u
    exact and_assoc
  rw [e] at a b
  have d := intersect_loss T hq hp (part_has hb hr)
  rw [inter_comm Q P] at d
  unfold dist
  linarith only [a,b,d,intersect_loss T hp hq hr]

theorem lipschitz {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) {A B : Set (Sorts Unit n → V)}
    (ha : H.alg.has A) (hb : H.alg.has B) :
    |value S A X Y - value S B X Y| ≤ dist S A B := by
  let i : Unit → Sorts Unit n := Sum.inl
  have hi := select_has H.alg i
  have hr := H.alg.cap (H.alg.test (I := Unit) (n := n) hx false) (H.alg.test hy true)
  have l := projected_difference T hi ha hb hr
  have r := projected_difference T hi hb ha hr
  have he : dist S B A = dist S A B := by unfold dist; rw [inter_comm B A,add_comm]
  rw [he] at r
  unfold value
  rw [← T.one (H.alg.observe ha hx hy),← T.one (H.alg.observe hb hx hy),first_out,first_out]
  exact abs_sub_le_iff.mpr ⟨l,r⟩

#print axioms modular
#print axioms intersect_loss
#print axioms lipschitz

end Graviterra.ScalarTable
end
