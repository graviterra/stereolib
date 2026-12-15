import TetraStereo.Combinatorics.UniversalPathTranscriptPlan

/-!
# Exact number of distance tables and optimal query count

The independent signs are considered up to a single common reversal.
An adaptive transcript need only identify its actual input. Even this
weaker requirement forces k−1 readings on each input, attained by a star.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
open Plane.Frame
noncomputable section
open Classical

variable {I : Type} {S : Set I} {E : I → I → Prop} (x : I → ℝ)

theorem parity_add (b c : S → Bool) (i j : I) :
    parity S (fun z => b z ^^ c z) i j = (parity S b i j ^^ parity S c i j) := by
  have exchange (p q r s : Bool) :
      ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by decide +revert
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [parity,dif_pos hi,dif_pos hj,exchange (b ⟨i,hi⟩) (c ⟨i,hi⟩)]
    simp [parity,hj]
  simp [parity,hi]

theorem same_iff (s : S) (b c : S → Bool) :
    reading x S b = reading x S c ↔ ∀ i : S, (b i ^^ c i) = (b s ^^ c s) := by
  have law (p q r t : Bool) : ((p ^^ r) = (q ^^ t)) ↔ (p ^^ q) = (r ^^ t) :=
    by decide +revert
  constructor
  · intro h i
    have agree := (reading_iff x S b c i.val s.val).mp (congrFun (congrFun h i.val) s.val)
    simpa only [parity,dif_pos i.property,dif_pos s.property,law (b i) (c i)] using agree
  intro h
  funext i j
  rw [reading_iff]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simpa only [parity,dif_pos hi,dif_pos hj,law (b ⟨i,hi⟩) (c ⟨i,hi⟩)] using
        ((h ⟨i,hi⟩).trans (h ⟨j,hj⟩).symm)
    simp [parity,hj]
  simp [parity,hi]

def split (s : S) : (S → Bool) ≃ Set.range (reading x S) × Bool :=
  Equiv.ofBijective (fun b => (⟨_,b,rfl⟩,b s)) (by
    constructor
    · intro b c e
      obtain ⟨a,k⟩ := Prod.mk.inj e
      funext i
      have d := (same_iff x s b c).mp (congrArg Subtype.val a) i
      simpa [k] using d
    rintro ⟨⟨_,b,rfl⟩,v⟩
    refine ⟨fun i => b i ^^ b s ^^ v,Prod.ext (Subtype.ext ?_) ?_⟩
    · apply (same_iff x s _ b).mpr
      intro i
      have law (p q r : Bool) : (((p ^^ q) ^^ r) ^^ p) = (((q ^^ q) ^^ r) ^^ q) :=
        by decide +revert
      exact law (b i) (b s) v
    simp)

variable [Finite I]

theorem count (hx : Function.Injective x) (P : Plan S E) (silent : Independent S E) (s : S) :
    Nat.card (Fits x S E) = 2 ^ (Nat.card S - 1) := by
  rw [representation hx P silent]
  have e := Nat.card_congr (split x s)
  rw [Nat.card_fun,Nat.card_prod,show Nat.card Bool = 2 by simp] at e
  letI : Nonempty S := ⟨s⟩
  have pos : 0 < Nat.card S := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [← e,← pow_succ,Nat.sub_add_cancel pos]

theorem lower (s : S) (P : Policy I)
    (ok : Correct (Set.range (reading x S)) P) (T : I → I → ℝ) (hT : T ∈ Set.range (reading x S)) :
    Nat.card S - 1 ≤ (Policy.trace T P).length := by
  obtain ⟨a,rfl⟩ := hT
  let es := Policy.trace (reading x S a) P
  let code (b : S → Bool) := ((fun k : Fin es.length =>
    parity S b (es.get k).1 (es.get k).2),b s)
  have inj : Function.Injective code := by
    intro b c e
    obtain ⟨same,ref⟩ := Prod.mk.inj e
    let d := fun i => a i ^^ (b i ^^ c i)
    have hit := Policy.agree (reading x S a) (reading x S d) P (by
      intro p hp
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show p ∈ es from hp)
      rw [reading_iff]
      simp only [d,parity_add]
      have e : parity S b (es.get k).1 (es.get k).2 = parity S c (es.get k).1 (es.get k).2 :=
        congrFun same k
      rw [e]
      simp)
    rw [ok _ ⟨d,rfl⟩,ok _ ⟨a,rfl⟩] at hit
    funext i
    have key := (same_iff x s d a).mp hit i
    unfold d at key
    rw [ref] at key
    have law2 (u v w p q : Bool) : ((u ^^ (v ^^ w)) ^^ u) = ((p ^^ (q ^^ q)) ^^ p) → v = w :=
      by decide +revert
    exact law2 (a i) (b i) (c i) (a s) (c s) key
  have bound := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp,
    ← pow_succ] at bound
  have le : Nat.card S ≤ es.length + 1 :=
    (pow_le_pow_iff_right₀ (show (1:ℕ) < 2 by decide)).mp bound
  change _ ≤ es.length
  omega

private theorem listing {J K : Type} [Finite J] (pair : J → K) :
    ∃ es : List K, es.length = Nat.card J ∧ ∀ j, pair j ∈ es := by
  let k := Finite.equivFin J
  refine ⟨(List.finRange (Nat.card J)).map (fun i => pair (k.symm i)),by simp,?_⟩
  intro j
  exact List.mem_map.mpr ⟨k j,List.mem_finRange _,by simp⟩

omit [Finite I] in
private theorem ranged {W : Type} (f : W → I → I → ℝ) (es : List (I × I))
    (sep : ∀ a b, (∀ i j, (i,j) ∈ es → f b i j = f a i j) → f b = f a) :
    ∃ P, Correct (Set.range f) P ∧ ∀ T, Policy.trace T P = es := by
  apply (fixed_iff _ _).mpr
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ agree
  exact sep a b (fun i j h => agree (i,j) h)

omit [Finite I] in
private theorem separation (s : S) (es : List (I × I))
    (mem : ∀ i : S, i ≠ s → (i.val,s.val) ∈ es) :
    ∃ P, Correct (Set.range (reading x S)) P ∧ ∀ T, Policy.trace T P = es := by
  refine ranged (reading x S) es ?_
  intro a b agree
  apply (same_iff x s b a).mpr
  intro i
  by_cases e : i = s
  · rw [e]
  have h := (reading_iff x S b a i.val s.val).mp (agree i.val s.val (mem i e))
  simp only [parity,dif_pos i.property,dif_pos s.property] at h
  have law (p q r t : Bool) : ((p ^^ r) = (q ^^ t)) → (p ^^ q) = (r ^^ t) :=
    by decide +revert
  exact law (b i) (a i) (b s) (a s) h

private theorem one_less {J : Type} [Finite J] (s : J) :
    Nat.card {j : J // j ≠ s} = Nat.card J - 1 := by
  have h := Nat.card_congr (Equiv.optionSubtypeNe s)
  rw [Finite.card_option] at h
  omega

theorem upper (s : S) :
    ∃ es : List (I × I), es.length = Nat.card S - 1 ∧
      ∃ P, Correct (Set.range (reading x S)) P ∧ ∀ T, Policy.trace T P = es := by
  let J := {j : S // j ≠ s}
  let pair (j : J) := (j.val.val,s.val)
  obtain ⟨es,len,mem⟩ := listing pair
  exact ⟨es,len.trans (one_less s),separation x s es (fun i e => mem ⟨i,e⟩)⟩

theorem complexity (hx : Function.Injective x) (P : Plan S E) (silent : Independent S E) (s : S) :
    (∀ Q, Correct (Fits x S E) Q → ∀ T ∈ Fits x S E,
      Nat.card S - 1 ≤ (Policy.trace T Q).length) ∧
    ∃ es : List (I × I), es.length = Nat.card S - 1 ∧
      ∃ Q, Correct (Fits x S E) Q ∧ ∀ T, Policy.trace T Q = es := by
  rw [representation hx P silent]
  exact ⟨lower x s,upper x s⟩

assert_kernel_only parity_add
assert_kernel_only same_iff
assert_kernel_only count
assert_kernel_only lower
assert_kernel_only upper
assert_kernel_only complexity
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
