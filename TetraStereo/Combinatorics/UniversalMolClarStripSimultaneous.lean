import TetraStereo.Combinatorics.UniversalMolClarStripEnvelope

/-! # A simultaneous choice of alternating boundaries

The drops of the lower envelopes are supported on disjoint rows.
Their sum can therefore be subtracted from one reference matching.
Every departure from every envelope has price one in the resulting
matching. Subtracting the indicator drop on a single region now
gives its independent switch, with no plane graph theorem required.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Z : Perm I} {A : Finset (Perm I)}
  {a : Chart E} {B : Finset Point} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {S : Fin n → Finset (Face B)} {h : Fin n → Face B → ℤ}

theorem offset (G : Solid a B) (hp : Allowed E P) (u : Face B → ℤ)
    (cap : ∀ e, drop (net a B) u e ≤ price P e) :
    ∃ Q : Perm I, Allowed E Q ∧
      ∀ e, drop (net a B) u e = price P e - price Q e := by
  obtain ⟨Q,hq,eq⟩ := realize (fun e => sub_nonneg.mpr (cap e))
    ((priced hp).sub (conserving G u))
  exact ⟨Q,hq,fun e => by rw [← eq];omega⟩

theorem contour (G : Solid a B) (hp : Allowed E P) (V : Finset (Face B))
    (out : none ∉ V) (live : V.Nonempty)
    (full : ∀ e, Out (net a B) V e → price P e = 1) :
    ∃ Q : Perm I, Allowed E Q ∧
      (∀ e, drop (net a B) (mark V) e = price P e - price Q e) ∧
      (∃ r, Moves P Q r) ∧ ∀ r, Moves P Q r → Out (net a B) V (chosen hp r) := by
  have cap (e) : drop (net a B) (mark V) e ≤ price P e := by
    by_cases l : Out (net a B) V e
    · rw [full e l];simp [mark,drop,l.1,l.2]
    have z := nonneg P e
    unfold Out at l
    simp only [mark,drop]
    split_ifs <;> first | omega | tauto
  obtain ⟨Q,hq,eq⟩ := offset G hp _ cap
  refine ⟨Q,hq,eq,?_,?_⟩
  · obtain ⟨e,s,t⟩ := escape G (· ∈ V) out live
    refine ⟨_,changed e ?_⟩
    have d := eq e
    simp only [drop,mark,if_pos s,if_neg t] at d
    omega
  intro r m
  have d := eq (chosen hp r)
  simp only [drop,mark,price,chosen_R,chosen_L,if_neg (show Q r ≠ P r from m)] at d
  unfold Out
  split_ifs at d <;> first | omega | exact ⟨by assumption,by assumption⟩

variable (C : Cuts E A P U) (G : Solid a B)
    (env : ∀ i, Envelope a A P (U i) (S i) (h i))
include C G env

theorem Cuts.assemble :
    ∃ Z : Perm I, Allowed E Z ∧
      ∀ i e, Out (net a B) (S i) e → price Z e = 1 := by
  let D := net a B
  let u (f) := ∑ i, h i f
  have sum (e) : drop D u e = ∑ i, drop D (h i) e := by
    simp only [drop,u,sum_sub_distrib]
  have single (e) (i) (m : Sum.inr (R e) ∈ U i) : drop D u e = drop D (h i) e := by
    rw [sum,sum_eq_single_of_mem i (mem_univ _)]
    intro j _ ne
    exact (env j).quiet e (fun t => disjoint_left.mp (C.sep j i ne) t m)
  have cap (e) : drop D u e ≤ price P e := by
    by_cases yes : ∃ i, Sum.inr (R e) ∈ U i
    · obtain ⟨i,m⟩ := yes
      rw [single e i m]
      exact (env i).cap e
    rw [sum,sum_eq_zero (fun j _ => (env j).quiet e (fun t => yes ⟨j,t⟩))]
    exact nonneg _ _
  obtain ⟨Z,ok,eq⟩ := offset G (C.allowed _ C.base) u cap
  refine ⟨Z,ok,?_⟩
  intro i e out
  have ne := (single e i ((env i).wall e (.inl out)).1).trans_lt ((env i).strict e out)
  have d : drop D u e = price P e - price Z e := eq e
  have k : 0 < price Z e := by omega
  exact if_pos (forces k)

theorem Cuts.family (cl : ClarNumber E n) :
    ∃ Z q, Family a Z q S := by
  obtain ⟨Z,hz,full⟩ := C.assemble G env
  choose q ok inc active where_out using fun i =>
    contour G hz (S i) (env i).out (env i).live (full i)
  have localize (i r) (m : Moves Z (q i) r) : Sum.inr r ∈ U i :=
    ((env i).wall _ (.inl (where_out i r m))).1
  have W : Switches E Z q := by
    refine ⟨hz,ok,active,?_⟩
    intro i j ne r hi
    exact by_contra fun hj => disjoint_left.mp (C.sep _ _ ne)
      (localize i r hi) (localize j r hj)
  exact ⟨Z,q,W,fun i => ⟨hz,ok i,single G cl W i,(env i).out,inc i⟩⟩

assert_kernel_only Cuts.family
end
end TetraStereo.Clar.Hex.Strip
