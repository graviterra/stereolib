import TetraStereo.Combinatorics.UniversalMolClarSupportProducts

/-! # A computational word isolating each matching

For arbitrary 2-degenerate graphs the deletion order constructs one
actual binary probe per drawing. The stronger pair of probes differing
only on a prescribed edge is a separate property of honeycomb charts.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} {E : V → V → Prop} {S : Finset V}
  {p : V → V} {x : Spin V} {i a : V}

theorem choose_bit (bound : (neighbours E S i).card ≤ 2) (h : a ∈ neighbours E S i)
    (x : Spin V) : ∃ u : Bool, ∀ j ∈ neighbours E S i, j ≠ a → u = x j := by
  by_cases alt : ∃ j ∈ neighbours E S i, j ≠ a
  · obtain ⟨b,m,n⟩ := alt
    refine ⟨x b,fun j hj ne => congrArg x ?_⟩
    exact ((few bound h m n.symm j hj).resolve_left ne).symm
  exact ⟨false,fun j m ne => (alt ⟨j,m,ne⟩).elim⟩

variable [DecidableEq V]

theorem Fits.rest (hp : Covers E S p) (hi : i ∈ S) (e : p i = a)
    {u : Bool} (h : Fits S p (assign i a x u)) : Fits (cut S i a) p x := by
  intro j hj
  obtain ⟨ja,ji,js⟩ := mem_cut.mp hj
  obtain ⟨pa,pi,_⟩ := mem_cut.mp (hp.delete hi e j hj).1
  have k := h j js
  rwa [assign_away ji ja,assign_away pi pa] at k

theorem Fits.extend (hp : Covers E S p) (hi : i ∈ S) (e : p i = a)
    (h : Fits (cut S i a) p x) (u : Bool) : Fits S p (assign i a x u) := by
  subst a
  obtain ⟨_,l,t⟩ := hp i hi
  intro j hj
  by_cases ji : j = i
  · subst j
    rw [assign_first,assign_second l.1]
    cases u <;> decide
  by_cases ja : j = p i
  · subst j
    rw [t,assign_second l.1,assign_first]
    cases u <;> decide
  have m := mem_cut.mpr ⟨ja,ji,hj⟩
  obtain ⟨pa,pi,_⟩ := mem_cut.mp (hp.delete hi rfl j m).1
  rw [assign_away ji ja,assign_away pi pa]
  exact h j m

theorem forced (hp : Covers E S p) (hi : i ∈ S) {u : Bool}
    (choice : ∀ j ∈ neighbours E S i, j ≠ a → u = x j)
    (h : Fits S p (assign i a x u)) : p i = a := by
  by_contra n
  obtain ⟨m,l,_⟩ := hp i hi
  apply h _ hi
  rw [assign_first,assign_away l.1.symm n]
  exact choice _ (mem_neighbours.mpr ⟨m,l⟩) n

theorem isolate (d : TwoDegenerate E) (hp : Covers E S p) :
    ∃ x, Fits S p x ∧ ∀ q, Covers E S q → Fits S q x → ∀ j ∈ S, q j = p j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases m : S.Nonempty
    · obtain ⟨i,hi,le⟩ := d S m
      obtain ⟨ma,l,t⟩ := hp i hi
      obtain ⟨x,hx,uniq⟩ := ih _ (cut_lt hi _) (hp.delete hi rfl)
      obtain ⟨u,choose⟩ := choose_bit le (mem_neighbours.mpr ⟨ma,l⟩) x
      refine ⟨assign i (p i) x u,hx.extend hp hi rfl _,?_⟩
      intro q hq h j hj
      have k := forced hq hi choose h
      by_cases ji : j = i
      · rwa [ji]
      by_cases ja : j = p i
      · have e := (hq i hi).2.2
        rw [k] at e
        rw [ja,e,t]
      exact uniq q (hq.delete hi k) (h.rest hq hi k) _ (mem_cut.mpr ⟨ja,ji,hj⟩)
    · rw [not_nonempty_iff_eq_empty.mp m]
      exact ⟨fun _ => false,by simp [Fits]⟩

variable [Fintype V]

abbrev MatchingOn (E : V → V → Prop) := {p : V → V // Covers E univ p}

theorem unique_word (d : TwoDegenerate E) (P : MatchingOn E) :
    ∃ x : Spin V, ∀ Q : MatchingOn E, Fits univ Q.val x ↔ Q = P := by
  obtain ⟨x,h,e⟩ := isolate d P.property
  refine ⟨x,fun Q => ⟨fun hx => Subtype.ext (funext fun i =>
    e _ Q.property hx i (mem_univ _)),?_⟩⟩
  rintro rfl
  exact h

theorem independent (d : TwoDegenerate E) (u : MatchingOn E → Spin V → ℂ)
    (h : ∀ P x, u P x ≠ 0 ↔ Fits univ P.val x) :
    LinearIndependent ℂ u := by
  apply Fintype.linearIndependent_iff.mpr
  intro a z P
  obtain ⟨x,e⟩ := unique_word d P
  have k := congrFun z x
  rw [sum_apply,sum_eq_single_of_mem P (mem_univ _),Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at k
  · exact (mul_eq_zero.mp k).resolve_right ((h P x).mpr ((e P).mpr rfl))
  · intro Q _ n
    have t : u Q x = 0 := by
      by_contra q
      exact n ((e Q).mp ((h Q x).mp q))
    simp [t]

assert_kernel_only isolate
assert_kernel_only independent
end
end TetraStereo.Clar.Support
