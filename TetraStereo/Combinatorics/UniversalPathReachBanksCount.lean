import TetraStereo.Combinatorics.UniversalPathReachBanksShift

/-!
# Finite table ambiguity from two-neighbor centers

One four-step reading per unresolved center separates all remaining
tables. The signs need not be independent, and a reading elsewhere
may reveal more than one of them at once. The count is an upper bound.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip HexagonCage Atlas.Height
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q w : I → V}
  {b : I} {core : Set I}

def Two (E : I → I → Prop) (b : I) :=
  ∃ a c, a ≠ c ∧ ∀ z, E b z ↔ z = a ∨ z = c

theorem Port.two (t : Port E p b) : Two E b := by
  refine ⟨t.a,t.c,?_,fun z => ⟨t.only z,?_⟩⟩
  · intro eq
    apply t.high
    simp [vol,volumeAt,eq,det]
  rintro (rfl | rfl)
  · exact t.first
  exact t.last

theorem Port.four (sym : ∀ x y, E x y → E y x) (t : Port E p b) :
    Near E 4 t.x t.y := by
  let v : ℕ → I
    | 0 => t.x
    | 1 => t.a
    | 2 => b
    | 3 => t.c
    | _ => t.y
  have lx : E t.a t.x := by
    rcases t.left with eq | edge
    · exfalso
      apply t.high
      simp [vol,volumeAt,eq,det]
    exact edge
  have ry : E t.c t.y := by
    rcases t.right with eq | edge
    · exfalso
      apply t.far
      simp [vol,volumeAt,eq,det]
      ring
    exact edge
  refine ⟨4,le_rfl,v,?_,.inl ⟨rfl,rfl⟩⟩
  intro i hi
  interval_cases i
  · exact sym _ _ lx
  · exact sym _ _ t.first
  · exact t.last
  exact ry

theorem Port.bit_of_same (t : Port E p b) (sym : ∀ x y, E x y → E y x)
    (read : Reads3 E q w) (hit : Same q w t.x t.y) : t.bit q = t.bit w := by
  let A : Four I := ⟨t.a,b,t.c,t.x⟩
  let B : Four I := ⟨t.a,b,t.c,t.y⟩
  have old : ∀ i ∈ A.sites, ∀ j ∈ B.sites, Exact q (table q) i j := fun _ _ _ _ => rfl
  have new : ∀ i ∈ A.sites, ∀ j ∈ B.sites, Exact w (table q) i j := by
    intro i hi j hj
    have left : i ∈ [t.a,b,t.c] ∨ i = t.x := by simpa [A,Four.sites,or_assoc] using hi
    have right : j ∈ [t.a,b,t.c] ∨ j = t.y := by simpa [B,Four.sites,or_assoc] using hj
    rcases left with h | rfl <;> rcases right with g | rfl
    · exact star_pair sym read (.inl rfl) i (t.middle i h) j (t.middle j g)
    · exact star_pair sym read (.inr t.last) _ (t.middle _ h) _ t.right
    · exact star_pair sym read (.inr (sym _ _ t.first)) _ t.left _ (t.middle _ g)
    exact hit
  have eq := (mixed_exact A B old).symm.trans (mixed_exact A B new)
  change decide (0 < A.vol q * B.vol q) = decide (0 < A.vol w * B.vol w)
  simp only [eq]

theorem hinge_iff (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core)
    (hq : Reads3 E p q) (hw : Reads3 E p w) :
    table q = table w ↔ hingeBits E p core q = hingeBits E p core w := by
  refine ⟨fun eq => ?_,hinge_table sym dom conn ready hq hw⟩
  funext j
  exact (chosen j).bit_of_same sym (reads_between hq hw) (congrFun (congrFun eq _) _)

theorem hinge_measure (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core)
    (hq : Reads3 E p q) (hw : Reads3 E p w) :
    table q = table w ↔ ∀ j : Hinge E p core, Same q w (chosen j).x (chosen j).y := by
  refine ⟨fun eq _ => congrFun (congrFun eq _) _,fun same => ?_⟩
  exact hinge_table sym dom conn ready hq hw (funext fun j =>
    (chosen j).bit_of_same sym (reads_between hq hw) (same j))

def bankCode (core : Set I) (D : ThirdTables E p) :=
  hingeBits E p core D.property.choose

theorem bank_injective (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core) :
    Function.Injective (fun D : ThirdTables E p => bankCode core D) := by
  intro D F eq
  apply Subtype.ext
  rw [← D.property.choose_spec.2,← F.property.choose_spec.2]
  exact hinge_table sym dom conn ready D.property.choose_spec.1 F.property.choose_spec.1 eq

theorem hinge_degree [Finite I] :
    Nat.card (Hinge E p core) ≤ Nat.card {b // b ∈ core ∧ Two E b} := by
  let g : Hinge E p core → {b // b ∈ core ∧ Two E b} :=
    fun j => ⟨j.val,j.property.1,(chosen j).two⟩
  apply Nat.card_le_card_of_injective g
  intro a b h
  have eq := congrArg (fun t : {b // b ∈ core ∧ Two E b} => t.val) h
  exact Subtype.ext eq

theorem hinge_bound [Finite I] (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core) :
    Finite (ThirdTables E p) ∧ Nat.card (ThirdTables E p) ≤ 2 ^ Nat.card (Hinge E p core) := by
  have inj := bank_injective sym dom conn ready
  refine ⟨Finite.of_injective _ inj,?_⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

theorem hingeless (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core)
    (none : IsEmpty (Hinge E p core)) : Subsingleton (ThirdTables E p) := by
  constructor
  intro D F
  apply bank_injective sym dom conn ready
  exact funext fun j => (none.false j).elim

assert_kernel_only Port.two
assert_kernel_only Port.four
assert_kernel_only Port.bit_of_same
assert_kernel_only hinge_iff
assert_kernel_only hinge_measure
assert_kernel_only bank_injective
assert_kernel_only hinge_degree
assert_kernel_only hinge_bound
assert_kernel_only hingeless
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
