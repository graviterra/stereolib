import TetraStereo.Combinatorics.UniversalPathReachTransfer
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite ambiguity of radius-three distance readings

Count completed tables. No injectivity or genericity promise is made
about the competing real placements. Only the reference tetrahedra
selected in the input placement have to be solid. Count a site only
when its tip is nonflat and the two tips have no three-hop reading.
Other dependencies can still rule out simultaneous choices of bits.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip Atlas.Height
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q w : I → V} {v : ℕ → I}
  {n : ℕ} {r : ℕ → Finset ℕ} {f : ℕ → Brace}

def ThirdTables (E : I → I → Prop) (p : I → V) :=
  {D : I → I → ℝ // ∃ q, Reads3 E p q ∧ table q = D}

abbrev Active (E : I → I → Prop) (p : I → V) (v : ℕ → I) (n : ℕ) (f : ℕ → Brace) :=
  {j : ↥(comparisonSites n) // ¬Near E 3 (v j.val) (v (f j.val).d) ∧ tip p v (f j.val) j.val ≠ 0}

def word (E : I → I → Prop) (p : I → V) (v : ℕ → I) (n : ℕ) (f : ℕ → Brace)
    (q : I → V) (j : Active E p v n f) :=
  handBit q v (f j.val.val) j.val.val

theorem active_bound :
    Nat.card (Active E p v n f) ≤ n-4 := by
  have inj : Function.Injective (fun x : Active E p v n f => x.val) := Subtype.val_injective
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [comparisonSites]

theorem word_unique (lists : Lists v n) (plan : Plan3 n r f)
    (near : ReadPlan (Near E 3) v n r) (support : LocalComparisons E v n f)
    (ref : References p v n f) (hq : Reads3 E p q) (hw : Reads3 E p w)
    (eq : word E p v n f q = word E p v n f w) : table q = table w := by
  apply sparse_three lists plan (references_transfer hq support ref)
  · intro i hi j hj
    have link := near i hi j hj
    exact Eq.trans (Eq.symm (hq _ _ link)) (hw _ _ link)
  intro i hi big
  have localBrace := support i hi big
  by_cases read : Near E 3 (v i) (v (f i).d)
  · exact (near_bit hq localBrace read).symm.trans (near_bit hw localBrace read)
  by_cases flat : tip p v (f i) i = 0
  · exact (flat_bit hq localBrace flat).trans (flat_bit hw localBrace flat).symm
  exact congrFun eq ⟨⟨i,Finset.mem_Ico.mpr ⟨big,hi⟩⟩,read,flat⟩

def encode (v : ℕ → I) (n : ℕ) (f : ℕ → Brace) (D : ThirdTables E p) :=
  word E p v n f D.property.choose

theorem encode_injective (lists : Lists v n) (plan : Plan3 n r f)
    (near : ReadPlan (Near E 3) v n r) (support : LocalComparisons E v n f)
    (ref : References p v n f) :
    Function.Injective (fun D : ThirdTables E p => encode v n f D) := by
  intro D F eq
  apply Subtype.ext
  rw [← D.property.choose_spec.2,← F.property.choose_spec.2]
  exact word_unique lists plan near support ref D.property.choose_spec.1 F.property.choose_spec.1 eq

theorem third_bound (lists : Lists v n) (plan : Plan3 n r f)
    (near : ReadPlan (Near E 3) v n r) (support : LocalComparisons E v n f)
    (ref : References p v n f) :
    Finite (ThirdTables E p) ∧
      Nat.card (ThirdTables E p) ≤ 2 ^ Nat.card (Active E p v n f) ∧
      2 ^ Nat.card (Active E p v n f) ≤ (2:ℕ) ^ (n-4) := by
  have inj := encode_injective lists plan near support ref
  refine ⟨Finite.of_injective _ inj,?_,Nat.pow_le_pow_right (by decide) active_bound⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

theorem connected_bound (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (lists : Lists v n) (uniq : Unique v n)
    (free : ∀ a b c d, Distinct4 a b c d → Solid p a b c d) :
    Finite (ThirdTables E p) ∧ Nat.card (ThirdTables E p) ≤ 2 ^ (n-4) := by
  obtain ⟨s,g,plan,near,comp⟩ := signed_plan sym ord
  obtain ⟨fin,bound,lim⟩ := third_bound lists plan near comp (refs_of_free free uniq plan)
  exact ⟨fin,bound.trans lim⟩

assert_kernel_only active_bound
assert_kernel_only word_unique
assert_kernel_only encode_injective
assert_kernel_only third_bound
assert_kernel_only connected_bound
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
