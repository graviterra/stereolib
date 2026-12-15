import TetraStereo.Combinatorics.UniversalPackingQuery

/-!
# Local elimination with shared coordinates

Eliminate only the Cartesian copies of the referenced bridges. The copies
can be chosen independently in each local test. Whenever the same tag has
a realization, all the copies are forced to agree.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}

def shadows (xs : List B) : List (Name J B) :=
  (coordinates xs).map Sum.inr

theorem mem_shadows (xs : List B) (b : B) (i : Fin 3) :
    (Sum.inr (b,i) : Name J B) ∈ shadows xs ↔ b ∈ xs := by
  simp [shadows,coordinates,List.mem_finRange]

theorem Query.width (q : Query J B) : (shadows (J:=J) q.refs).length ≤ 12 := by
  have len : (coordinates q.refs).length = q.refs.length * 3 :=
    (List.length_product q.refs (List.finRange 3)).trans (by rw [List.length_finRange])
  rw [shadows,List.length_map,len]
  exact Nat.mul_le_mul_right 3 q.size

variable [DecidableEq J] [DecidableEq B] (r : B → Arms J)

def innerTest (q : Query J B) := (Formula.all q.refs (row r)).and q.test
def localTest (q : Query J B) := project (shadows q.refs) (innerTest r q)

theorem localTest_iff (q : Query J B) (ρ : Name J B → ℝ) :
    (localTest r q).Holds ρ ↔
      ∃ p : Site J B → V, (∀ i, p (.inl i) = anchor ρ i) ∧
      (∀ x ∈ q.refs, (r x).Read (anchor ρ) (tag ρ x) (p (.inr x))) ∧ q.Holds p := by
  simp only [localTest,project_iff,innerTest,Formula.Holds,Formula.holds_all,row_iff,
    Query.test_iff]
  constructor
  · rintro ⟨σ,g,h,k⟩
    have a : anchor σ = anchor ρ := by
      funext j
      ext i
      exact g (.inl (.inl (j,i))) (by simp [shadows])
    have b : tag σ = tag ρ := by
      funext x
      exact g (.inl (.inr x)) (by simp [shadows])
    rw [a,b] at h
    exact ⟨loc σ,congrFun a,h,k⟩
  rintro ⟨p,a,b,c⟩
  let σ : Name J B → ℝ := Sum.elim (fun y => ρ (.inl y))
    (fun z => if z.1 ∈ q.refs then p (.inr z.1) z.2 else ρ (.inr z))
  have e (x : B) (h : x ∈ q.refs) : loc σ (.inr x) = p (.inr x) := by
    ext i
    exact if_pos h
  refine ⟨σ,?_,fun x h => ?_, (Query.locality (q:=q) (p:=loc σ) (r:=p) ?_).mpr c⟩
  · rintro (i|⟨x,i⟩) h
    · rfl
    exact if_neg (mt (mem_shadows (J:=J) _ _ _).mpr h)
  · rw [e x h]
    exact b x h
  · rintro (i|x) h
    · exact (a i).symm
    exact e x ((q.mem x).mpr h)

def Reads (ρ : Name J B → ℝ) (p : Site J B → V) : Prop :=
  (∀ i, p (.inl i) = anchor ρ i) ∧ ∀ x, (r x).Read (anchor ρ) (tag ρ x) (p (.inr x))

omit [DecidableEq J] [DecidableEq B] in
theorem Reads.unique {ρ : Name J B → ℝ} {p p' : Site J B → V}
    (h : Reads r ρ p) (g : Reads r ρ p') : p = p' := by
  funext i
  cases i with
  | inl j => exact (h.1 j).trans (g.1 j).symm
  | inr x => exact Arms.unique (h.2 x) (g.2 x)

theorem Reads.test {ρ : Name J B → ℝ} {p : Site J B → V}
    (h : Reads r ρ p) (q : Query J B) : (localTest r q).Holds ρ ↔ q.Holds p := by
  rw [localTest_iff]
  refine ⟨?_,fun hq => ⟨p,h.1,fun x _ => h.2 x,hq⟩⟩
  rintro ⟨p',a,b,c⟩
  apply (Query.locality (q:=q) (p:=p') (r:=p) ?_).mp c
  rintro (i|x) g
  · exact (a i).trans (h.1 i).symm
  exact Arms.unique (b x ((q.mem x).mpr g)) (h.2 x)

assert_kernel_only Query.width
assert_kernel_only localTest_iff
assert_kernel_only Reads.unique
assert_kernel_only Reads.test
end TetraStereo.Combinatorics.Universal.Packing
