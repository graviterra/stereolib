import TetraStereo.Combinatorics.UniversalMolValenceDomain

/-!
# A shared edge allocation, with pruning at both ends

At every site the target degree must be between the current degree and
the degree obtained by promoting every available edge. Both tests are
necessary, even in fused rings. The final list retains every compatible
selection, as later measurements can distinguish them.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

namespace Lewis
variable (r : Profile) (m : RawMolecule)

def viable (pre rem : List RawBond) : Bool :=
  (List.finRange m.atomCount).all fun i =>
    let k := need r m i
    let n := degree pre i
    decide (n ≤ k ∧ k ≤ n + degree rem i)

def search (pre : List RawBond) : List RawBond → List (List RawBond)
  | [] => if viable r m pre [] then [pre] else []
  | e :: es => if viable r m pre (e::es) then
      search pre es ++ search (pre ++ [e]) es
    else []

def Full (ds : List RawBond) := ∀ i : Site m, degree ds i = need r m i

theorem possible (pre rem xs : List RawBond)
    (sub : xs.Sublist rem) (h : Full r m (pre ++ xs)) :
    viable r m pre rem = true := by
  rw [viable,List.all_eq_true]
  intro i _
  simp only [decide_eq_true_eq]
  rw [← h i]
  have le : degree xs i ≤ degree rem i := (sub.filter _).length_le
  unfold degree at *
  rw [List.filter_append,List.length_append]
  omega

theorem search_iff (pre rem ds : List RawBond) :
    ds ∈ search r m pre rem ↔
      Full r m ds ∧ ∃ xs, xs.Sublist rem ∧ ds = pre ++ xs := by
  induction rem generalizing pre with
  | nil =>
    have base : viable r m pre [] = true ↔ Full r m pre := by
      simp only [viable,List.all_eq_true,List.mem_finRange,true_implies,
        decide_eq_true_eq,Full,degree,List.filter_nil,List.length_nil,Nat.add_zero]
      exact forall_congr' fun _ => le_antisymm_iff.symm
    rw [search]
    split
    · next a =>
      simp
      exact fun e => e.symm ▸ base.mp a
    · next a =>
      simp
      intro h e
      exact a (base.mpr (e ▸ h))
  | cons e es ih =>
    rw [search]
    split
    · rw [List.mem_append,ih,ih]
      constructor
      · rintro (⟨h,xs,u,v⟩|⟨h,xs,u,v⟩)
        · exact ⟨h,xs,u.cons e,v⟩
        exact ⟨h,e::xs,u.cons₂ e,by simpa using v⟩
      rintro ⟨h,xs,u,v⟩
      rcases List.sublist_cons_iff.mp u with w | ⟨ys,rfl,w⟩
      · exact .inl ⟨h,xs,w,v⟩
      exact .inr ⟨h,ys,w,by simpa using v⟩
    · next a =>
      refine ⟨by simp,?_⟩
      rintro ⟨h,xs,u,rfl⟩
      exact (a (possible r m _ _ _ u h)).elim

def choices : List (List RawBond) :=
  if (List.finRange m.atomCount).all (localOK r m) then search r m [] (edges m) else []

theorem choices_iff (ds : List RawBond) :
    ds ∈ choices r m ↔ ∃ ls, Allocation r m ds ls := by
  have cond : (List.finRange m.atomCount).all (localOK r m) = true ↔ Local r m := by
    simp [Local]
  rw [choices]
  split
  · next h =>
    simp [allocation_iff,cond.mp h,search_iff,Full,Matching,and_comm]
  · next h =>
    simp [allocation_iff,mt cond.mpr h]

theorem recover (ds : List RawBond) :
    Allocation r m ds (lone r m) ↔ ds ∈ choices r m := by
  simp [choices_iff,allocation_iff]

assert_kernel_only possible
assert_kernel_only search_iff
assert_kernel_only choices_iff
assert_kernel_only recover

end Lewis
end TetraStereo.Combinatorics.UniversalStereo.Valence
