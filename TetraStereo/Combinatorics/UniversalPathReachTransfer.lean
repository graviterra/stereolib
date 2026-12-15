import TetraStereo.Combinatorics.UniversalPathReachGeometry

/-!
# What the third power of the bond graph already fixes

A competing placement agrees on the Gram determinant of each local
tetrahedron. Thus solid reference tetrahedra stay solid. A flat tip
makes the comparison constant. A supplied distance between the two
tips also fixes the comparison, by the mixed Gram determinant.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip Atlas.Height
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q : I → V} {v : ℕ → I}
  {n i : ℕ} {u : Brace} {f : ℕ → Brace}

def Reads3 (E : I → I → Prop) (p q : I → V) :=
  ∀ x y, Near E 3 x y → Same p q x y

private def cornerSet (v : ℕ → I) (u : Brace) (i : ℕ) : Four I :=
  ⟨v u.a,v u.b,v u.c,v i⟩

private theorem represented {x : I} (h : x ∈ (cornerSet v u i).sites) :
    ∃ j ∈ insert i u.tips, v j = x := by
  simp only [cornerSet,Four.sites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨u.a,by simp [Brace.tips],rfl⟩
  · exact ⟨u.b,by simp [Brace.tips],rfl⟩
  · exact ⟨u.c,by simp [Brace.tips],rfl⟩
  exact ⟨i,Finset.mem_insert_self ..,rfl⟩

theorem set_product {j : ℕ} (read : Reads3 E p q)
    (links : ∀ x ∈ insert i u.tips, ∀ y ∈ insert j u.tips, Near E 3 (v x) (v y)) :
    tip p v u i * tip p v u j = tip q v u i * tip q v u j := by
  have raw : ∀ x ∈ (cornerSet v u i).sites, ∀ y ∈ (cornerSet v u j).sites,
      Exact p (table p) x y := fun _ _ _ _ => rfl
  have alt : ∀ x ∈ (cornerSet v u i).sites, ∀ y ∈ (cornerSet v u j).sites,
      Exact q (table p) x y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := represented hx
    obtain ⟨b,hb,rfl⟩ := represented hy
    exact read _ _ (links a ha b hb)
  exact (mixed_exact _ _ raw).symm.trans (mixed_exact _ _ alt)

theorem references_transfer (read : Reads3 E p q) (support : LocalComparisons E v n f)
    (ref : References p v n f) : References q v n f := by
  intro j hj big flat
  have eq := set_product (u := f j) read (support j hj big).2
  rw [flat,mul_zero] at eq
  exact (mul_ne_zero (ref j hj big) (ref j hj big)) eq

theorem flat_bit (read : Reads3 E p q) (support : LocalBrace E v i u)
    (flat : tip p v u i = 0) : handBit q v u i = false := by
  have eq := set_product (u := u) read support.1
  have z : tip q v u i = 0 := by
    apply sq_eq_zero_iff.mp
    rw [sq,← eq,flat,mul_zero]
  simp [handBit,z]

theorem near_bit (read : Reads3 E p q) (support : LocalBrace E v i u)
    (tips : Near E 3 (v i) (v u.d)) : handBit p v u i = handBit q v u i := by
  have eq : tip p v u i * tip p v u u.d = tip q v u i * tip q v u u.d := by
    apply set_product read
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | h
    · rcases Finset.mem_insert.mp hy with rfl | g
      · exact tips
      exact support.1 _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem g)
    exact support.2 x (Finset.mem_insert_of_mem h) y hy
  simp only [handBit,eq]

assert_kernel_only set_product
assert_kernel_only references_transfer
assert_kernel_only flat_bit
assert_kernel_only near_bit
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
