import TetraStereo.Combinatorics.UniversalPlaneNAEThree

/-!
# Integral input magnitudes in the three-row construction

All anchor entries lie between zero and (n+1)²+2. Every requested
dot product is an integer of absolute value at most n². Here n is
the variable count of the not-all-equal instance, including any
reference and auxiliary variables introduced by the 3SAT reduction.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
variable {n : ℕ}

theorem bounded_rows (j i : Label n) :
    ∃ d : ℕ, d ≤ (n+1)^2 + 2 ∧ (frame n).D j i = (d:ℚ) := by
  cases j with
  | inr l => exact ⟨0,Nat.zero_le _,by simp [frame,data]⟩
  | inl j =>
    cases i with
    | inl i =>
      have two : 2 ≤ (n+1)^2+2 := by omega
      fin_cases j <;> fin_cases i <;>
        first
        | (refine ⟨0,Nat.zero_le _,?_⟩; solve | norm_num [frame,data,X,Y,H,Fin.ext_iff])
        | (refine ⟨1,by omega,?_⟩; solve | norm_num [frame,data,X,Y,H,Fin.ext_iff])
        | (refine ⟨2,two,?_⟩; norm_num [frame,data,X,Y,H,Fin.ext_iff])
    | inr l =>
      have b (d : ℕ) (le : d ≤ n+1) : d^2 ≤ (n+1)^2 := Nat.pow_le_pow_left le _
      have b1 := b (l.1.val+1) (by omega)
      have b2 := b (l.1.val+2) (by omega)
      fin_cases j
      · refine ⟨(l.1.val+2)^2 + 1,by omega,?_⟩
        norm_num [frame,data,X,Y,H,t,Fin.ext_iff]
      · refine ⟨(l.1.val+1)^2 + 1,by omega,?_⟩
        norm_num [frame,data,X,Y,H,t,Fin.ext_iff]
        ring
      refine ⟨(l.1.val+2)^2 + 2,by omega,?_⟩
      norm_num [frame,data,X,Y,H,t,Fin.ext_iff]
      ring

theorem bounded_target (x y z : Literal n) :
    ∃ d : ℤ, |d| ≤ (n:ℤ)^2 ∧ target x y z = (d:ℚ) := by
  have bound (l : Literal n) : |(l.1.val:ℤ) - y.1.val| ≤ n :=
    abs_le.mpr ⟨by omega,by omega⟩
  refine ⟨((x.1.val:ℤ)-y.1.val)*((z.1.val:ℤ)-y.1.val),?_,?_⟩
  · rw [abs_mul,sq]
    exact mul_le_mul (bound x) (bound z) (abs_nonneg _) (by omega)
  unfold target t
  push_cast
  ring

theorem only_dots (cs : List (Clause n)) (c : Constraint (Label n)) (h : c ∈ cs.map request) :
    ∃ x y z : Literal n, ∃ d : ℤ, |d| ≤ (n:ℤ)^2 ∧
      c = .dot (.inr x) (.inr y) (.inr z) (.exactly d) := by
  obtain ⟨⟨x,y,z⟩,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨d,b,e⟩ := bounded_target x y z
  exact ⟨x,mate y,z,d,b,by simp [request,e]⟩

assert_kernel_only bounded_rows
assert_kernel_only bounded_target
assert_kernel_only only_dots

end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
