import TetraStereo.Combinatorics.HexagonHydrogenRows

/-!
# Forced rays at the two contact thresholds

These implications concern an arbitrary saturated environment. The proof
does not assume that the newly forced sites were unsubstituted.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {C : V → Prop} {H : V → V → Prop} {O a b c : V} {j : Bool}

theorem flag_sites (G : Base C H) (T : Tetra a b c) (p : Core C O a b c true j) :
    Has C O a b c K.M ∧ Has C O a b c K.N :=
  row_force T G row_flag p.X p.A p.B p.C₁ p.U p.I (by norm_num) (by norm_num)

/-- At the first strict threshold, the boat's flagpoles require the
remaining three-bond path. Its two inner vertices are fixed. -/
theorem third_arm (G : Base C H) (T : Tetra a b c) (p : Pair C O a b c true j) :
    C (O+fourth a b c) ∧ C (O+(fourth a b c-c)) := by
  simpa only [Has, ptM, ptN] using flag_sites G T p.core

theorem other_arm (G : Base C H) (T : Tetra a b c) (p : Pair C O a b c j true) :
    C (O+c) ∧ C (O+(c-fourth a b c)) := by
  simpa only [fourth_involutive] using third_arm G T.fourth p.flip

/-- Two chairs must have a common fourth bridge vertex, even at the
first threshold. -/
theorem common_vertex (G : Base C H) (T : Tetra a b c) (p : Core C O a b c false false) :
    Has C O a b c K.R :=
  (row_force T G row_chairs p.C₁ p.U p.I p.D p.W p.Y (by norm_num) (by norm_num)).1

theorem double_excluded (G : Strong C H) (T : Tetra a b c)
    (p : Core C O a b c true true) : False := by
  obtain ⟨hp,hj⟩ := row_force T G row_double p.U p.A p.C₁ p.W p.A p.D
    (by norm_num) (by norm_num)
  have he := G.carbon hp hj
  rw [close_carbon T, show sq (K.P - K.J) = 32 by decide] at he
  norm_num at he

structure Added (C : V → Prop) (O a b c : V) : Prop where
  M : Has C O a b c K.M
  N : Has C O a b c K.N
  R : Has C O a b c K.R
  P : Has C O a b c K.P
  Q : Has C O a b c K.Q
  K₁ : Has C O a b c K.K₁
  L : Has C O a b c K.L
  S : Has C O a b c K.S
  T : Has C O a b c K.T

/-- A mixed pair forces all nine missing sites, in three stages. -/
theorem mixed_sites (G : Strong C H) (T : Tetra a b c) (p : Core C O a b c true false) :
    Added C O a b c := by
  obtain ⟨hm,hn⟩ := flag_sites (strong_base G) T p
  obtain ⟨hp,hr⟩ := row_force T G row_left p.U p.A p.C₁ p.D p.W p.Y
    (by norm_num) (by norm_num)
  have hq := (row_force T G row_right p.I p.B p.C₁ p.D p.W p.Y
    (by norm_num) (by norm_num)).1
  obtain ⟨hk,hl⟩ := row_force T G row_third p.W p.A p.D hp p.U hr
    (by norm_num) (by norm_num)
  obtain ⟨hs,ht⟩ := row_force T G row_fourth p.Y p.B p.D hq p.I hr
    (by norm_num) (by norm_num)
  exact ⟨hm,hn,hr,hp,hq,hk,hl,hs,ht⟩

assert_kernel_only flag_sites
assert_kernel_only third_arm
assert_kernel_only other_arm
assert_kernel_only common_vertex
assert_kernel_only double_excluded
assert_kernel_only mixed_sites

end
end TetraStereo.Combinatorics.HexagonHydrogen
