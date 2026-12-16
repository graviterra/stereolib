import TetraStereo.Combinatorics.UniversalMolIdealSeparation
import TetraStereo.Combinatorics.UniversalMolIdealFive

/-! # Short ideal rings and a minimum turn requirement at arbitrary size -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {s d : ℝ} {a b c f t u : V} {gs : List Geometry}

private theorem corner_projection (ab : Turn a b) (fa : Turn f a) (c : V) :
    ⟪a,a+(b+(c+f))⟫_ℝ = ⟪a,c⟫_ℝ := by
  simp only [inner_add_right]
  linarith [show ⟪a,a⟫_ℝ = 1 from ab.1,ab.2.2,fa.symm.2.2]

private theorem four_one (hd : 0 < d) (hs : d < s)
    (ab : Turn a b) (bc : Turn b c) (cf : Turn c f) (fa : Turn f a)
    (st : Straight (a,t))
    (eq : (s+2*d) • (a+(b+(c+f))) + step s d a t = 0) : False := by
  have A := congrArg (fun x => ⟪a,x⟫_ℝ) eq
  have C := congrArg (fun x => ⟪c,x⟫_ℝ) eq
  dsimp only at A C
  have pr : ⟪c,a+(b+(c+f))⟫_ℝ = ⟪a,c⟫_ℝ := by
    rw [show a+(b+(c+f)) = c+(f+(a+b)) by abel,corner_projection cf bc,real_inner_comm]
  rw [step,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,corner_projection ab fa,inner_zero_right] at A
  rw [step,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,pr,inner_zero_right,real_inner_comm a c] at C
  have haa : ⟪a,a⟫_ℝ = 1 := ab.1
  have hat : ⟪a,t⟫_ℝ = 1/2 := st.2.2
  rw [haa,hat] at A
  have neg : ⟪a,c⟫_ℝ < 0 := by
    by_contra! h
    linarith [mul_nonneg (by linarith : 0 ≤ s+2*d) h]
  have le : ⟪c,t⟫_ℝ ≤ 1 := by
    have H : 0 ≤ ⟪c-t,c-t⟫_ℝ := real_inner_self_nonneg
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm c t] at H
    linarith [show ⟪c,c⟫_ℝ = 1 from cf.1,show ⟪t,t⟫_ℝ = 1 from st.2.1]
  linarith [mul_neg_of_pos_of_neg (hd.trans hs) neg,mul_le_mul_of_nonneg_left le hd.le]

theorem one_after_four (hd : 0 < d) (hs : d < s)
    (ab : Turn a b) (bc : Turn b c) (cf : Turn c f) (fa : Turn f a)
    (st : Straight (u,t)) (whereAt : u = a ∨ u = b ∨ u = c ∨ u = f)
    (eq : (s+2*d) • (a+(b+(c+f))) + step s d u t = 0) : False := by
  rcases whereAt with rfl|rfl|rfl|rfl
  · exact four_one hd hs ab bc cf fa st eq
  · apply four_one hd hs bc cf fa ab st
    rwa [show u+(c+(f+a)) = a+(u+(c+f)) by abel]
  · apply four_one hd hs cf fa ab bc st
    rwa [show u+(f+(a+b)) = a+(b+(u+f)) by abel]
  · apply four_one hd hs fa ab bc cf st
    rwa [show u+(a+(b+c)) = a+(b+(c+u)) by abel]

/-- A nonempty loop must contain three turns. With exactly three, either
there are no E readings or each of the three directions is used by E. -/
theorem necessary (hd : 0 < d) (hs : d < s) (pos : 0 < gs.length) (h : Closes s d gs) :
    3 ≤ gs.count .Z ∧ (gs.count .Z = 3 → gs.count .E = 0 ∨ 3 ≤ gs.count .E) ∧
    (gs.count .Z = 4 → gs.count .E ≠ 1) ∧ (gs.count .Z = 5 → gs.count .E ≠ 0) := by
  obtain ⟨z,w⟩ := h
  obtain ⟨l,es,n,m,start,corners,ok,eq⟩ := w.reduce
  rw [sub_self,smul_zero,add_zero] at eq
  have size := counts gs
  cases l with
  | nil =>
    simp only [List.length_nil] at n
    simp only [List.not_mem_nil,false_or] at ok
    simp only [List.sum_nil,smul_zero,zero_add] at eq
    exact False.elim (no_zero hd hs (by omega : 0 < es.length) ok eq.symm)
  | cons a l =>
    change z = a at start
    subst z
    cases l with
    | nil => exact False.elim ((Turn.ne corners.1) rfl)
    | cons b l =>
      cases l with
      | nil =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
        simp only [List.sum_cons,List.sum_nil,add_zero] at eq
        exact False.elim (no_two hd hs corners.1 (by grind) eq.symm)
      | cons c l =>
        cases l with
        | nil =>
          have ab : Turn a b := corners.1
          have bc : Turn b c := corners.2.1
          have ca : Turn c a := corners.2.2.1
          simp only [List.length_cons,List.length_nil] at n
          simp only [List.sum_cons,List.sum_nil,add_zero,triangle ab bc ca,
            smul_zero,zero_add] at eq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
          have bound : gs.count .E = 0 ∨ 3 ≤ gs.count .E := by
            by_cases empty : es = []
            · left; rw [← m,empty]; rfl
            right
            rw [← m]
            exact three hd hs ab bc ca (by grind) eq.symm empty
          omega
        | cons f l =>
          cases l with
          | nil =>
            simp only [List.length_cons,List.length_nil] at n
            have diff : gs.count .E ≠ 1 := by
              intro bad
              obtain ⟨⟨u,t⟩,rfl⟩ := List.length_eq_one_iff.mp (m.trans bad)
              simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
              specialize ok (u,t) rfl
              simp only [List.sum_cons,List.sum_nil,add_zero,extra,List.map_cons,List.map_nil] at eq
              exact one_after_four hd hs corners.1 corners.2.1 corners.2.2.1
                corners.2.2.2.1 ok.1 (by grind) eq.symm
            omega
          | cons e tail =>
            cases tail with
            | nil =>
              simp only [List.length_cons,List.length_nil] at n
              have diff : gs.count .E ≠ 0 := by
                intro bad
                have em := List.length_eq_zero_iff.mp (m.trans bad)
                rw [em] at eq
                simp only [extra,List.map_nil,List.sum_nil,add_zero] at eq
                have z := (smul_eq_zero.mp eq.symm).resolve_left (by linarith)
                simp only [List.sum_cons,List.sum_nil,add_zero,← add_assoc] at z
                obtain ⟨ab,bc,cf,fe,ea,_⟩ := corners
                exact five_no a b c f e ab.1 bc.1 cf.1 fe.1 ea.1 ab.2.2 bc.2.2 cf.2.2 fe.2.2 ea.2.2 z
              omega
            | cons u tail =>
              simp only [List.length_cons] at n
              omega

assert_kernel_only one_after_four
assert_kernel_only necessary
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
