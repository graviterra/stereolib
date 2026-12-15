import TetraStereo.Combinatorics.HexagonCageScreen
import TetraStereo.Combinatorics.HexagonHydrogenShells

/-!
# The graph screen gives an actual, unique occupied shell completion

Each covered site lies in a six-cycle, so it has at least two carbon
neighbours. From their two directions we construct a full tetrahedral
shell in real space. Pairwise carbon spans force every carbon neighbour
onto one of its four rays, and the two-ray theorem puts every mandatory
hydrogen there as well. A nonparent CH contact forbids double occupation.
-/

namespace TetraStereo.Combinatorics.HexagonCage

open HexagonStrip HexagonFrame HexagonHydrogen
open scoped InnerProductSpace

variable {I : Type} {G : I → I → Prop} {t : Plan I}
  {p : I → V} {hands : List (Hand I)}

private theorem Cycle.two_neighbours {r : Ring I} (h : Cycle G r) (s : ∀ {i j}, G i j → G j i)
    (i : I) (hi : i ∈ r.sites) : ∃ j k, G i j ∧ G i k ∧ j ≠ k := by
  have hn := h.nodup
  simp [Ring.sites] at hn hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨r.a,r.b,h.xa,s h.bx,by grind⟩
  · exact ⟨r.x,r.u,s h.xa,h.au,by grind⟩
  · exact ⟨r.a,r.c,s h.au,h.uc,by grind⟩
  · exact ⟨r.u,r.z,s h.uc,h.cz,by grind⟩
  · exact ⟨r.c,r.b,s h.cz,h.zb,by grind⟩
  · exact ⟨r.x,r.z,h.bx,s h.zb,by grind⟩

theorem Cover.two_neighbours (c : Cover G t) (i : I) : ∃ j k, G i j ∧ G i k ∧ j ≠ k := by
  have step (ls : List (Link I)) (S : List I) (h : Ready G S ls)
      (w : ∀ i ∈ S, ∃ j k, G i j ∧ G i k ∧ j ≠ k) :
      ∀ i ∈ extend S ls, ∃ j k, G i j ∧ G i k ∧ j ≠ k := by
    induction ls generalizing S with
    | nil => exact w
    | cons l ls ih =>
      rw [Ready] at h
      apply ih _ h.2.2
      intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · exact h.1.2.1.two_neighbours c.symm j hj
      exact w _ hj
  have first := c.ready.legal t.first (by simp [Plan.links])
  exact step t.links _ c.ready (first.1.two_neighbours c.symm) i (c.full i)

/-- The two remaining rays from a specified ordered pair have a direct
construction using the cross product. No choice of rational axes is needed. -/
private theorem third_ray {a b : V} (ha : ‖a‖^2 = 1) (hb : ‖b‖^2 = 1)
    (hab : ⟪a,b⟫_ℝ = -1/3) : ∃ d : V, Tetra a b d := by
  have hc : ‖cp a b‖^2 = 8/9 := by
    have e := cp_norm a b
    rw [ha,hb,hab] at e
    linarith
  have ca : ⟪cp a b,a⟫_ℝ = 0 := by
    simp [cp,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  have cb : ⟪cp a b,b⟫_ℝ = 0 := by
    simp [cp,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  have ac := (real_inner_comm (cp a b) a).trans ca
  have bc := (real_inner_comm (cp a b) b).trans cb
  have ba := (real_inner_comm a b).trans hab
  refine ⟨(1/2:ℝ) • (Real.sqrt 3 • cp a b - (a+b)),ha,hb,?_,hab,?_,?_⟩
  · simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,norm_add_sq_real,
      inner_add_right,real_inner_smul_left,ca,cb,hc,ha,hb,hab]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,ac,inner_add_right,
      real_inner_self_eq_norm_sq,ha,hab]
    norm_num
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,bc,inner_add_right,
      real_inner_self_eq_norm_sq,hb,ba]
    norm_num

private theorem shell_rays {a b d : V} (h : Tetra a b d) :
    ∃ u : Fin 4 → V, u 0 = a ∧ u 1 = b ∧ u 2 = d ∧ u 3 = fourth a b d ∧
      (∀ i, ‖u i‖^2 = 1) ∧ (∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = -1/3) := by
  refine ⟨![a,b,d,fourth a b d],rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · exact h.aa
    · exact h.bb
    · exact h.cc
    · exact h.fourth.cc
  intro i j hij
  have hd := (real_inner_comm d (fourth a b d)).trans h.c_fourth
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h.ab
    | exact h.ba
    | exact h.ac
    | exact h.ca
    | exact h.bc
    | exact h.cb
    | exact h.fourth.ac
    | exact h.fourth.ca
    | exact h.fourth.bc
    | exact h.fourth.cb
    | exact h.c_fourth
    | exact hd

private theorem in_shell {u : Fin 4 → V} (hu : ∀ i, ‖u i‖^2 = 1)
    (hd : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = -1/3)
    {i j : Fin 4} {r : V} (h : Tetra (u i) (u j) r) : ∃ k, r = u k := by
  have hij : i ≠ j := by
    intro e
    have ht := h.ab
    rw [e,real_inner_self_eq_norm_sq,hu] at ht
    norm_num at ht
  have rest : ∀ s t : Fin 4, s ≠ t → ∃ k l : Fin 4,
      s ≠ k ∧ t ≠ k ∧ s ≠ l ∧ t ≠ l ∧ k ≠ l := by decide +kernel
  obtain ⟨k,l,hik,hjk,hil,hjl,hkl⟩ := rest i j hij
  have hk : Tetra (u i) (u j) (u k) :=
    ⟨hu i,hu j,hu k,h.ab,hd i k hik,hd j k hjk⟩
  have hl : Tetra (u i) (u j) (u l) :=
    ⟨hu i,hu j,hu l,h.ab,hd i l hil,hd j l hjl⟩
  rcases hk.complete h with h₁|h₁
  · exact ⟨k,h₁⟩
  rcases hk.complete hl with h₂|h₂
  · have hf := hd k l hkl
    rw [h₂,real_inner_self_eq_norm_sq,hu] at hf
    norm_num at hf
  exact ⟨l,h₁.trans h₂.symm⟩

theorem Capped.occupied_shells (h : Capped G p) (m : Model G hands p) (c : Cover G t) :
    OccupiedShells (Set.range p) (Hydrogen p) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,k,hj,hk,hjk⟩ := c.two_neighbours i
  have a := m.bond _ _ (c.symm hj)
  have b := m.bond _ _ (c.symm hk)
  have ab := dot_from_span a b (by
    rw [sub_sub_sub_cancel_right]; exact m.span i j k hj hk hjk)
  obtain ⟨d,T⟩ := third_ray a b ab
  obtain ⟨u,h₀,h₁,h₂,h₃,hu,hd⟩ := shell_rays T
  have incl (l : I) (hl : ‖p l-p i‖^2 = 1) : ∃ e, p l-p i = u e := by
    by_cases h₁' : j = l
    · exact ⟨0,by rw [h₀,h₁']⟩
    by_cases h₂' : k = l
    · exact ⟨1,by rw [h₁,h₂']⟩
    have hh := c.symm (h.graph l i hl)
    have ht := Tetra.of_spans a b hl
      (by rw [sub_sub_sub_cancel_right]; exact m.span i j k hj hk hjk)
      (by rw [sub_sub_sub_cancel_right]; exact m.span i j l hj hh h₁')
      (by rw [sub_sub_sub_cancel_right]; exact m.span i k l hk hh h₂')
    rw [← h₀,← h₁] at ht
    exact in_shell hu hd ht
  refine ⟨u,hu,hd,?_,?_,?_⟩
  · intro l
    fin_cases l
    · erw [h₀]; exact Or.inl ⟨j,by abel⟩
    · erw [h₁]; exact Or.inl ⟨k,by abel⟩
    · erw [h₂]; exact occupied p ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ T
    · erw [h₃]; exact occupied p ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ T.fourth
  · rintro _ ⟨l,rfl⟩ hl
    exact incl l hl
  · rintro z ⟨l,r,⟨⟨s,w,ht⟩,_⟩,hl,rfl⟩
    obtain rfl := m.inj hl
    obtain ⟨x,hx⟩ := incl s ht.aa
    obtain ⟨y,hy⟩ := incl w ht.bb
    rw [hx,hy] at ht
    obtain ⟨e,he⟩ := in_shell hu hd ht
    exact ⟨e,by rw [he]⟩

/-- Actual hydrogen sites indexed by their parent carbon. All three
contact tests have precisely their original strict squared-pm cutoffs. -/
structure Completion (G : I → I → Prop) (p : I → V) (H : V → V → Prop) : Prop where
  parents : ∀ {u x}, H u x → u ∈ Set.range p
  shells : OccupiedShells (Set.range p) H
  cc : ∀ i j, i ≠ j → ¬ G i j → 23716 < gap (p i) (p j)
  ch : ∀ i x, H (p i) x → ∀ j, i ≠ j → 30361 < gap x (p j)
  hh : ∀ i x, H (p i) x → ∀ j y, H (p j) y → i ≠ j → 33856 < gap x y

theorem Capped.completion (h : Capped G p) (m : Model G hands p) (c : Cover G t) :
    Completion G p (Hydrogen p) := by
  refine ⟨?_,h.occupied_shells m c,h.cc,?_,?_⟩
  · rintro _ _ ⟨i,_,_,rfl,_⟩
    exact ⟨i,rfl⟩
  · rintro i x ⟨k,r,hr,hk,rfl⟩ j ne
    obtain rfl := m.inj hk
    exact h.ch i r hr j ne
  rintro i x ⟨k,r,hr,hk,rfl⟩ j y ⟨l,s,hs,hl,rfl⟩ ne
  obtain rfl := m.inj hk
  obtain rfl := m.inj hl
  exact h.hh i r hr j s hs ne

variable {H : V → V → Prop}

theorem Completion.capped (h : Completion G p H) (m : Model G hands p) : Capped G p :=
  (capped_iff m).mpr ⟨H,h.shells.shells.saturated,h.cc,h.ch,h.hh⟩

/-- A hydrogen and a carbon on the same ray would be only 45 pm apart. -/
private theorem no_double (h : Completion G p H) (i : I) {r : V}
    (hr : ‖r‖^2 = 1) (hx : H (p i) (tip (p i) r)) (l : I) : p l ≠ p i + r := by
  intro hl
  have hil : i ≠ l := by
    intro he
    rw [← he] at hl
    have hz : r = 0 := add_left_cancel (hl.symm.trans (add_zero (p i)).symm)
    rw [hz,norm_zero] at hr
    norm_num at hr
  have e : (109/154:ℝ) • r - r = (-45/154:ℝ) • r := by module
  have d := h.ch _ _ hx l hil
  rw [hl,gap_eq,tip,add_sub_add_left_eq_sub,e,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,hr] at d
  norm_num at d

/-- No arbitrary additional hydrogens are allowed. All must have a real
carbon parent and occupy one of its otherwise empty tetrahedral rays. -/
theorem Completion.unique (h : Completion G p H) (m : Model G hands p) (c : Cover G t) :
    H = Hydrogen p := by
  funext u z
  apply propext
  refine ⟨fun hz => ?_,mandatory h.shells.shells.saturated⟩
  obtain ⟨i,rfl⟩ := h.parents hz
  obtain ⟨v,hu,hd,_,hc,hh⟩ := h.shells _ ⟨i,rfl⟩
  obtain ⟨e,rfl⟩ := hh z hz
  have hn := no_double h i (hu e) hz
  obtain ⟨j,k,hj,hk,hjk⟩ := c.two_neighbours i
  obtain ⟨a,ha⟩ := hc _ ⟨j,rfl⟩ (m.bond _ _ (c.symm hj))
  obtain ⟨b,hb⟩ := hc _ ⟨k,rfl⟩ (m.bond _ _ (c.symm hk))
  have hab : a ≠ b := by
    intro he
    exact hjk (m.inj (sub_left_inj.mp (ha.trans ((congrArg v he).trans hb.symm))))
  have hae : a ≠ e := by
    intro he
    apply hn j
    rw [← he,← ha]
    abel
  have hbe : b ≠ e := by
    intro he
    apply hn k
    rw [← he,← hb]
    abel
  refine ⟨i,v e,⟨⟨j,k,?_⟩,hn⟩,rfl,rfl⟩
  rw [ha,hb]
  exact ⟨hu a,hu b,hu e,hd a b hab,hd a e hae,hd b e hbe⟩

theorem capped_iff_completion (m : Model G hands p) (c : Cover G t) :
    Capped G p ↔ ∃! H : V → V → Prop, Completion G p H := by
  constructor
  · exact fun h => ⟨Hydrogen p,h.completion m c,fun _ k => k.unique m c⟩
  rintro ⟨_,h,_⟩
  exact h.capped m

theorem solveCapped_iff_completion [Fintype I] [DecidableEq I] [DecidableRel G]
    (c : Cover G t) :
    solveCapped G t hands = true ↔
      ∃ p, Model G hands p ∧ ∃! H : V → V → Prop, Completion G p H := by
  rw [solveCapped_iff c]
  exact exists_congr (fun _ => and_congr_right fun m => capped_iff_completion m c)

assert_kernel_only Cover.two_neighbours
assert_kernel_only Capped.occupied_shells
assert_kernel_only Capped.completion
assert_kernel_only Completion.unique
assert_kernel_only capped_iff_completion
assert_kernel_only solveCapped_iff_completion

end TetraStereo.Combinatorics.HexagonCage
