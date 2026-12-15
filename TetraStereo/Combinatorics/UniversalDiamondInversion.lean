import TetraStereo.Combinatorics.UniversalShellModel

/-!
# Symmetry transfer from carbon sites to completed hydrogen positions

Two distinct carbon neighbours at unit distance pin the hydrogen sites.
No cover or lattice hypothesis is needed. Every rigid symmetry of such
a carbon set also acts on the parent–hydrogen relation, including the
special case of central inversion.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

open HexagonCage HexagonStrip HexagonHydrogen HexagonFrame UniversalShell

variable {I : Type} {G : I → I → Prop} {p : I → V} {H : V → V → Prop}

/-- No condition is imposed on how neighbours are enumerated. -/
def TwoRays (p : I → V) : Prop :=
  ∀ i, ∃ j k, p j ≠ p k ∧ ‖p j - p i‖^2 = 1 ∧ ‖p k - p i‖^2 = 1

theorem TwoRays.hydrogen (two : TwoRays p) (c : Completion G p H) : H = Hydrogen p := by
  obtain ⟨r,valid,eq⟩ := rays_of_completion c
  funext u x
  apply propext
  refine ⟨?_,mandatory c.shells.shells.saturated⟩
  intro hx
  rw [eq] at hx
  obtain ⟨i,e,hv,rfl,rfl⟩ := hx
  obtain ⟨j,k,hjk,hj,hk⟩ := two i
  obtain ⟨a,ha⟩ := valid.carbon i j hj
  obtain ⟨b,hb⟩ := valid.carbon i k hk
  have hab : a ≠ b := by
    rintro rfl
    exact hjk (sub_left_inj.mp (ha.trans hb.symm))
  have hae : a ≠ e := by
    rintro rfl
    exact hv j (by rw [← ha]; abel)
  have hbe : b ≠ e := by
    rintro rfl
    exact hv k (by rw [← hb]; abel)
  refine ⟨i,r i e,⟨⟨j,k,?_⟩,hv⟩,rfl,rfl⟩
  rw [ha,hb]
  exact ⟨valid.unit i a,valid.unit i b,valid.unit i e,valid.tetra i a b hab,
    valid.tetra i a e hae,valid.tetra i b e hbe⟩

/-- Rigid maps carrying the set of carbons onto itself preserve H attachment. -/
theorem TwoRays.transport (two : TwoRays p) (c : Completion G p H)
    (R : V ≃ₗᵢ[ℝ] V) (b : V)
    (into : ∀ i, ∃ j, p j = b + R (p i))
    (onto : ∀ j, ∃ i, p j = b + R (p i)) {u x : V} (hx : H u x) :
    H (b + R u) (b + R x) := by
  rw [two.hydrogen c] at hx ⊢
  obtain ⟨i,r,⟨⟨j,k,t⟩,hv⟩,rfl,rfl⟩ := hx
  obtain ⟨i',hi⟩ := into i
  obtain ⟨j',hj⟩ := into j
  obtain ⟨k',hk⟩ := into k
  refine ⟨i',R r,⟨⟨j',k',?_⟩,?_⟩,hi.symm,?_⟩
  · rw [hi,hj,hk,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← map_sub,← map_sub]
    exact ⟨by rw [R.norm_map,t.aa],by rw [R.norm_map,t.bb],by rw [R.norm_map,t.cc],
      by rw [R.inner_map_map,t.ab],by rw [R.inner_map_map,t.ac],by rw [R.inner_map_map,t.bc]⟩
  · intro l hl
    obtain ⟨q,hq⟩ := onto l
    apply hv q
    apply R.injective
    rw [map_add]
    rw [hq,hi,add_assoc] at hl
    exact add_left_cancel hl
  · rw [tip,tip,map_add,map_smul,add_assoc]

theorem TwoRays.inversion (two : TwoRays p) (c : Completion G p H) (b : V)
    (sym : ∀ i, ∃ j, p j = b - p i) (u x : V) :
    H u x ↔ H (b-u) (b-x) := by
  have rev (i : I) : ∃ j, p i = b - p j := by
    obtain ⟨j,e⟩ := sym i
    exact ⟨j,by rw [e]; abel⟩
  have go {v z : V} (h : H v z) : H (b-v) (b-z) := by
    simp only [sub_eq_add_neg] at sym rev ⊢
    exact two.transport c (LinearIsometryEquiv.neg ℝ) b sym rev h
  refine ⟨go,fun e => ?_⟩
  have back := go e
  rwa [sub_sub_cancel,sub_sub_cancel] at back

assert_kernel_only TwoRays.hydrogen
assert_kernel_only TwoRays.transport
assert_kernel_only TwoRays.inversion

end TetraStereo.Combinatorics.Universal.Diamond
