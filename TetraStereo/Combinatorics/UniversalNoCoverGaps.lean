import TetraStereo.Combinatorics.UniversalNoCoverCaps

/-!
# Attained contact minima for one cyclotetradecane realization

The units are squared picometres. The three sets of distances use the
same exclusions as Completion. In particular H–H compares distinct
parents, and C–H omits the parent. This computes minima within the
displayed conformation, without optimizing over conformations.
-/

namespace TetraStereo.Combinatorics.Universal.NoCover

open HexagonCage HexagonStrip HexagonHydrogen

abbrev open14 := free ring14 ray14
abbrev h14 := cap ring14 ray14

set_option maxHeartbeats 4000000 in
theorem lower :
    (∀ i j, i ≠ j → ¬ bond i j → 189728/3 ≤ gapQ (ring14 i) (ring14 j)) ∧
    (∀ i k, open14 i k → ∀ j, i ≠ j → 140363/3 ≤ gapQ (h14 i k) (ring14 j)) ∧
    (∀ i k, open14 i k → ∀ j l, open14 j l → i ≠ j →
      35656 ≤ gapQ (h14 i k) (h14 j l)) := by decide +kernel

theorem attained :
    gapQ (ring14 0) (ring14 2) = 189728/3 ∧
    open14 0 1 ∧ gapQ (h14 0 1) (ring14 1) = 140363/3 ∧
    open14 1 3 ∧ open14 12 0 ∧ gapQ (h14 1 3) (h14 12 0) = 35656 := by
  decide +kernel

theorem hydrogen_slots :
    ∀ i, (Finset.univ.filter (open14 i)).card = 2 := by decide +kernel

theorem ring14_minima :
    ∃ f : Axes, ∃ o : V, ∃ H : V → V → Prop,
      let p := pose f o ring14
      Model bond [] p ∧ Completion bond p H ∧
      IsLeast {d | ∃ i j, i ≠ j ∧ ¬ bond i j ∧ gap (p i) (p j) = d} (189728/3) ∧
      IsLeast {d | ∃ i j x, i ≠ j ∧ H (p i) x ∧ gap x (p j) = d} (140363/3) ∧
      IsLeast {d | ∃ i j x y, i ≠ j ∧ H (p i) x ∧ H (p j) y ∧ gap x y = d} 35656 := by
  obtain ⟨f,o,m⟩ := (HexagonCage.accepts_iff ring14).mp carbon
  let p := pose f o ring14
  let r := fun i k => f.act (ray14 i k)
  let H := UniversalShell.caps p r
  have hydro (i : Fin 14) (x : V) : H (p i) x ↔ ∃ k, open14 i k ∧ o + f.act (h14 i k) = x := by
    refine (UniversalShell.caps_iff (p := p) (r := r) m.inj i x).trans ?_
    apply exists_congr
    intro k
    have hv : UniversalShell.Vacant p r i k ↔ open14 i k := by
      simp only [UniversalShell.Vacant,p,pose,r,open14,free,add_assoc,
        ← f.act_add,ne_eq,add_right_inj,f.injective.eq_iff]
    rw [hv]
    simp [p,pose,r,tip,h14,cap,f.act_add,f.act_smul,add_assoc]
  obtain ⟨cc,ch,hh⟩ := lower
  obtain ⟨hc,ha,hch,hb,hd,hhh⟩ := attained
  refine ⟨f,o,H,m,(hydrogen.sound f o).completion m.inj,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · refine ⟨0,2,by decide,by decide,?_⟩
    rw [pose,pose,gapQ_eq,hc]
    norm_num
  · rintro d ⟨i,j,ne,hg,rfl⟩
    rw [pose,pose,gapQ_eq]
    have le := Rat.cast_le (K := ℝ) |>.mpr (cc i j ne hg)
    push_cast at le
    exact le
  · refine ⟨0,1,_,by decide,(hydro 0 _).mpr ⟨1,ha,rfl⟩,?_⟩
    rw [pose,gapQ_eq,hch]
    norm_num
  · rintro d ⟨i,j,x,ne,hx,rfl⟩
    obtain ⟨k,hk,rfl⟩ := (hydro i x).mp hx
    rw [pose,gapQ_eq]
    have le := Rat.cast_le (K := ℝ) |>.mpr (ch i k hk j ne)
    push_cast at le
    exact le
  · refine ⟨1,12,_,_,by decide,(hydro 1 _).mpr ⟨3,hb,rfl⟩,(hydro 12 _).mpr ⟨0,hd,rfl⟩,?_⟩
    rw [gapQ_eq,hhh]
    norm_num
  · rintro d ⟨i,j,x,y,ne,hx,hy,rfl⟩
    obtain ⟨k,hk,rfl⟩ := (hydro i x).mp hx
    obtain ⟨l,hl,rfl⟩ := (hydro j y).mp hy
    rw [gapQ_eq]
    exact_mod_cast hh i k hk j l hl ne

assert_kernel_only lower
assert_kernel_only attained
assert_kernel_only hydrogen_slots
assert_kernel_only ring14_minima

end TetraStereo.Combinatorics.Universal.NoCover
