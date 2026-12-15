import TetraStereo.Combinatorics.HexagonHydrogenGraph

/-!
# Finite certificates for actual saturated carbon and hydrogen sites

Each shell is a row of four would-be carbon locations. Every carbon
neighbour is represented. So is each hydrogen, on a ray shortened
from 154 pm to 109 pm. The converse inclusion checks that no ray
is empty. The independent nonparent contact test in the witness
module prevents a carbon and hydrogen from sharing a ray.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

abbrev Caps := List (Code × Code)
abbrev Rows := List (Code × (Fin 4 → Code))

def carbons (O a b c : V) (g : Template) : V → Prop :=
  fun x => ∃ p ∈ g.sites, x = point O a b c p

def hydrogens (O a b c : V) (hs : Caps) : V → V → Prop :=
  fun p z => ∃ h ∈ hs, p = point O a b c h.1 ∧ z = pmPoint O a b c (mix h.1 h.2 109)

def checkRow (xs : List Code) (hs : Caps) (p : Code) (u : Fin 4 → Code) : Bool :=
  decide (∀ i, sq (u i-p) = 27 ∧ (u i ∈ xs ∨ (p,u i) ∈ hs)) &&
  decide (∀ i j, i ≠ j → form (u i-p) (u j-p) = -9) &&
  xs.all (fun q => decide (sq (q-p) = 27 → ∃ i, q=u i)) &&
  hs.all (fun h => decide (h.1 = p → ∃ i, h.2=u i))

def checkRows (g : Template) (hs : Caps) (rows : Rows) : Bool :=
  decide hs.Nodup && hs.all (fun h => decide (h.1 ∈ g.sites)) &&
  g.sites.all (fun p => rows.any (fun r => decide (r.1=p) && checkRow g.sites hs p r.2))

def OccupiedShells (C : V → Prop) (H : V → V → Prop) : Prop :=
  ∀ p, C p → ∃ u : Fin 4 → V,
    (∀ i, ‖u i‖^2 = 1) ∧
    (∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = -1/3) ∧
    (∀ i, Filled C H p (u i)) ∧
    (∀ q, C q → ‖q-p‖^2 = 1 → ∃ i, q-p = u i) ∧
    ∀ z, H p z → ∃ i, z = tip p (u i)

theorem OccupiedShells.shells {C : V → Prop} {H : V → V → Prop}
    (h : OccupiedShells C H) : Shells C H := by
  intro p hp
  obtain ⟨u,hu,hd,hf,hc,_⟩ := h p hp
  exact ⟨u,hu,hd,hf,hc⟩

variable {O a b c : V} {g : Template} {hs : Caps} {rows : Rows}

theorem chart_induced (T : Tetra a b c) (O : V) (e : Exact g) :
    Induced (carbons O a b c g) g (point O a b c) :=
  induced_chart T e (fun x hx => ⟨x,hx,rfl⟩)

theorem check_parents (h : checkRows g hs rows = true) :
    ∀ {p x}, hydrogens O a b c hs p x → carbons O a b c g p := by
  intro p x hp
  obtain ⟨k,hk,rfl,_⟩ := hp
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨k.1,h.1.2 k hk,rfl⟩

theorem check_shells (T : Tetra a b c) (O : V) (e : Exact g)
    (h : checkRows g hs rows = true) :
    OccupiedShells (carbons O a b c g) (hydrogens O a b c hs) := by
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro x hx
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨⟨_,u⟩,_,hu⟩ := List.any_eq_true.mp (h.2 p hp)
  simp only [checkRow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hu
  obtain ⟨_,⟨⟨⟨hu,hd⟩,hc⟩,hh⟩⟩ := hu
  refine ⟨fun i => point O a b c (u i) - point O a b c p,?_,?_,?_,?_,?_⟩
  · intro i
    rw [sq_point T,(hu i).1]
    norm_num
  · intro i j hij
    simp only [point_sub,inner_vec T,hd i j hij]
    norm_num
  · intro i
    rcases (hu i).2 with hq|hq
    · exact .inl ⟨u i,hq,add_sub_cancel _ _⟩
    exact .inr ⟨(p,u i),hq,rfl,(hydrogen_pm O a b c p (u i)).symm⟩
  · intro y hy hxy
    obtain ⟨q,hq,rfl⟩ := hy
    rw [sq_point T] at hxy
    have h' : sq (q-p) = 27 := by
      exact_mod_cast (show (sq (q-p) : ℝ) = 27 by linarith only [hxy])
    obtain ⟨i,rfl⟩ := hc q hq h'
    exact ⟨i,rfl⟩
  · intro z hz
    obtain ⟨k,hk,he,rfl⟩ := hz
    have he' := (chart_induced T O e).2.1 p hp k.1 (h.1.2 _ hk) he
    obtain ⟨i,hi⟩ := hh k hk he'.symm
    refine ⟨i,?_⟩
    rw [← he',hi,hydrogen_pm]

assert_kernel_only OccupiedShells.shells
assert_kernel_only chart_induced
assert_kernel_only check_parents
assert_kernel_only check_shells

end
end TetraStereo.Combinatorics.HexagonHydrogen
