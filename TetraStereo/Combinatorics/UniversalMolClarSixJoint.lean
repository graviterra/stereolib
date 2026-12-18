import TetraStereo.Combinatorics.UniversalMolClarSixAlias

/-! # One supplementary setting realizes the hybrid panel

Use X at R5,R12,R14,R19 and Z elsewhere. Each moment retains
only two X outcomes. The first thirty-three use two Z spectators
and the remaining six use four.
-/
namespace TetraStereo.Clar.Patch50.Joint
open Six Quantum Cell Inertia.Letter
open scoped Classical
noncomputable section

def reroute (i : Fin 39) := (spectators i).map Alias.replace
def shifted (i : Fin 39) := observation 12 19 (reroute i)
def panel (i : Fin 39) := Sum.elim shifted Hybrid.otherWord (Hybrid.key i)
def head (i : Fin 33) := panel ⟨i.val,by omega⟩
def last (i : Fin 6) := panel ⟨33+i.val,by omega⟩

def xSites : Finset (Sites Idx) := {Sum.inr 5,Sum.inr 12,Sum.inr 14,Sum.inr 19}
def setting (x : Sites Idx) := if x ∈ xSites then X else Z

theorem one_setting : ∀ i x, panel i x = one ∨ panel i x = setting x := by decide +kernel

theorem real (i : Fin 39) : RealWord (panel i) := by
  unfold panel
  cases Hybrid.key i <;> exact labels_real _ _

theorem routed : ∀ i, (reroute i).Nodup ∧ (Sum.inr 12 : Sites Idx) ∉ reroute i ∧
    (Sum.inr 19 : Sites Idx) ∉ reroute i := by
  simp only [←List.mem_toFinset]
  decide +kernel

theorem weight_eq (i : Fin 39) : weight (panel i) = if i.val < 33 then 4 else 6 := by
  rw [←Hybrid.panel_weight,panel,Hybrid.panel]
  cases Hybrid.key i with
  | inl j =>
    obtain ⟨a,b,c⟩ := routed j
    obtain ⟨d,e,f,_⟩ := spectator_spec j
    rw [Sum.elim_inl,Sum.elim_inl,shifted,extraWord,weight_pair a (by decide) b c,
      weight_pair d (by decide) e f,reroute,List.length_map]
  | inr j => rfl

theorem head_weight (i : Fin 33) : weight (head i) = 4 := by
  rw [head,weight_eq,if_pos i.isLt]

theorem last_weight (i : Fin 6) : weight (last i) = 6 := by
  rw [last,weight_eq,if_neg (by simp)]

assert_kernel_only one_setting
assert_kernel_only weight_eq
end
end TetraStereo.Clar.Patch50.Joint
