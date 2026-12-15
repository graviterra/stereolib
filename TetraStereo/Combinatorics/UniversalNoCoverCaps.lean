import TetraStereo.Combinatorics.UniversalNoCover

/-!
# A hydrogen-complete cyclotetradecane witness outside the cover class

The four rays at each site are explicit rational vectors in the same
axes as the carbon certificate. Check all vacant rays, including
nonparent C–H and distinct-parent H–H comparisons. The final theorem
deduces the solver outputs from their specifications. It does not
execute the general quantifier eliminator.
-/

namespace TetraStereo.Combinatorics.Universal.NoCover

open HexagonCage HexagonStrip HexagonHydrogen

variable {I : Type}

def free (q : I → P) (r : I → Fin 4 → P) (i : I) (k : Fin 4) : Prop :=
  ∀ j, q j ≠ q i + r i k

instance [Fintype I] (q : I → P) (r : I → Fin 4 → P) (i : I) (k : Fin 4) :
    Decidable (free q r i k) := by unfold free; infer_instance

def cap (q : I → P) (r : I → Fin 4 → P) (i : I) (k : Fin 4) : P :=
  q i + (109/154:ℚ) • r i k

def shellCheck (G : I → I → Prop) (q : I → P) (r : I → Fin 4 → P) : Prop :=
  (∀ i k, dot (r i k) (r i k) = 1) ∧
  (∀ i k l, k ≠ l → dot (r i k) (r i l) = -1/3) ∧
  (∀ i j, dot (q j - q i) (q j - q i) = 1 → ∃ k, q j - q i = r i k) ∧
  (∀ i j, i ≠ j → ¬ G i j → 23716 < gapQ (q i) (q j)) ∧
  (∀ i k, free q r i k → ∀ j, i ≠ j → 30361 < gapQ (cap q r i k) (q j)) ∧
  (∀ i k, free q r i k → ∀ j l, free q r j l → i ≠ j →
    33856 < gapQ (cap q r i k) (cap q r j l))

instance [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]
    (q : I → P) (r : I → Fin 4 → P) : Decidable (shellCheck G q r) := by
  unfold shellCheck
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @instDecidableAnd _ _ ?_ ?_
  · exact each fun _ => each fun _ => guarded fun _ => each fun _ => guarded fun _ => by infer_instance
  exact each fun _ => each fun _ => guarded fun _ => each fun _ => each fun _ =>
    guarded fun _ => guarded fun _ => by infer_instance

theorem shellCheck.sound {G : I → I → Prop} {q : I → P} {r : I → Fin 4 → P}
    (h : shellCheck G q r) (f : Axes) (o : V) :
    UniversalShell.Valid G (pose f o q) (fun i k => f.act (r i k)) := by
  have vac (i k) (hv : UniversalShell.Vacant (pose f o q) (fun i k => f.act (r i k)) i k) :
      free q r i k := by
    intro j hj
    exact hv j (by simp [pose,hj,f.act_add,add_assoc])
  have coord (i k) : tip (pose f o q i) (f.act (r i k)) = o + f.act (cap q r i k) := by
    simp [pose,tip,cap,f.act_add,f.act_smul,add_assoc]
  obtain ⟨unit,tetra,carbon,cc,ch,hh⟩ := h
  constructor
  · intro i k
    rw [f.act_sq,unit]
    norm_num
  · intro i k l hkl
    rw [f.act_dot,tetra i k l hkl]
    norm_num
  · intro i j hj
    rw [pose_sq] at hj
    obtain ⟨k,hk⟩ := carbon i j (by exact_mod_cast hj)
    exact ⟨k,by rw [pose_sub,hk]⟩
  · intro i j ne hg
    unfold pose
    rw [gapQ_eq]
    exact_mod_cast cc i j ne hg
  · intro i k hk j ne
    rw [coord,pose,gapQ_eq]
    exact_mod_cast ch i k (vac i k hk) j ne
  · intro i k hk j l hl ne
    rw [coord,coord,gapQ_eq]
    exact_mod_cast hh i k (vac i k hk) j l (vac j l hl) ne

/-- Alternating tetrahedral directions of the two diamond sublattices. -/
def ray14 (i : Fin 14) (k : Fin 4) : P :=
  let d := ![qa,qb,qc,(-1,-1,1)] k
  if i.val % 2 = 0 then d else -d

set_option maxHeartbeats 4000000 in
theorem hydrogen : shellCheck bond ring14 ray14 := by decide +kernel

theorem ring14_completion :
    ∃ f : Axes, ∃ o : V, Model bond [] (pose f o ring14) ∧
      ∃ H, Completion bond (pose f o ring14) H := by
  obtain ⟨f,o,m⟩ := (HexagonCage.accepts_iff ring14).mp carbon
  exact ⟨f,o,m,_,(hydrogen.sound f o).completion m.inj⟩

theorem ring14_fallback (capped : Bool) :
    fast bond (List.finRange 14) [] capped = none ∧
    hybrid bond (List.finRange 14) [] capped = true := by
  obtain ⟨f,o,m,c⟩ := ring14_completion
  exact ⟨unsupported m capped,(hybrid_iff _ _ _ _ List.mem_finRange).mpr ⟨_,m,fun _ => c⟩⟩

assert_kernel_only shellCheck.sound
assert_kernel_only hydrogen
assert_kernel_only ring14_completion
assert_kernel_only ring14_fallback

end TetraStereo.Combinatorics.Universal.NoCover
