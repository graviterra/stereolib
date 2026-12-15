import TetraStereo.Combinatorics.UniversalAtlasSplitBits

/-!
# Exact local test threshold for changing hand signs

Fix one feasible reference table and its constraints. A sign change
may independently reverse each occurrence of a hand. Metric entries
and all ordered supports remain unchanged. If the graph of pairs
seen together is disconnected, reversing one side of a separation
passes every local test but fails globally. Conversely connectivity
suffices once all single supports are visible. Four labels suffice
for this prerequisite because the reference table is already realized.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

variable {I : Type} {D : I → I → ℝ} {cs ds : List (Constraint I)} {n : ℕ}

def Reorientation (cs ds : List (Constraint I)) :=
  ∃ ts : List (Constraint I × Bool), ts.map Prod.fst = cs ∧ ts.map reassigned = ds

theorem Reorientation.supports (h : Reorientation cs ds) :
    ds.map support = cs.map support := by
  obtain ⟨ts,rfl,rfl⟩ := h
  simp [List.map_map,Function.comp_def,reassigned_support]

theorem split_signs (g : Global D cs) (bad : ¬ Linked cs n) :
    ∃ ds, Reorientation cs ds ∧ AtMost D ds n ∧ ¬ Global D ds := by
  classical
  obtain ⟨f,fail⟩ := not_forall.mp bad
  obtain ⟨agree,nonconstant⟩ := Classical.not_imp.mp fail
  let tag := fun c => (c,decide (f c))
  let ts := cs.map tag
  have fst : ts.map Prod.fst = cs := by simp [ts,tag,List.map_map,Function.comp_def]
  have ref : Global D (ts.map Prod.fst) := by rw [fst]; exact g
  refine ⟨ts.map reassigned,⟨ts,fst,rfl⟩,(local_bits_iff ts ref).mpr ?_,?_⟩
  · intro t ht a u hu b near
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    exact decide_eq_decide.mpr (agree c hc a d hd b near)
  intro global
  apply nonconstant
  intro c hc a d hd b
  have eq := (global_bits_iff ts ref).mp global (tag c) (List.mem_map_of_mem hc) a
    (tag d) (List.mem_map_of_mem hd) b
  exact decide_eq_decide.mp eq

theorem Linked.global_bits {ts : List (Constraint I × Bool)} (h : Linked (ts.map Prod.fst) n)
    (size : 4 ≤ n) (loc : LocalBits ts n) : GlobalBits ts := by
  let f := fun c => (c,true) ∈ ts
  have flag (t) (ht : t ∈ ts) (m : ¬ IsMetric t.1) : f t.1 ↔ t.2 = true := by
    refine ⟨fun ht' => loc t ht m (t.1,true) ht' m ⟨support t.1,
      (support_length t.1).trans size,fun _ a => a,fun _ a => a⟩,?_⟩
    intro yes
    unfold f
    rw [← yes]
    exact ht
  have agree : ∀ c ∈ ts.map Prod.fst, ¬ IsMetric c → ∀ d ∈ ts.map Prod.fst,
      ¬ IsMetric d → Together n c d → (f c ↔ f d) := by
    intro c hc a d hd b near
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    rw [flag t ht a,flag u hu b,loc t ht a u hu b near]
  intro t ht a u hu b
  have eq := h f agree t.1 (List.mem_map_of_mem ht) a u.1 (List.mem_map_of_mem hu) b
  exact Bool.eq_iff_iff.mpr ((flag t ht a).symm.trans (eq.trans (flag u hu b)))

theorem sign_criterion (size : 4 ≤ n) (g : Global D cs) :
    (∀ ds, Reorientation cs ds → AtMost D ds n → Global D ds) ↔ Linked cs n := by
  constructor
  · intro good
    by_contra bad
    obtain ⟨alt,r,h,fail⟩ := split_signs g bad
    exact fail (good alt r h)
  rintro h _ ⟨ts,rfl,rfl⟩ loc
  exact (global_bits_iff ts g).mpr (h.global_bits size ((local_bits_iff ts g).mp loc))

assert_kernel_only Reorientation.supports
assert_kernel_only split_signs
assert_kernel_only Linked.global_bits
assert_kernel_only sign_criterion

end TetraStereo.Combinatorics.UniversalStereo.Atlas
