import TetraStereo.Combinatorics.UniversalFlipNetwork
import TetraStereo.Combinatorics.UniversalFlipMotion
import TetraStereo.Combinatorics.UniversalFlipFanExample

/-!
# A sharp collective selection rule for orientation reversal

All tips share the variable length AB. Every reversing tip must
maximize k, and its flattening threshold must be in the allowed band.
These conditions suffice jointly, including ties.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open Set HexagonStrip
variable {J : Type}

theorem built {xs : List J} (nodup : xs.Nodup) (ne : xs ≠ []) :
    Tree.Built (xs.map cell) := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons j xs ih =>
    by_cases empty : xs = []
    · subst xs
      apply Tree.Built.root
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [cell]
    refine Tree.Built.graft (ih nodup.of_cons empty) ⟨?_,?_⟩
    · intro f hf i
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
      have dif : k ≠ j := fun eq => (List.nodup_cons.mp nodup).1 (eq ▸ hk)
      fin_cases i <;> simp [cell,dif]
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil xs empty
    exact ⟨cell k,List.mem_map_of_mem hk,Fin.castSucc,by intro i; fin_cases i <;> rfl⟩

variable {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}

theorem family_motion [Finite J] [Nonempty J] (hl : 0 < l) (hk : ∀ j, 0 < k j)
    (hp : Model l L k p) (hq : Model l L k q) :
    JoinedIn {z | Model l L k z} p q ↔ ∀ j,
      orient (p ∘ cell j) * orient (q ∘ cell j) < 0 →
        4-k j ∈ Icc l L ∧ ∀ i, k i ≤ k j := by
  classical
  letI := Fintype.ofFinite J
  let xs := (Finset.univ : Finset J).toList
  have mem (j : J) : j ∈ xs := by simp [xs]
  have ne : xs ≠ [] := List.ne_nil_of_mem (mem (Classical.arbitrary J))
  have tree := built (show xs.Nodup from Finset.nodup_toList _) ne
  have safe : ∀ z ∈ {x | Model l L k x}, Tree.Regular (xs.map cell) z := by
    rintro z ⟨s,hs,hz⟩ f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.dropLast_subset _ hf)
    exact (hz j).area_pos (hl.trans_le hs.1) (hk j)
  have conv : Tree.Along (xs.map cell) {x | Model l L k x} := by
    rintro x ⟨s,hs,hx⟩ y ⟨u,hu,hy⟩ t z hz
    refine ⟨(1-(t:ℝ))*s + (t:ℝ)*u,?_,fun j => (hx j).interpolate (hy j)
      (hz _ (List.mem_map_of_mem (mem j)))⟩
    exact blend_mem (lo := fun _ _ : Unit => l) (hi := fun _ _ => L)
      (s := fun _ _ => s) (u := fun _ _ => u) (fun _ _ => hs) (fun _ _ => hu) t.property () ()
  rw [Tree.network tree conv safe hp hq]
  constructor
  · intro h j opp
    exact (flat_model_iff l L k hl hk j).mp (h _ (List.mem_map_of_mem (mem j)) opp)
  intro h e he opp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact (flat_model_iff l L k hl hk j).mpr (h _ opp)

theorem pair_motion {x y : (Fin 3 ⊕ Bool) → V}
    (hx : Model 1 3 pair x) (hy : Model 1 3 pair y) :
    JoinedIn {z | Model 1 3 pair z} x y ↔
      0 ≤ orient (x ∘ cell false) * orient (y ∘ cell false) := by
  rw [family_motion (by norm_num) pair_pos hx hy]
  norm_num [pair,Bool.forall_bool,Set.mem_Icc]

theorem pair_local (j : Bool) {x y : Pose}
    (hx : ∃ s ∈ Icc (1:ℝ) 3, Fits s (pair j) x)
    (hy : ∃ s ∈ Icc (1:ℝ) 3, Fits s (pair j) y) :
    JoinedIn {z | ∃ s ∈ Icc (1:ℝ) 3, Fits s (pair j) z} x y := by
  have conv : Along {z | ∃ s ∈ Icc (1:ℝ) 3, Fits s (pair j) z} := by
    rintro a ⟨s,hs,ha⟩ b ⟨u,hu,hb⟩ t z hz
    refine ⟨(1-(t:ℝ))*s + (t:ℝ)*u,?_,ha.interpolate hb hz⟩
    exact blend_mem (lo := fun _ _ : Unit => 1) (hi := fun _ _ => 3)
      (s := fun _ _ => s) (u := fun _ _ => u) (fun _ _ => hs) (fun _ _ => hu) t.property () ()
  obtain ⟨s,hs,z,hz,zero⟩ := pair_local_flat j
  exact (joined_iff conv hx hy).mpr (Or.inr ⟨z,⟨s,hs,hz⟩,zero⟩)

assert_kernel_only built
assert_kernel_only family_motion
assert_kernel_only pair_motion
assert_kernel_only pair_local

end TetraStereo.Combinatorics.Universal.Flip.Fan
