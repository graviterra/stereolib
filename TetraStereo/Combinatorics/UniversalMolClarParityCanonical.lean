import TetraStereo.Combinatorics.UniversalMolClarParityColors

/-! # The canonical crossing has odd weight

Assign each vertex the first positive direction in a prescribed
order, with the background color if none is positive. In a tile
crossing every threshold, just the lower facet normal to the
first direction contributes to the recursive count.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {L : List ι} {f g : ι → Prop} {j : ι}

def pick : List ι → (ι → Prop) → Option ι
  | [], _ => none
  | i :: L, f => if f i then some i else pick L f

theorem pick_some (k : pick L f = some j) : j ∈ L ∧ f j := by
  induction L with
  | nil => simp [pick] at k
  | cons i L ih =>
    rw [pick] at k
    split at k
    · next h => obtain rfl := Option.some.inj k;exact ⟨List.mem_cons_self,h⟩
    · exact ⟨List.mem_cons_of_mem _ (ih k).1,(ih k).2⟩

theorem pick_none (k : pick L f = none) : ∀ j ∈ L, ¬f j := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [pick] at k
    split at k
    · contradiction
    · next n =>
      intro j m
      rcases List.mem_cons.mp m with rfl|v
      · exact n
      exact ih k j v

theorem pick_color (L : List ι) (f : ι → Prop) : Color L (pick L f) := by
  cases k : pick L f with
  | none => exact background L
  | some j => exact (foreground ..).mpr (pick_some k).1

theorem pick_congr (e : ∀ i ∈ L, f i ↔ g i) : pick L f = pick L g := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [pick,pick,ih (fun j m => e j (List.mem_cons_of_mem _ m))]
    simp only [e i List.mem_cons_self]

variable {p : Node ι} {c : Paint ι}

theorem canonical (d : L.Nodup)
    (e : ∀ x, Vertex L.toFinset p x → c x = pick L (fun i => p i < x i)) :
    weight c L L.toFinset p = 1 := by
  have ok : Good c L L.toFinset p := fun x h => by rw [e _ h];exact pick_color ..
  induction L with
  | nil => simp only [weight,if_pos ok]
  | cons i L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    let S := (i :: L).toFinset
    have m : i ∈ S := by simp [S]
    have eq : S.erase i = L.toFinset := by simp [S,n]
    have hi (j) (a : j ∈ S) : weight c L (S.erase j) (up p j) = 0 := by
      by_contra k
      obtain ⟨x,h,b⟩ := full k none (background _)
      rw [e x (h.high a)] at b
      have f := pick_none b j (List.mem_toFinset.mp a)
      exact f (by rw [h.same,up_same];omega)
    have lo (j) (a : j ∈ S) (ne : j ≠ i) : weight c L (S.erase j) p = 0 := by
      by_contra k
      have v : j ∈ L := (List.mem_cons.mp (List.mem_toFinset.mp a)).resolve_left ne
      obtain ⟨x,h,b⟩ := full k _ ((foreground _ _).mpr v)
      rw [e x h.low] at b
      have f : p j < x j := (pick_some b).2
      rw [h.same] at f
      omega
    have lower (x) (h : Vertex L.toFinset p x) : c x = pick L (fun j => p j < x j) := by
      have z : Vertex (S.erase i) p x := eq.symm ▸ h
      rw [e _ z.low,pick,if_neg (show ¬p i < x i by rw [z.same];omega)]
    simp only [weight,if_pos ok]
    change (∑ j ∈ S, (weight c L (S.erase j) p + weight c L (S.erase j) (up p j))) = 1
    rw [sum_eq_single_of_mem i m,hi i m,add_zero,eq]
    · exact ih d lower (fun x h => by rw [lower x h];exact pick_color ..)
    intro j a v
    rw [lo j a v,hi j a,add_zero]

assert_kernel_only canonical
end
end TetraStereo.Clar.Parity
