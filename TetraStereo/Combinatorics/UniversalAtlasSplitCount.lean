import TetraStereo.Combinatorics.UniversalAtlasSplit
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting hand assignments on a realized table

The vertices here are hand occurrences, so identical requests at
different list positions are kept distinct. The quotient relation
identifies endpoints of each edge, hence all vertices connected by
paths. A local assignment consists of one Boolean per component.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

variable {I : Type} (cs : List (Constraint I))

abbrev HandSlot := {i : Fin cs.length // ¬ IsMetric (cs.get i)}

def adjacent (n : ℕ) (a b : HandSlot cs) :=
  Together n (cs.get a.val) (cs.get b.val)

abbrev HandComponent (n : ℕ) := Quot (adjacent cs n)

noncomputable section

private def tagAt (f : HandSlot cs → Bool) (i : Fin cs.length) : Constraint I × Bool := by
  classical
  exact (cs.get i,if h : ¬ IsMetric (cs.get i) then f ⟨i,h⟩ else false)

private def tags (f : HandSlot cs → Bool) := List.ofFn (tagAt cs f)

def signedList (f : HandSlot cs → Bool) := (tags cs f).map reassigned

private theorem original (f : HandSlot cs → Bool) : (tags cs f).map Prod.fst = cs := by
  rw [tags,List.map_ofFn]
  exact List.ofFn_get cs

theorem signedList_reorientation (f : HandSlot cs → Bool) : Reorientation cs (signedList cs f) :=
  ⟨tags cs f,original cs f,rfl⟩

private theorem tagged (f : HandSlot cs → Bool) (i : HandSlot cs) :
    (cs.get i.val,f i) ∈ tags cs f := by
  rw [tags,List.mem_ofFn']
  exact ⟨i.val,by simp only [tagAt,dif_pos i.property]⟩

private theorem untag (f : HandSlot cs → Bool) (t) (ht : t ∈ tags cs f) (m : ¬ IsMetric t.1) :
    ∃ i : HandSlot cs, (cs.get i.val,f i) = t := by
  rw [tags,List.mem_ofFn'] at ht
  obtain ⟨i,rfl⟩ := ht
  have h : ¬ IsMetric (cs.get i) := m
  exact ⟨⟨i,h⟩,by simp only [tagAt,dif_pos h]⟩

variable {D : I → I → ℝ} (g : Global D cs)

include g in
theorem signedList_local (n : ℕ) (f : HandSlot cs → Bool) :
    AtMost D (signedList cs f) n ↔ ∀ i j, adjacent cs n i j → f i = f j := by
  have ref : Global D ((tags cs f).map Prod.fst) := by rw [original]; exact g
  rw [signedList,local_bits_iff _ ref]
  constructor
  · exact fun loc i j => loc _ (tagged cs f i) i.property _ (tagged cs f j) j.property
  intro eq t ht a u hu b
  obtain ⟨i,rfl⟩ := untag cs f t ht a
  obtain ⟨j,rfl⟩ := untag cs f u hu b
  exact eq i j

include g in
theorem signedList_global (f : HandSlot cs → Bool) :
    Global D (signedList cs f) ↔ ∀ i j, f i = f j := by
  have ref : Global D ((tags cs f).map Prod.fst) := by rw [original]; exact g
  rw [signedList,global_bits_iff _ ref]
  constructor
  · exact fun all i j => all _ (tagged cs f i) i.property _ (tagged cs f j) j.property
  intro eq t ht a u hu b
  obtain ⟨i,rfl⟩ := untag cs f t ht a
  obtain ⟨j,rfl⟩ := untag cs f u hu b
  exact eq i j

include g in
theorem count_local (n : ℕ) :
    Nat.card {f : HandSlot cs → Bool // AtMost D (signedList cs f) n} =
      2 ^ Nat.card (HandComponent cs n) := by
  let e : {f : HandSlot cs → Bool // AtMost D (signedList cs f) n} ≃
      (HandComponent cs n → Bool) :=
    { toFun := fun f => Quot.lift f.val ((signedList_local cs g n f.val).mp f.property)
      invFun := fun h => ⟨fun i => h (Quot.mk _ i),
        (signedList_local cs g n _).mpr (fun _ _ eq => congrArg h (Quot.sound eq))⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun h => funext fun a => Quot.inductionOn a (fun _ => rfl) }
  rw [Nat.card_congr e,Nat.card_fun]
  simp

include g in
theorem count_global [Nonempty (HandSlot cs)] :
    Nat.card {f : HandSlot cs → Bool // Global D (signedList cs f)} = 2 := by
  obtain ⟨i⟩ := ‹Nonempty (HandSlot cs)›
  let e : {f : HandSlot cs → Bool // Global D (signedList cs f)} ≃ Bool :=
    { toFun := fun f => f.val i
      invFun := fun b => ⟨fun _ => b,(signedList_global cs g _).mpr (fun _ _ => rfl)⟩
      left_inv := fun f => Subtype.ext (funext fun j => (signedList_global cs g _).mp f.property i j)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

assert_kernel_only signedList_reorientation
assert_kernel_only signedList_local
assert_kernel_only signedList_global
assert_kernel_only count_local
assert_kernel_only count_global

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas
