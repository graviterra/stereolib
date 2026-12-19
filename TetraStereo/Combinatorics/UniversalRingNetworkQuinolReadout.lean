import TetraStereo.Combinatorics.UniversalRingNetworkQuinolContact

/-!
# Shared registration needs only one hydrogen contact per pose

The contact words identify addresses. They carry no isotope data.
The answer to a query is whether an allowed correspondence can match
the requested word. Even independent errors in the two copies are
permitted, with an absolute bound of 0.60 Å per distance.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {r s : Perm Site → ℝ × ℝ} {g k : Perm Site}

def ideal (g : Perm Site) := (lengthAt (relabel g cis),lengthAt (relabel g trans))

theorem accurate_ideal : Accurate ideal := by
  intro g _
  simp [ideal]

theorem contact_iff (hr : Accurate r) (hs : Accurate s) (a : k ∈ K) (b : g ∈ K) :
    Code r k = Code s g ↔ k = g := by
  obtain ⟨r0,r1,r2,r3⟩ := bits hr
  obtain ⟨s0,s1,s2,s3⟩ := bits hs
  have ne : (1 : Perm Site) ≠ A ∧ (1 : Perm Site) ≠ B ∧ (1 : Perm Site) ≠ AB ∧
      A ≠ B ∧ A ≠ AB ∧ B ≠ AB := by decide
  obtain ⟨p,q,t,u,v,w⟩ := ne
  rcases (candidates_iff _).mp a with rfl|rfl|rfl|rfl <;>
    rcases (candidates_iff _).mp b with rfl|rfl|rfl|rfl <;>
    simp [r0,r1,r2,r3,s0,s1,s2,s3,p,q,t,u,v,w,p.symm,q.symm,t.symm,u.symm,v.symm,w.symm]

def contactTest (m : Marking Site) (r s : Perm Site → ℝ × ℝ) (g : Perm Site) :=
  ∃ k, Allowed m k ∧ Code r k = Code s g

theorem robust (hr : Accurate r) (hs : Accurate s) (b : g ∈ K)
    (m : Marking Site) (hm : Marks Bond m) :
    contactTest m r s g ↔ Allowed m g := by
  constructor
  · rintro ⟨k,u,eq⟩
    exact (contact_iff hr hs (in_K hm u) b).mp eq ▸ u
  exact fun h => ⟨g,h,(contact_iff hr hs b b).mpr rfl⟩

theorem contact_equals_full (hr : Accurate r) (hs : Accurate s) (b : g ∈ K)
    (m : Marking Site) (hm : Marks Bond m) :
    contactTest m r s g ↔ common m (register cis trans g) :=
  (robust hr hs b m hm).trans (cis_trans_solve b m hm).symm

theorem separate_contacts (hr : Accurate r) (hs : Accurate s) (b : g ∈ K) :
    (∃ k, Allowed (ink true) k ∧ (Code r k).1 = (Code s g).1) ∧
    (∃ k, Allowed (ink true) k ∧ (Code r k).2 = (Code s g).2) := by
  have i := (coloured 1).mpr (.inl rfl)
  have a := (coloured A).mpr (.inr rfl)
  have m := contact_iff hr hs b b
  have w := (m.mpr rfl).symm
  rw [w]
  obtain ⟨r0,r1,r2,r3⟩ := bits hr
  rcases (candidates_iff _).mp b with rfl|rfl|rfl|rfl
  · exact ⟨⟨1,i,rfl⟩,⟨1,i,rfl⟩⟩
  · exact ⟨⟨A,a,rfl⟩,⟨A,a,rfl⟩⟩
  · exact ⟨⟨1,i,by rw [r0,r2]⟩,⟨A,a,by rw [r1,r2]⟩⟩
  exact ⟨⟨A,a,by rw [r1,r3]⟩,⟨1,i,by rw [r0,r3]⟩⟩

theorem isotope_contact (hr : Accurate r) (hs : Accurate s) :
    contactTest (ink false) r s B ∧ ¬ contactTest (ink true) r s B := by
  have b := (candidates_iff B).mpr (.inr (.inr (.inl rfl)))
  rw [contact_equals_full hr hs b _ (ink_marks false),contact_equals_full hr hs b _ (ink_marks true)]
  exact isotope_test

assert_kernel_only accurate_ideal
assert_kernel_only contact_iff
assert_kernel_only robust
assert_kernel_only contact_equals_full
assert_kernel_only separate_contacts
assert_kernel_only isotope_contact

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
