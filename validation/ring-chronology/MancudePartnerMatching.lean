import TetraStereo.Engine.RingMancudePositions

/-! Order-independent graph semantics for the feasible local position test:
a perfect matching is a fixed-point-free involution pairing adjacent atoms. -/
namespace MancudePartnerMatching
open TetraStereo.Engine.RingMancudePositions

def Matches (adj : Nat → Nat → Bool) (vs : List Nat) (mate : Nat → Nat) : Prop :=
  ∀ x ∈ vs, mate x ∈ vs ∧ mate x ≠ x ∧ adj x (mate x) = true ∧ mate (mate x) = x

private def extend (a b : Nat) (mate : Nat → Nat) (x : Nat) :=
  if x = a then b else if x = b then a else mate x

private theorem add_pair {adj a b vs mate}
    (symm : ∀ u v, adj u v = adj v u) (unique : (a::vs).Nodup)
    (mem : b ∈ vs) (edge : adj a b = true) (rest : Matches adj (vs.erase b) mate) :
    Matches adj (a::vs) (extend a b mate) := by
  have ⟨fresh,nd⟩ := List.nodup_cons.mp unique
  have ab : a ≠ b := fun e => fresh (e ▸ mem)
  have ba : b ≠ a := Ne.symm ab
  intro x hx
  by_cases xa : x = a
  · subst x; simp [extend,mem,edge,ba]
  by_cases xb : x = b
  · subst x; simp [extend,ba,ab,symm b a,edge]
  have xm := (nd.mem_erase_iff).mpr ⟨xb,(List.mem_cons.mp hx).resolve_left xa⟩
  obtain ⟨ym,ne,hit,back⟩ := rest x xm
  obtain ⟨yb,yv⟩ := (nd.mem_erase_iff).mp ym
  have ya : mate x ≠ a := fun e => fresh (e ▸ yv)
  simp [extend,xa,xb,ya,yb,yv,ne,hit,back]

private theorem restrict {adj a b vs mate} (m : Matches adj (a :: vs) mate)
    (ab : mate a = b) (ba : mate b = a) (nd : (a::vs).Nodup) :
    Matches adj (vs.erase b) mate := by
  have ⟨fresh,u⟩ := List.nodup_cons.mp nd
  intro x hx
  obtain ⟨xb,xv⟩ := u.mem_erase_iff.mp hx
  obtain ⟨h,ne,edge,inv⟩ := m x (List.mem_cons_of_mem _ xv)
  have xa : x ≠ a := fun e => fresh (e ▸ xv)
  have ya : mate x ≠ a := fun e => xb (by simpa [e,ab] using inv.symm)
  have yb : mate x ≠ b := fun e => xa (by simpa [e,ba] using inv.symm)
  exact ⟨u.mem_erase_iff.mpr ⟨yb,(List.mem_cons.mp h).resolve_left ya⟩,ne,edge,inv⟩

private theorem from_pairs {adj vs} (symm : ∀ u v, adj u v = adj v u)
    (p : Pairable adj vs) (nd : vs.Nodup) : ∃ mate, Matches adj vs mate := by
  induction p with
  | empty => exact ⟨id,by simp [Matches]⟩
  | pair mem edge _ ih =>
    obtain ⟨mate,h⟩ := ih ((List.nodup_cons.mp nd).2.erase _)
    exact ⟨_,add_pair symm nd mem edge h⟩

private theorem to_pairs {adj} (vs : List Nat) (nd : vs.Nodup) (mate)
    (h : Matches adj vs mate) : Pairable adj vs := by
  match vs with
  | [] => exact .empty
  | a::rest =>
    obtain ⟨mem,ne,edge,back⟩ := h a (by simp)
    have b := (List.mem_cons.mp mem).resolve_left ne
    exact .pair b edge (to_pairs _ ((List.nodup_cons.mp nd).2.erase _) mate (restrict h rfl back nd))
termination_by vs.length
decreasing_by
  have := List.length_erase_le (a := mate a) (l := rest)
  simp
  omega

/-- An atom is returned exactly when there exists a perfect matching
on the whole component in which the two specified atoms are partners. -/
theorem eligible_iff {adj a b vs} (symm : ∀ u v, adj u v = adj v u) (nd : (a::vs).Nodup) :
    b ∈ positions adj a vs ↔ ∃ mate, Matches adj (a::vs) mate ∧ mate a = b := by
  rw [position_iff]
  constructor
  · rintro ⟨mem,edge,p⟩
    obtain ⟨mate,h⟩ := from_pairs symm p ((List.nodup_cons.mp nd).2.erase _)
    exact ⟨_,add_pair symm nd mem edge h,by simp [extend]⟩
  · rintro ⟨mate,h,rfl⟩
    obtain ⟨mem,ne,edge,back⟩ := h a (by simp)
    exact ⟨(List.mem_cons.mp mem).resolve_left ne,edge,
      to_pairs _ ((List.nodup_cons.mp nd).2.erase _) mate (restrict h rfl back nd)⟩

end MancudePartnerMatching
assert_kernel_only MancudePartnerMatching.eligible_iff
