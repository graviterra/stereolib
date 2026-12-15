import TetraStereo.Combinatorics.UniversalPathReachBanks

/-!
# Passing a known table through a two-neighbor center

The incoming and central closed stars have already been reached.
Use a solid tetrahedron in their union to reach the outgoing star.
The two-step invariant avoids assuming a solid star at every vertex.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip Atlas.Height
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q w : I → V}
  {a b c r : I} {core : Set I}

namespace Port

variable (t : Port E p b)

private theorem extend (sym : ∀ x y, E x y → E y x) (read : Reads3 E q w)
    (prev : Cross E q w r a) (mid : Cross E q w r b)
    (left : E b a) (right : E b c) (pass : Cross E q w a c)
    {z : I} (inStar : Star E a z) (anchor : Solid q t.a b t.c z) :
    Cross E q w r c := by
  intro x hx y hy
  apply rule q w x y _ _ _ _ anchor (t.inside sym read a z left inStar)
  · intro j hj
    rcases show j ∈ [t.a,b,t.c] ∨ j = z by simpa [or_assoc] using hj with h | rfl
    · exact mid _ hx _ (t.middle j h)
    exact prev _ hx _ inStar
  intro j hj
  rcases show j ∈ [t.a,b,t.c] ∨ j = z by simpa [or_assoc] using hj with h | rfl
  · exact star_pair sym read (.inr (sym _ _ right)) _ hy _ (t.middle j h)
  exact same_sym q w _ _ (pass _ inStar _ hy)

theorem shift (sym : ∀ x y, E x y → E y x) (hq : Reads3 E p q) (hw : Reads3 E p w)
    (left : E b a) (right : E b c) (prev : Cross E q w r a) (mid : Cross E q w r b)
    (pass : Cross E q w t.a t.c) : Cross E q w r c := by
  have read := reads_between hq hw
  rcases t.only a left with rfl | rfl <;> rcases t.only c right with rfl | rfl
  · exact prev
  · exact t.extend sym read prev mid left right pass t.left
      (t.solid sym hq t.first t.left t.high)
  · exact t.extend sym read prev mid left right
      (fun _ hx _ hy => same_sym q w _ _ (pass _ hy _ hx)) t.right
      (t.solid sym hq t.last t.right t.far)
  exact prev

end Port

/-- A core site either contains a solid star or is a two-neighbor
junction with one usable tip on each side. -/
def ReadyCore (E : I → I → Prop) (p : I → V) (core : Set I) :=
  ∀ b ∈ core, StarRank E p b ∨ Nonempty (Port E p b)

/-- Omit the comparison whenever any suitable pair already has a reading. -/
def Unread (E : I → I → Prop) (p : I → V) (b : I) :=
  ∀ t : Port E p b, ¬Near E 3 t.x t.y

abbrev Hinge (E : I → I → Prop) (p : I → V) (core : Set I) :=
  {b : I // b ∈ core ∧ Nonempty (Port E p b) ∧ Unread E p b}

def chosen (j : Hinge E p core) : Port E p j.val := Classical.choice j.property.2.1

def hingeBits (E : I → I → Prop) (p : I → V) (core : Set I)
    (q : I → V) (j : Hinge E p core) := (chosen j).bit q

theorem advance (sym : ∀ x y, E x y → E y x)
    (hq : Reads3 E p q) (hw : Reads3 E p w)
    (ready : ReadyCore E p core) (eq : hingeBits E p core q = hingeBits E p core w)
    (hb : b ∈ core) (left : E b a) (right : E b c)
    (prev : Cross E q w r a) (mid : Cross E q w r b) : Cross E q w r c := by
  have read := reads_between hq hw
  rcases ready b hb with rank | port
  · exact star_chain sym read (star_transfer sym hq rank) mid (star_pair sym read (.inr right))
  by_cases missing : Unread E p b
  · let j : Hinge E p core := ⟨b,hb,port,missing⟩
    let t : Port E p b := chosen j
    exact t.shift sym hq hw left right prev mid (t.cross_bit sym hq hw (congrFun eq j))
  unfold Unread at missing
  push Not at missing
  obtain ⟨t,known⟩ := missing
  exact t.shift sym hq hw left right prev mid
    (t.across sym read (t.solid sym hq t.first t.left t.high)
      (t.solid sym hq t.last t.right t.far) (read _ _ known))

theorem hinge_table (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core) (ready : ReadyCore E p core)
    (hq : Reads3 E p q) (hw : Reads3 E p w)
    (eq : hingeBits E p core q = hingeBits E p core w) : table q = table w := by
  funext x y
  obtain ⟨a,ha,left⟩ := dom x
  obtain ⟨b,hb,right⟩ := dom y
  obtain ⟨m,v,walk,nodes,rfl,rfl⟩ := conn a ha b hb
  have read := reads_between hq hw
  have along (i : ℕ) (hi : i ≤ m) : Cross E q w (v 0) (v i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => exact star_pair sym read (.inl rfl)
      | 1 => exact star_pair sym read (.inr (walk 0 hi))
      | j+2 =>
        exact advance sym hq hw ready eq (nodes (j+1) (by omega))
          (sym _ _ (walk j (by omega))) (walk (j+1) hi)
          (ih j (by omega) (by omega)) (ih (j+1) (by omega) (by omega))
  exact along m le_rfl x left y right

assert_kernel_only Port.shift
assert_kernel_only advance
assert_kernel_only hinge_table
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
