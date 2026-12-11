import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Rotate
import Mathlib.SetTheory.Cardinal.Finite

/-! # Path exchanges with shared tetrahedral boundaries

In a chain of k independently exchangeable, internally symmetric ring cells, the k+1
ordered poles have tetrahedral hands. A cell exchanges two ports at each of its two
ends. The two incident cells at a spiro pole act on disjoint pairs of ports.
Closing the chain adds a wrap exchange and permits dihedral relabelling. In both
cases the XOR of the pole hands classifies the orbits. A decorated two-path cell
has an additional pair of internal words, whose transport is proved from the
anchored bond continuation. The final gluing test keeps shared signed vertex
images consistent across pieces. These are statements about signed configurations
of the specified port skeletons.
-/

namespace TetraStereo.Combinatorics.AnchoredRingExchange

/-- Exchanging the two ring ports has odd parity in the four-port pole frame. -/
theorem pole_exchange_sign :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
  Equiv.Perm.sign_swap (by decide)

/-- At a spiro pole the two incident exchanges act on disjoint pairs. -/
theorem shared_pole_sign (left right : Bool) :
    Equiv.Perm.sign
      ((if left then Equiv.swap (0 : Fin 4) 1 else 1) *
       (if right then Equiv.swap (2 : Fin 4) 3 else 1)) =
        (if left ^^ right then -1 else 1) := by
  cases left <;> cases right <;>
    simp [Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]

namespace Chain

/-- The hands at the k+1 ordered poles, including the far end. -/
def Hands : Nat → Type
  | 0 => Bool
  | k + 1 => Bool × Hands k

/-- Independent choices of exchange on the k intervening cells. -/
def Switches : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × Switches k

/-- The incoming exchange also acts on the first pole. At the start it is false. -/
def transport : (k : Nat) → Bool → Switches k → Hands k → Hands k
  | 0, incoming, _, last => incoming ^^ last
  | k + 1, incoming, (s, ss), (h, hs) =>
    ((incoming ^^ h) ^^ s, transport k s ss hs)

def parity : (k : Nat) → Hands k → Bool
  | 0, h => h
  | k + 1, (h, hs) => h ^^ parity k hs

def mirror : (k : Nat) → Hands k → Hands k
  | 0, last => !last
  | k + 1, (h, hs) => (!h, mirror k hs)

/-- Reading from the near end forces the exchange choice at each cell. -/
def recover : (k : Nat) → Bool → Hands k → Hands k → Switches k
  | 0, _, _, _ => ()
  | k + 1, c, (h, hs), (j, js) =>
    let s := (c ^^ h) ^^ j
    (s, recover k s hs js)

theorem recover_transport (k : Nat) (c : Bool) (ss : Switches k) (x : Hands k) :
    recover k c x (transport k c ss x) = ss := by
  induction k generalizing c with
  | zero => cases ss; rfl
  | succ k ih =>
    obtain ⟨s, ss⟩ := ss
    obtain ⟨h, hs⟩ := x
    cases c <;> cases h <;> cases s <;> simp [recover, transport, ih]

private theorem head_cancel (c h j p q : Bool) :
    ((((c ^^ h) ^^ j) ^^ p) = q) ↔ ((c ^^ (h ^^ p)) = (j ^^ q)) := by
  decide +revert

/-- The last pole closes the chain exactly when both total parities agree,
with the incoming boundary action included. -/
theorem transport_recover_iff (k : Nat) (c : Bool) (x y : Hands k) :
    transport k c (recover k c x y) x = y ↔ (c ^^ parity k x) = parity k y := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h, hs⟩ := x
    obtain ⟨j, js⟩ := y
    change (((c ^^ h) ^^ ((c ^^ h) ^^ j)), transport k _ (recover k _ hs js) hs) =
      (j, js) ↔ (c ^^ (h ^^ parity k hs)) = (j ^^ parity k js)
    rw [Prod.mk.injEq, show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide, eq_self, true_and]
    exact (ih _ hs js).trans (head_cancel c h j _ _)

/-- Every reachable ordered configuration has exactly one witnessing switch vector. -/
theorem unique_exchange_iff (k : Nat) (x y : Hands k) :
    (∃! ss : Switches k, transport k false ss x = y) ↔ parity k x = parity k y := by
  constructor
  · rintro ⟨ss, h, _⟩
    have hr := recover_transport k false ss x
    rw [h] at hr
    simpa using (transport_recover_iff k false x y).mp (by rwa [hr])
  · intro h
    refine ⟨recover k false x y, (transport_recover_iff k false x y).mpr (by simpa using h), ?_⟩
    intro ss hs
    rw [← hs, recover_transport]

theorem reachable_iff (k : Nat) (x y : Hands k) :
    (∃ ss : Switches k, transport k false ss x = y) ↔ parity k x = parity k y := by
  constructor
  · rintro ⟨ss, h⟩
    have hr := recover_transport k false ss x
    rw [h] at hr
    simpa using (transport_recover_iff k false x y).mp (by rwa [hr])
  · exact fun h => ((unique_exchange_iff k x y).mpr h).exists

private theorem next_even (k : Nat) : decide ((k+1) % 2 = 0) = !decide (k % 2 = 0) := by
  by_cases h : k % 2 = 0
  · have hn : (k + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (k + 1) % 2 = 0 := by omega
    simp [h, hn]

/-- Both values of the complete invariant occur at every length. -/
theorem parity_surjective (k : Nat) : Function.Surjective (parity k) := by
  induction k with
  | zero => exact fun b => ⟨b, rfl⟩
  | succ k ih =>
    intro b
    obtain ⟨x, h⟩ := ih b
    exact ⟨(false, x), by simp [parity, h]⟩

theorem mirror_parity (k : Nat) (x : Hands k) :
    parity k (mirror k x) = (decide (k % 2 = 0) ^^ parity k x) := by
  induction k with
  | zero => cases x <;> rfl
  | succ k ih =>
    obtain ⟨h, hs⟩ := x
    simp only [mirror, parity, ih, next_even]
    generalize decide (k % 2 = 0) = b
    generalize parity k hs = p
    cases h <;> cases b <;> cases p <;> rfl

theorem mirror_reachable_iff (k : Nat) (x : Hands k) :
    (∃ ss : Switches k, transport k false ss x = mirror k x) ↔ k % 2 = 1 := by
  rw [reachable_iff, mirror_parity]
  by_cases h : k % 2 = 0
  · simp [h]
  · have ho : k % 2 = 1 := by omega
    simp [ho]

/-- Toggle the hand at precisely the specified pole. -/
def toggle : (k : Nat) → Fin (k + 1) → Hands k → Hands k
  | 0, _, h => !h
  | k + 1, i, (h, hs) => Fin.cases (!h, hs) (fun j => (h, toggle k j hs)) i

theorem toggle_parity (k : Nat) (i : Fin (k+1)) (x : Hands k) :
    parity k (toggle k i x) = !parity k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h, hs⟩ := x
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [toggle, parity]
    · simp [toggle, parity, ih]

/-- Omitting any designated pole hand makes all observations mutually reachable. -/
theorem omit_one_pole (k : Nat) (i : Fin (k+1)) (x y : Hands k) :
    ∃ ss : Switches k, transport k false ss x = y ∨ transport k false ss x = toggle k i y := by
  by_cases h : parity k x = parity k y
  · obtain ⟨ss, he⟩ := (reachable_iff k x y).mpr h
    exact ⟨ss, Or.inl he⟩
  · have ht : parity k x = parity k (toggle k i y) := by
      rw [toggle_parity]
      revert h
      cases parity k x <;> cases parity k y <;> decide
    obtain ⟨ss, he⟩ := (reachable_iff k x _).mpr ht
    exact ⟨ss, Or.inr he⟩

/-- A reversal of the cyclic order exchanges two blocks of two ports at a spiro
pole, with even local sign. -/
theorem reverse_blocks_sign :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 1 := by
  simp [Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 2 by decide),
    Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)]

def word : (k : Nat) → Hands k → List Bool
  | 0, h => [h]
  | k + 1, (h, hs) => h :: word k hs

private theorem word_fold (k : Nat) (x : Hands k) :
    (word k x).foldr Bool.xor false = parity k x := by
  induction k with
  | zero => cases x <;> rfl
  | succ k ih =>
    obtain ⟨h, hs⟩ := x
    simp only [word, List.foldr_cons, ih, parity]

theorem parity_of_perm (k : Nat) {x y : Hands k} (h : (word k x).Perm (word k y)) :
    parity k x = parity k y := by
  rw [← word_fold k x, ← word_fold k y]
  exact h.foldr_eq' (fun a _ b _ p => Bool.xor_left_comm b a p) false

/-- A cyclic necklace has one more ring cell connecting the two ends of a cut chain.
Its pole order can also be rotated or reversed. For the molecular necklace take
k+1 ≥ 3. -/
inductive NecklaceMove (k : Nat) : Hands k → Hands k → Prop
  | path (x) (ss) : NecklaceMove k x (transport k false ss x)
  | wrap (x) : NecklaceMove k x (toggle k 0 (toggle k (Fin.last k) x))
  | rotate (x y) (s : Nat) (h : word k y = (word k x).rotate s) : NecklaceMove k x y
  | reverse (x y) (h : word k y = (word k x).reverse) : NecklaceMove k x y
  | trans {x y z} : NecklaceMove k x y → NecklaceMove k y z → NecklaceMove k x z

theorem necklace_iff (k : Nat) (x y : Hands k) :
    NecklaceMove k x y ↔ parity k x = parity k y := by
  constructor
  · intro hm
    induction hm with
    | path x ss => exact (reachable_iff k x _).mp ⟨ss, rfl⟩
    | wrap x => simp [toggle_parity]
    | rotate x y s h =>
      apply parity_of_perm k
      rw [h]
      exact ((word k x).rotate_perm s).symm
    | reverse x y h =>
      apply parity_of_perm k
      rw [h]
      exact (word k x).reverse_perm.symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    obtain ⟨ss, e⟩ := (reachable_iff k x y).mpr h
    exact e ▸ NecklaceMove.path x ss

theorem necklace_mirror_iff (k : Nat) (x : Hands k) :
    NecklaceMove k x (mirror k x) ↔ (k + 1) % 2 = 0 := by
  rw [necklace_iff, ← reachable_iff, mirror_reachable_iff]
  omega

end Chain

namespace TwoArcs

/-- Each of two paths has n internal tetrahedra and n+1 bonds, both indexed
from the distinguished near pole towards the distinguished far pole. -/
abbrev Bond (n : Nat) := Fin (n + 1) × Bool

private def nextLevel {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1, by omega⟩ else i

def advance {n : Nat} (e : Bond n) : Bond n := (nextLevel e.1, e.2)

/-- An anchored bond relabelling preserves the two starts and commutes with
continuation along the path. The last bond stays in place under continuation. -/
structure Relabel (n : Nat) where
  bonds : Equiv.Perm (Bond n)
  start : ∀ a, (bonds (0, a)).1 = 0
  follows : ∀ e, bonds (advance e) = advance (bonds e)

private theorem advance_castSucc {n : Nat} (i : Fin n) (a : Bool) :
    advance (i.castSucc, a) = (i.succ, a) := by
  simp [advance, nextLevel, i.isLt, Fin.succ]

/-- Every bonded position follows the path chosen at the first bond. -/
theorem determined_at_start {n : Nat} (f : Relabel n) (i : Fin (n+1)) (a : Bool) :
    f.bonds (i, a) = (i, (f.bonds (0, a)).2) := by
  induction i using Fin.induction with
  | zero => exact Prod.ext (f.start a) rfl
  | succ i ih => rw [← advance_castSucc, f.follows, ih, advance_castSucc]

def switched {n : Nat} (f : Relabel n) : Bool := (f.bonds (0, false)).2

/-- The same binary branch permutation acts everywhere at both boundaries. -/
theorem uniform_exchange {n : Nat} (f : Relabel n) (i : Fin (n+1)) (a : Bool) :
    f.bonds (i, a) = (i, switched f ^^ a) := by
  rw [determined_at_start]
  have hn : (f.bonds (0, false)).2 ≠ (f.bonds (0, true)).2 := by
    intro e
    have hp := f.bonds.injective (Prod.ext ((f.start false).trans (f.start true).symm) e)
    exact Bool.false_ne_true (congrArg Prod.snd hp)
  cases a
  · simp [switched]
  · unfold switched
    revert hn
    cases (f.bonds (0, false)).2 <;> cases (f.bonds (0, true)).2 <;> simp

def choose (n : Nat) (s : Bool) : Relabel n where
  bonds :=
    { toFun := fun (i, b) => (i, s ^^ b)
      invFun := fun (i, b) => (i, s ^^ b)
      left_inv := by rintro ⟨i,b⟩; cases s <;> cases b <;> rfl
      right_inv := by rintro ⟨i,b⟩; cases s <;> cases b <;> rfl }
  start := fun _ => rfl
  follows := fun _ => rfl

@[simp] theorem switched_choose (n : Nat) (s : Bool) : switched (choose n s) = s := by
  cases s <;> rfl

/-- The signs are relative to the local ordered frames (path 0, path 1,
support, H) at both poles and (previous, next, side, H) at internal centers.
For internal centers both paths run near-to-far, hence exchange preserves the frame. -/
structure Config (n : Nat) where
  nearHand : Bool
  farHand : Bool
  left : Fin n → Bool
  right : Fin n → Bool

def exchange {n : Nat} (x : Config n) : Config n :=
  ⟨!x.nearHand, !x.farHand, x.right, x.left⟩

def opposite {n : Nat} (w : Fin n → Bool) : Fin n → Bool := fun i => !w i

def mirror {n : Nat} (x : Config n) : Config n :=
  ⟨!x.nearHand, !x.farHand, opposite x.left, opposite x.right⟩

def Isomer {n : Nat} (x y : Config n) : Prop :=
  ∃ f : Relabel n, y = if switched f then exchange x else x

theorem isomer_iff {n : Nat} (x y : Config n) :
    Isomer x y ↔ y = x ∨ y = exchange x := by
  constructor
  · rintro ⟨f, h⟩
    cases e : switched f <;> simp [e] at h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨choose n false, by simp⟩
    · exact ⟨choose n true, by simp⟩

/-- Exactly the complementary word pairs have a representative in their own
mirror orbit. Both endpoint hands are forced by the same exchange. -/
theorem mirror_iff {n : Nat} (x : Config n) :
    Isomer x (mirror x) ↔ x.right = opposite x.left := by
  rw [isomer_iff]
  constructor
  · rintro (h | h)
    · have he := congrArg Config.nearHand h
      cases e : x.nearHand <;> simp [mirror, e] at he
    · exact (congrArg Config.left h).symm
  · intro h
    right
    obtain ⟨a,b,l,r⟩ := x
    change r = opposite l at h
    subst r
    simp only [mirror, exchange, Config.mk.injEq, true_and]
    funext i
    simp [opposite]

/-- Normal representatives have near hand false. Their other pole hand retains
the relative endpoint parity and their words have a unique order. -/
abbrev Normal (n : Nat) := Bool × (Fin n → Bool) × (Fin n → Bool)

def normal {n : Nat} (x : Config n) : Normal n :=
  if x.nearHand then (!x.farHand, x.right, x.left) else (x.farHand, x.left, x.right)

def representative {n : Nat} (z : Normal n) : Config n :=
  ⟨false, z.1, z.2.1, z.2.2⟩

theorem normal_representative {n : Nat} (z : Normal n) : normal (representative z) = z := by
  rfl

theorem normal_iff {n : Nat} (x y : Config n) : normal x = normal y ↔ Isomer x y := by
  rw [isomer_iff]
  obtain ⟨a,b,l,r⟩ := x
  obtain ⟨c,d,p,q⟩ := y
  cases a <;> cases c <;> cases b <;> cases d <;> simp [normal, exchange, eq_comm, and_comm]

theorem orbit_count (n : Nat) : Fintype.card (Normal n) = 2 * (2^n * 2^n) := by
  simp [Fintype.card_prod]

def Achiral (n : Nat) := {z : Normal n // Isomer (representative z) (mirror (representative z))}

def achiralEquiv (n : Nat) : Achiral n ≃ Bool × (Fin n → Bool) where
  toFun := fun z => (z.val.1, z.val.2.1)
  invFun := fun (b,w) => ⟨(b,w,opposite w), (mirror_iff _).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨b,l,r⟩,h⟩
    have e : r = opposite l := (mirror_iff _).mp h
    subst r
    rfl
  right_inv := fun _ => rfl

theorem achiral_count (n : Nat) : Nat.card (Achiral n) = 2 * 2^n := by
  rw [Nat.card_congr (achiralEquiv n), Nat.card_eq_fintype_card]
  simp [Fintype.card_prod]

end TwoArcs

/-- Local port transports cover a graph by pieces. On each piece a witness specifies the
image vertex and local permutation sign. A global signed assignment extends some admissible
witness on every piece exactly when witnesses can be chosen to agree on every intersection.
Admissibility carries the local edge and frame requirements of the application. -/
theorem signed_gluing_iff {ι α β : Type*} {W : ι → Type*}
    (piece : ι → Set α) (cover : ∀ v, ∃ i, v ∈ piece i)
    (allowed : (i : ι) → W i → Prop) (image : (i : ι) → W i → α → β × Bool) :
    (∃ g : α → β × Bool, ∀ i, ∃ w, allowed i w ∧ ∀ v ∈ piece i, g v = image i w v) ↔
      ∃ w : (i : ι) → W i, (∀ i, allowed i (w i)) ∧
        ∀ i j v, v ∈ piece i → v ∈ piece j → image i (w i) v = image j (w j) v := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    choose w hw he using hg
    exact ⟨w, hw, fun i j v hi hj => (he i v hi).symm.trans (he j v hj)⟩
  · rintro ⟨w, hw, he⟩
    choose owner membership using cover
    exact ⟨fun v => image (owner v) (w (owner v)) v, fun i =>
      ⟨w i, hw i, fun v hv => he _ i v (membership v) hv⟩⟩

/-- A family of local signed comparisons may admit identity, exchange, both, or
neither. A simultaneous choice exists precisely when every pair of requirements
admits one common choice. The index type may be empty or infinite. -/
theorem common_binary_witness_iff {ι : Type*} (allowed : ι → Bool → Prop) :
    (∃ b, ∀ i, allowed i b) ↔ ∀ i j, ∃ b, allowed i b ∧ allowed j b := by
  classical
  constructor
  · rintro ⟨b, h⟩ i j
    exact ⟨b, h i, h j⟩
  · intro hp
    by_cases h : ∀ i, allowed i false
    · exact ⟨false, h⟩
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      refine ⟨true, fun j => ?_⟩
      obtain ⟨b, hbi, hbj⟩ := hp i j
      cases b
      · exact False.elim (hi hbi)
      · exact hbj

/-- Individually valid restrictions can demand opposite actions on the same boundary. -/
theorem incompatible_local_witnesses :
    (∀ i : Bool, ∃ b : Bool, b = i) ∧ ¬(∃ b : Bool, ∀ i : Bool, b = i) := by
  decide

end TetraStereo.Combinatorics.AnchoredRingExchange
