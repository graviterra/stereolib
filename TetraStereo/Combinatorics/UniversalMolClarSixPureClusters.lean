import TetraStereo.Combinatorics.UniversalMolClarSixPureFlux
import TetraStereo.Combinatorics.UniversalMolClarSixKernel

/-! # Separating the 36 clusters of 39 signed trades

A small separating function of the doubled drawing uses just
seven right vertices and the sums of their two partner indices.
Neither injectivity outside this table nor a census of simple
drawings is needed.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Six.Pure Packed Columns Matching
open scoped Classical
noncomputable section

abbrev Drawing50 := Drawing G.edge
abbrev Double50 := Double G.edge
abbrev Signs := Fin 39

def graph (j : Signs) (b : Bool) : Double50 :=
  if b then duo ⟨_,(trade_legal j).r⟩ ⟨_,(trade_legal j).s⟩
  else duo ⟨_,(trade_legal j).p⟩ ⟨_,(trade_legal j).q⟩

def side (j : Signs) (b : Bool) := if b then (witnesses j).right else (witnesses j).left

def one (s : Side) := row 24 5 s.p
def two (s : Side) := row 24 5 s.q

theorem represents {p q : Drawing50} {j : Signs} {b : Bool} :
    duo p q = graph j b ↔ SamePair p.val q.val (one (side j b)) (two (side j b)) := by
  have d := trade_matches j
  unfold graph
  cases b
  · rw [if_neg (by decide),same_iff]
    have a : (trade j).p.toFun = one (side j false) := funext fun i => (d i).1
    have c : (trade j).q.toFun = two (side j false) := funext fun i => (d i).2.1
    exact iff_of_eq (congrArg₂ (SamePair p.val q.val) a c)
  rw [if_pos rfl,same_iff]
  have a : (trade j).r.toFun = one (side j true) := funext fun i => (d i).2.2.1
  have c : (trade j).s.toFun = two (side j true) := funext fun i => (d i).2.2.2
  exact iff_of_eq (congrArg₂ (SamePair p.val q.val) a c)

def mark : Signs → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

def tag (f g : Idx → Idx) :=
  ([4,6,8,14,15,18,19] : List Idx).foldr (fun i z => (f i).val + (g i).val + 64*z) 0

def decode (t : ℕ) :=
  (0x1000000c81b0007c100000000000000001900000704000000000000000000000600000000000000000000000001400000038000001200000000000000000000b00000058c80000f7c000000001c00000000001700000040000000000800000000000000000000000500300000000028000024001300000000000000000000000068000050000000e0005400006000000000000000000000000160000003c00000003400000000000000800000070002804402400000000000060000003400000050000040000000006c04c000000000000000000064000000000000000000001500000000000000000000000000000000000000000800000048c00000000000000000000400038000000009e8c001d88070084000000000000068000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000300b44001e8c001d880000840000340000017000000
    >>> (6 * (t % 465))) % 64

set_option maxRecDepth 4096 in
theorem marks : ∀ (j : Signs) (b : Bool),
    decode (tag (one (side j b)) (two (side j b))) = mark j := by decide +kernel

theorem tag_same {f g h k : Idx → Idx} (s : SamePair f g h k) : tag f g = tag h k := by
  have t : (fun i z => (f i).val + (g i).val + 64*z) =
      (fun i z => (h i).val + (k i).val + 64*z) := by
    funext i z
    rcases s i with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,Nat.add_comm]
  unfold tag
  rw [t]

theorem separated (j : Signs) (b : Bool) (i : Signs) (v : Bool)
    (e : graph j b = graph i v) : mark j = mark i := by
  obtain ⟨⟨p,q⟩,x,y,f⟩ := (graph j b).property
  have g : duo ⟨p,x⟩ ⟨q,y⟩ = graph j b := Subtype.ext f
  rw [←marks j b,←marks i v,←tag_same (represents.mp g),
    ←tag_same (represents.mp (g.trans e))]

assert_kernel_only separated
end
end TetraStereo.Clar.Patch50.Rigidity
