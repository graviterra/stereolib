import TetraStereo.Combinatorics.UniversalMolPortNecklace
import TetraStereo.Combinatorics.UniversalMolPortFive

/-!
# One series-parallel description for the assignment set and the valences

Each path introduces fresh interior vertices. Series identifies just the
exit of the first network and the entry of the second. Parallel identifies
the two pairs of like terminals. Closing a nonempty chain adds the degrees
of the last exit and first entry. An empty chain is one isolated vertex.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

namespace Wire

variable {A I : Type}

inductive Piece (A : Type) where
  | leg (a : A × Bool) (rest : Word A)
  | across (x y : Piece A)
  | along (x y : Piece A)

namespace Piece

def eval (p : System A I) : Piece A → Cable I
  | .leg a w => path p (a::w)
  | .across x y => parallel (x.eval p) (y.eval p)
  | .along x y => series (x.eval p) (y.eval p)

def size : Piece A → ℕ
  | .leg _ w => w.length + 1
  | .across x y | .along x y => x.size + y.size

def entry : Piece A → ℕ
  | .leg _ _ => 1
  | .across x y => x.entry + y.entry
  | .along x _ => x.entry

def exit : Piece A → ℕ
  | .leg _ _ => 1
  | .across x y => x.exit + y.exit
  | .along _ y => y.exit

def interior : Piece A → List ℕ
  | .leg _ w => List.replicate w.length 2
  | .across x y => x.interior ++ y.interior
  | .along x y => (x.exit + y.entry) :: (x.interior ++ y.interior)

end Piece

def unitBlock (a : A × Bool) (w : Word A) : Piece A :=
  let guard := Piece.leg a [(a.1,!a.2)]
  .along (.across (.leg a w) guard) guard

def layout : List (Word A) → List (Piece A)
  | [] => []
  | []::ws => layout ws
  | (a::w)::ws => unitBlock a w :: layout ws

def assemble (p : System A I) : List (Piece A) → Cable I
  | [] => direct some
  | x::xs => series (x.eval p) (assemble p xs)

def joinDegrees (first last : ℕ) : List (Piece A) → List ℕ
  | [] => [last + first]
  | x::xs => (last + x.entry) :: (x.interior ++ joinDegrees first x.exit xs)

def degrees : List (Piece A) → List ℕ
  | [] => [0]
  | x::xs => x.interior ++ joinDegrees x.entry x.exit xs

theorem assemble_layout (p : System A I) (ws : List (Word A)) :
    assemble p (layout ws) = chain p ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => exact ih
    | cons a v => rw [layout,assemble,chain,ih]; rfl

theorem layout_size (ws : List (Word A)) :
    ((layout ws).map Piece.size).sum = edges ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => exact ih
    | cons a v => rw [layout,List.map_cons,List.sum_cons,ih,edges]; rfl

theorem layout_exact (ws : List (Word A)) (nonempty : ∀ w ∈ ws, w ≠ []) :
    ((layout ws).map Piece.size).sum = (ws.map List.length).sum + 4*ws.length := by
  rw [layout_size]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => exact (nonempty [] List.mem_cons_self rfl).elim
    | cons a v =>
      rw [edges,ih (fun w m => nonempty w (List.mem_cons_of_mem _ m))]
      simp only [List.map_cons,List.sum_cons,List.length_cons,check,List.length_nil]
      omega

private theorem internals (a : A × Bool) (v : Word A) :
    ∀ d ∈ (unitBlock a v).interior, d = 2 ∨ d = 3 := by
  simp [unitBlock,Piece.interior,Piece.exit,Piece.entry,List.mem_replicate]
  grind

private theorem joints (ws : List (Word A)) :
    ∀ d ∈ joinDegrees 2 1 (layout ws), d = 2 ∨ d = 3 := by
  induction ws with
  | nil => simp [joinDegrees,layout]
  | cons w ws ih =>
    cases w with
    | nil => exact ih
    | cons a v =>
      rw [layout,joinDegrees,List.forall_mem_cons,List.forall_mem_append]
      exact ⟨.inr rfl,internals a v,ih⟩

theorem subcubic (ws : List (Word A)) : ∀ d ∈ degrees (layout ws), d ≤ 3 := by
  induction ws with
  | nil => simp [degrees,layout]
  | cons w ws ih =>
    cases w with
    | nil => exact ih
    | cons a v =>
      rw [layout,degrees,List.forall_mem_append]
      exact ⟨fun d m => by have := internals a v d m; omega,
        fun d m => by have := joints ws d m; omega⟩


/-- The same pieces determine both vertex degrees and the assignment set. -/
def closed (p : System A I) (xs : List (Piece A)) := Σ i : I, assemble p xs i i

theorem closed_count [Fintype I] [DecidableEq I] (p : System A I) (ws : List (Word A)) :
    Nat.card (closed p (layout ws)) = trace p ws := by
  unfold closed
  rw [assemble_layout]
  exact ring_count p ws

theorem five_rings [Fintype I] [DecidableEq I] (p q : System A I)
    (n : Fintype.card I ≤ 4298) :
    (∀ ws, Joint.Short (Fintype.card I) 5 ws →
      (∀ d ∈ degrees (layout ws), d ≤ 3) →
      Nat.card (closed p (layout ws)) = Nat.card (closed q (layout ws))) ↔
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  rw [← five_iff p q n]
  simp only [closed_count]
  exact ⟨fun h ws s => h ws s (subcubic ws),fun h ws s _ => h ws s⟩

assert_kernel_only closed_count
assert_kernel_only five_rings
assert_kernel_only assemble_layout
assert_kernel_only layout_size
assert_kernel_only layout_exact
assert_kernel_only subcubic

end Wire
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

