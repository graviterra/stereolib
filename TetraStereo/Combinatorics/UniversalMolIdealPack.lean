import TetraStereo.Combinatorics.UniversalMolIdealDisk

/-!
# One vector per Z and one per maximal nonempty E run

For an open chain, pass two endpoint single directions and the desired
displacement. Internal vectors index the compressed list, never the
original atom count. This copy of the relation also permits closed chains.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace

inductive Chunk where
  | bend
  | run (extra : ℕ)
  deriving Repr, DecidableEq

def restore : List Chunk → List Geometry
  | [] => []
  | .bend :: cs => .Z :: restore cs
  | .run k :: cs => List.replicate (k+1) .E ++ restore cs

def prependE : List Chunk → List Chunk
  | .run k :: cs => .run (k+1) :: cs
  | cs => .run 0 :: cs

def pack : List Geometry → List Chunk
  | [] => []
  | .Z :: gs => .bend :: pack gs
  | .E :: gs => prependE (pack gs)

theorem prepend_restore (cs : List Chunk) :
    restore (prependE cs) = .E :: restore cs := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> simp [prependE,restore,List.replicate_succ]

theorem roundtrip (gs : List Geometry) : restore (pack gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [pack,prepend_restore,restore,ih]

def endsRun : List Chunk → ℕ
  | .run _ :: _ => 0
  | _ => 1

private theorem budget (gs : List Geometry) :
    (pack gs).length + endsRun (pack gs) ≤ 2*gs.count .Z + 1 ∧
    (pack gs).length ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    cases g with
    | Z =>
      have := Nat.zero_le (endsRun (pack gs))
      simp [pack,endsRun]
      omega
    | E =>
      simp [pack]
      cases h : pack gs with
      | nil => simp [prependE,endsRun]
      | cons c cs =>
        rw [h] at ih
        cases c <;> simp [prependE,endsRun] at ih ⊢ <;> omega

theorem width (gs : List Geometry) :
    (pack gs).length ≤ min gs.length (2 * gs.count .Z + 1) := by
  have := budget gs
  omega

noncomputable section
variable {s d : ℝ} {a b r : V}

/-- Each step reads just one new vector. It is the next single
direction at a bend, and the total transverse residual at a run. -/
def Accept (s d : ℝ) : (cs : List Chunk) → (Fin cs.length → V) → V → V → V → Prop
  | [], _, u, v, x => u = v ∧ x = 0
  | .bend :: cs, bank, u, v, x =>
    Turn u (bank 0) ∧
    Accept s d cs (fun i => bank i.succ) (bank 0) v (x-step s d u (u+bank 0))
  | .run k :: cs, bank, u, v, x =>
    UnitDir u ∧ DiskTest d u (k+1) (bank 0) ∧
    Accept s d cs (fun i => bank i.succ) u v (x-(advance s d (k+1) u + bank 0))

theorem accepts (s d : ℝ) (hd : 0 < d) (cs : List Chunk) (a b r : V) :
    (∃ f, Accept s d cs f a b r) ↔ Walk s d (restore cs) a b r := by
  induction cs generalizing a r with
  | nil => simp [Accept,restore,walk_nil]
  | cons c cs ih =>
    cases c with
    | bend =>
      rw [restore,walk_cons]
      constructor
      · rintro ⟨f,h⟩
        rw [Accept] at h
        obtain ⟨⟨ha,hv,t⟩,tail⟩ := h
        exact ⟨_,f 0,_,(frameZ ..).mpr ⟨ha,hv,t,rfl⟩,(ih ..).mp ⟨_,tail⟩,by abel⟩
      · rintro ⟨t,v,y,fr,w,rfl⟩
        obtain ⟨ha,hv,e,rfl⟩ := (frameZ ..).mp fr
        obtain ⟨f,hf⟩ := (ih ..).mpr w
        refine ⟨Fin.cons v f,?_⟩
        simp only [Accept,Fin.cons_zero,Fin.cons_succ,add_sub_cancel_left]
        exact ⟨⟨ha,hv,e⟩,hf⟩
    | run k =>
      rw [restore,append]
      constructor
      · rintro ⟨f,h⟩
        rw [Accept] at h
        obtain ⟨hu,dk,tail⟩ := h
        refine ⟨a,advance s d (k+1) a + f 0,_,?_,(ih ..).mp ⟨_,tail⟩,by abel⟩
        rw [disk_polynomial s d hd,add_sub_cancel_left]
        exact ⟨rfl,.inr hu,dk⟩
      · rintro ⟨v,x,y,fr,w,rfl⟩
        obtain ⟨rfl,hu,dk⟩ := (disk_polynomial s d hd ..).mp fr
        obtain ⟨f,hf⟩ := (ih ..).mpr w
        refine ⟨Fin.cons (x-advance s d (k+1) v) f,?_⟩
        simp only [Accept,Fin.cons_zero,Fin.cons_succ]
        exact ⟨hu.resolve_left (by omega),dk,by convert hf using 1; abel⟩

theorem packed (s d : ℝ) (hd : 0 < d) (gs : List Geometry) (a b r : V) :
    (∃ f, Accept s d (pack gs) f a b r) ↔ Walk s d gs a b r := by
  rw [accepts s d hd,roundtrip]

assert_kernel_only prepend_restore
assert_kernel_only roundtrip
assert_kernel_only width
assert_kernel_only accepts
assert_kernel_only packed

end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
