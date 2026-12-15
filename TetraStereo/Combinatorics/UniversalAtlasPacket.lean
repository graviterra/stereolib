import TetraStereo.Combinatorics.UniversalAtlasFixed
import TetraStereo.Combinatorics.UniversalAtlasLocal
import TetraStereo.Combinatorics.UniversalAtlasCast

/-!
# Four rows of real parameters for arbitrary ring systems

An entry is a row label with one squared distance per site. The row
list may be short when the affine span has small dimension. A packet
must reproduce every entry that it supplies, including repeated rows.
Partial observations, if any, are separate requirements. The input
list of stereochemical constraints may have arbitrary overlaps.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
variable {I α : Type}

structure Packet (I α : Type) where
  rows : List (I × (I → α))
  size : rows.length ≤ 4

variable [DecidableEq I] [Zero α]

def lookup (rows : List (I × (I → α))) (i j : I) : α :=
  match rows with
  | [] => 0
  | (a,f)::tail => if i = a then f j else lookup tail i j

def Packet.input (w : Packet I α) := lookup w.rows

omit [DecidableEq I] [Zero α] in
def Packet.Agrees (w : Packet I α) (D : I → I → α) :=
  ∀ r ∈ w.rows, ∀ j, r.2 j = D r.1 j

omit [DecidableEq I] [Zero α] in
def pack (rows : List I) (size : rows.length ≤ 4) (D : I → I → α) : Packet I α :=
  ⟨rows.map fun i => (i,D i),by simpa⟩

omit [DecidableEq I] [Zero α] in
theorem pack_agrees (rows : List I) (size : rows.length ≤ 4) (D : I → I → α) :
    (pack rows size D).Agrees D := by
  rintro r hr j
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem pack_rows (rows : List I) (size : rows.length ≤ 4) (D : I → I → α) :
    ∀ i ∈ rows, ∀ j, (pack rows size D).input i j = D i j := by
  intro i hi j
  change lookup (rows.map fun a => (a,D a)) i j = _
  clear size
  induction rows with
  | nil => contradiction
  | cons a tail ih =>
    rw [List.map_cons,lookup]
    split
    · rename_i e; rw [e]
    rename_i ne
    exact ih ((List.mem_cons.mp hi).resolve_left ne)

variable {xs : List I} {D : I → I → ℝ}

theorem compress (full : ∀ i, i ∈ xs) (o : I) (h : MetricPose D) :
    ∃ w : Packet I ℝ, w.Agrees D ∧ rebuild xs o w.input = D := by
  obtain ⟨rows,n,read⟩ := sparse full o h
  exact ⟨_,pack_agrees rows n D,read _ (pack_rows rows n D)⟩

theorem compressQ (full : ∀ i, i ∈ xs) (o : I) {B : I → I → ℚ} (h : MetricPose (liftQ B)) :
    ∃ w : Packet I ℚ, w.Agrees B ∧ rebuild xs o w.input = B := by
  obtain ⟨rows,n,read⟩ := sparse full o h
  refine ⟨_,pack_agrees rows n B,liftQ_injective ?_⟩
  rw [rebuild_cast]
  apply read
  intro i hi j
  exact congrArg (fun q : ℚ => (q:ℝ)) (pack_rows rows n B i hi j)

def ValidPacket (xs : List I) (o : I) (cs : List (Constraint I)) (w : Packet I ℝ) :=
  let T := rebuild xs o w.input
  w.Agrees T ∧ AtMost T cs 8

theorem packet_iff (full : ∀ i, i ∈ xs) (o : I) (cs : List (Constraint I))
    (obs : (I → I → ℝ) → Prop) :
    (∃ T, Global T cs ∧ obs T) ↔
      ∃ w : Packet I ℝ, ValidPacket xs o cs w ∧ obs (rebuild xs o w.input) := by
  constructor
  · rintro ⟨T,g,test⟩
    obtain ⟨p,d,inj,_⟩ := id g
    obtain ⟨w,ag,eq⟩ := compress full o (D := T) ⟨p,d,inj⟩
    exact ⟨w,by rw [ValidPacket,eq]; exact ⟨ag,fun ys _ => g.on ys⟩,eq.symm ▸ test⟩
  rintro ⟨w,⟨_,all⟩,ok⟩
  exact ⟨_,(eight_iff full).mpr all,ok⟩

theorem packet_compile (full : ∀ i, i ∈ xs) (o : I) (cs : List (Constraint I)) :
    (compile xs cs).Sat ↔ ∃ w : Packet I ℝ, ValidPacket xs o cs w := by
  rw [completion_iff full]
  simpa only [eight_iff full,and_true] using packet_iff full o cs (fun _ => True)

assert_kernel_only pack_rows
assert_kernel_only compress
assert_kernel_only compressQ
assert_kernel_only packet_iff
assert_kernel_only packet_compile
end TetraStereo.Combinatorics.UniversalStereo.Atlas
