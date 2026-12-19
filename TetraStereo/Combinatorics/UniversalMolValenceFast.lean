import TetraStereo.Combinatorics.UniversalChoiceProgram

/-! # Direct check of rational coordinates before exact root isolation -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Fast
open Universal Universal.Cell Universal.Choice Polynomial

def code (q : ℚ) : RootCode := ([-q,1],0)

theorem code_spec (q : ℚ) : Represents (code q) q := by
  have nonzero : readCoeffs [-q,1] ≠ 0 := by
    intro h
    have a := congrArg (fun f : Polynomial ℚ => f.coeff 1) h
    simp [readCoeffs] at a
  have roots : realRoots [-q,1] = {(q : ℝ)} := by
    ext t
    simp only [mem_realRoots,nonzero,ne_eq,not_false_eq_true,true_and,Finset.mem_singleton]
    simp [readCoeffs]
    constructor <;> intro h <;> linarith
  simp [Represents,code,rootRank,roots]

variable {α : Type} [DecidableEq α]

def pack (xs : List α) (q : α → ℚ) : Record α :=
  xs.map fun i => (i,code (q i))

def unpack (r : Record α) (i : α) : ℚ :=
  match r.find? (fun t => t.1 == i) with
  | some (_,a::_,_) => -a
  | _ => 0

omit [DecidableEq α] in
theorem states (xs : List α) (q : α → ℚ) :
    States (pack xs q) (fun i => ↑(q i)) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact code_spec _

/-- Do not trust any extracted rational until the entire encoded list
including root indices agrees with the canonical form. -/
def accept (xs : List α) (f : Formula α) (r : Record α) : Bool :=
  let q := unpack r
  if r = pack xs q then f.check q else verify xs f r

def pick (xs : List α) (f : Formula α) (q : α → ℚ) :=
  if f.check q then some (pack xs q) else extract xs f

variable {xs : List α} (full : ∀ i, i ∈ xs)
include full

theorem verify_pack (f : Formula α) (q : α → ℚ) :
    verify xs f (pack xs q) = true ↔ f.check q = true := by
  have tags : (pack xs q).map Prod.fst = xs := by simp [pack,Function.comp_def]
  rw [verify_iff full, Formula.check_iff]
  constructor
  · rintro ⟨_,x,hx,fit⟩
    rw [← hx.unique (states xs q) (by rwa [tags])]
    exact fit
  exact fun fit => ⟨tags,_,states xs q,fit⟩

theorem accept_eq (f : Formula α) (r : Record α) :
    accept xs f r = verify xs f r := by
  unfold accept
  dsimp only
  split
  · next h =>
    conv => rhs; rw [h]
    exact Bool.eq_iff_iff.mpr (verify_pack full f _).symm
  rfl

theorem pick_none (f : Formula α) (q : α → ℚ) :
    pick xs f q = none ↔ ¬f.Sat := by
  unfold pick
  split
  · next h =>
    have sat : f.Sat := ⟨_, (Formula.check_iff ..).mp h⟩
    simp [sat]
  exact extract_none full _

theorem verified {f : Formula α} {q : α → ℚ} {r : Record α}
    (h : pick xs f q = some r) : verify xs f r = true := by
  unfold pick at h
  split at h
  · next yes =>
    obtain rfl := Option.some.inj h
    exact (verify_pack full f _).mpr yes
  exact extract_verified full h

assert_kernel_only code_spec
assert_kernel_only states
assert_kernel_only verify_pack
assert_kernel_only accept_eq
assert_kernel_only pick_none
assert_kernel_only verified
end TetraStereo.Combinatorics.UniversalStereo.Valence.Fast
