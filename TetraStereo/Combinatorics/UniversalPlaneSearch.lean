import TetraStereo.Combinatorics.UniversalPlaneLocal
import TetraStereo.Combinatorics.UniversalContactParityTable

/-!
# Searching only the remaining orientation representatives

Each parity row stores a representative label and an offset. Search
only representatives visible at positive heights in residual requests.
All list reads are charged. A local template uses a cache of at most
four sign readings and at most six radical extensions.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open Universal.Flip.Fan HexagonCage.Runtime Atlas
variable {I : Type} [DecidableEq I]

abbrev Word (I : Type) := List (I × Bool)

def bitM (w : Word I) (i : I) :=
  (first w fun z => unitOp (decide (i = z.1))).localOp fun a => (a.map Prod.snd).getD false

def bits (w : Word I) (i : I) := (bitM w i).out

theorem bitM_steps (w : Word I) (i : I) : (bitM w i).steps = 2*w.length+2 := by
  simp only [bitM,first,Meter.localOp,unitOp,cells_const,loop]
  omega

theorem cached (xs : List I) (f : I → Bool) (i : I) (hi : i ∈ xs) :
    bits (xs.map fun j => (j,f j)) i = f i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : i = a
    · subst i
      simp [bits,bitM,first,Meter.localOp,unitOp]
    simpa [bits,bitM,first,Meter.localOp,unitOp,e] using ih ((List.mem_cons.mp hi).resolve_left e)

def branchM (test : Word I → Meter Bool) : List I → Word I → Meter Bool
  | [], w => test w
  | i::is, w =>
    let run := fun b => (unitOp ((i,b)::w)).next (branchM test is)
    (run false).or (run true)

omit [DecidableEq I] in
theorem branchM_spec (test : Word I → Meter Bool) (xs : List I) (w : Word I) :
    (branchM test xs w).out = true ↔
      ∃ bs : Word I, bs.map Prod.fst = xs.reverse ∧ (test (bs ++ w)).out = true := by
  induction xs generalizing w with
  | nil => simp [branchM]
  | cons i xs ih =>
    have step (b : Bool) (h : (branchM test xs ((i,b)::w)).out = true) :
        ∃ bs : Word I, bs.map Prod.fst = (i::xs).reverse ∧ (test (bs ++ w)).out = true := by
      obtain ⟨v,e,a⟩ := (ih _).mp h
      exact ⟨v ++ [(i,b)],by simp [e],by simpa using a⟩
    simp only [branchM,Meter.or,Meter.both,Meter.next,unitOp,Bool.or_eq_true]
    constructor
    · exact fun h => h.elim (step false) (step true)
    rintro ⟨v,e,a⟩
    have rev := congrArg List.reverse e
    rw [← List.map_reverse,List.reverse_reverse] at rev
    cases h : v.reverse with
    | nil => simp [h] at rev
    | cons p t =>
      rw [h,List.map_cons,List.cons.injEq] at rev
      have de : v = t.reverse ++ [p] := by simpa using congrArg List.reverse h
      have ok : (branchM test xs (p::w)).out = true :=
        (ih _).mpr ⟨t.reverse,by simp [rev.2],by simpa [de] using a⟩
      obtain ⟨j,b⟩ := p
      change j = i ∧ _ at rev
      obtain ⟨rfl,_⟩ := rev
      cases b
      · exact Or.inl ok
      exact Or.inr ok

omit [DecidableEq I] in
theorem branchM_steps (test : Word I → Meter Bool) (xs : List I) (w : Word I) (k : ℕ)
    (h : ∀ v, v.length = xs.length+w.length → (test v).steps ≤ k) :
    (branchM test xs w).steps + 5 ≤ 2^xs.length * (k+5) := by
  induction xs generalizing w with
  | nil => simpa [branchM] using h w (by simp)
  | cons i xs ih =>
    have bound (b) := ih ((i,b)::w) (fun v e => h v (by simp at e ⊢; omega))
    simp only [branchM,Meter.or,Meter.both,Meter.next,unitOp,List.length_cons,pow_succ,
      mul_comm _ 2,mul_assoc]
    have a := bound true
    have b := bound false
    omega

assert_kernel_only cached
assert_kernel_only branchM_spec
assert_kernel_only branchM_steps
end TetraStereo.Combinatorics.UniversalStereo.Plane
