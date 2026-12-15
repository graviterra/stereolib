import TetraStereo.Combinatorics.UniversalTally
import TetraStereo.Combinatorics.UniversalIndex
import TetraStereo.Combinatorics.UniversalPolyRem
import TetraStereo.Combinatorics.UniversalSample

/-!
# Symbolic signed root queries and existence for a conjunction

Every branch decreases the available denominator length. A zero
leading coefficient discards a slot. Otherwise a sign-preserving
pseudo-remainder and index reciprocity give a strictly shorter divisor.
-/

namespace TetraStereo.Combinatorics.Universal
open Polynomial UniversalIndex
variable {α : Type}

def indexAux : ℕ → UP α → UP α → Branch α ℤ
  | 0, _, _ => .leaf 0
  | k+1, n, d =>
    Branch.guardZero (UP.lead d) (fun _ => indexAux k n d.dropLast)
      (fun _ =>
       let r := UP.pack (UP.rem n d)
       let z := UP.times r d
       let delta := Branch.combine (· - ·) (UP.endSign z true) (UP.endSign z false)
       Branch.combine (· - ·) delta (indexAux k d r))

theorem read_indexAux (ρ : α → ℝ) (k : ℕ) (n d : UP α) (h : d.length ≤ k) :
    (indexAux k n d).read ρ = index (UP.spec ρ n) (UP.spec ρ d) := by
  induction k generalizing n d with
  | zero =>
    have hd : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hd,indexAux]
  | succ k ih =>
    rw [indexAux,Branch.read_guardZero]
    split
    next hz =>
      rw [ih _ _ (by simp only [List.length_dropLast];omega),UP.spec_dropLast ρ d hz]
    next hn =>
      have hr := UP.rem_length n d (UP.length_pos ρ d hn)
      rw [Branch.read_combine,Branch.read_combine,UP.read_endSign,UP.read_endSign,
        UP.spec_times,ih _ _ (by rw [UP.pack_length];omega),← reciprocity,add_sub_cancel_right,UP.spec_pack]
      obtain ⟨s,hs,q,hq⟩ := UP.spec_rem ρ n d hn
      rw [hq, UniversalIndex.replace _ _ _ _ hs]

def rootQuery (f : UP α) : Query α := fun g =>
  indexAux f.length (UP.times (UP.deriv f) g) f

theorem read_rootQuery (ρ : α → ℝ) (f g : UP α) :
    (rootQuery f g).read ρ =
      2 * ∑ x ∈ (UP.spec ρ f).roots.toFinset, sign ((UP.spec ρ g).eval x) := by
  rw [rootQuery,read_indexAux ρ _ _ _ le_rfl,UP.spec_times,UP.spec_deriv]
  by_cases h : UP.spec ρ f = 0
  · simp [h]
  exact sturm_tarski _ _ h

def witness (ps : Conditions α) : Formula α :=
  .or (endMatch ps false) (.or (endMatch ps true)
    ((supportProduct ps).choose (fun f =>
      .or (rootMatch (rootQuery f) ps) (rootMatch (rootQuery (UP.deriv f)) ps))))

theorem witness_iff (ρ : α → ℝ) (ps : Conditions α) :
    (witness ps).Holds ρ ↔ ∃ x, matchAt ρ ps x := by
  let f := (supportProduct ps).read ρ
  have h := support_spec ρ ps
  have hs := sample_iff (ps.map fun p => (UP.spec ρ p.1,p.2)) (UP.spec ρ f) h.1
    (by simpa only [List.forall_mem_map] using h.2)
  simp only [List.forall_mem_map] at hs
  simp only [witness,Formula.Holds,endMatch_iff,Branch.holds_choose,
    rootMatch_iff ρ _ _ (read_rootQuery ρ _),UP.spec_deriv,matchAt]
  exact hs.symm

assert_kernel_only read_indexAux
assert_kernel_only read_rootQuery
assert_kernel_only witness_iff
end TetraStereo.Combinatorics.Universal
