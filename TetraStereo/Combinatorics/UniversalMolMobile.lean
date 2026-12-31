import TetraStereo.OneCenter.ChemistrySemantics
import TetraStereo.KernelOnly
import Mathlib.Data.List.Nodup

/-!
# Exact size of the lightweight transfer list

Every donor is an acceptor under the encoded policy. The donor's own
index is excluded once. These records are bookkeeping possibilities,
without any test that a transfer is chemically accessible.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Mobile
open OneCenter

def slots (f : AtomSpec → Bool) (i : ℕ) (xs : List AtomSpec) : List ℕ :=
  (enumerateFrom i xs).filterMap fun ia => if f ia.2 then some ia.1 else none

theorem lower (f : AtomSpec → Bool) (i j : ℕ) (xs : List AtomSpec)
    (h : j ∈ slots f i xs) : i ≤ j := by
  induction xs generalizing i with
  | nil => simp [slots,enumerateFrom] at h
  | cons a as ih =>
    cases e : f a <;> simp [slots,enumerateFrom,e] at h
    · exact le_trans (Nat.le_succ i) (ih _ (by simpa [slots] using h))
    · rcases h with rfl | h
      · exact le_rfl
      exact le_trans (Nat.le_succ i) (ih _ (by simpa [slots] using h))

theorem unique (f : AtomSpec → Bool) (i : ℕ) (xs : List AtomSpec) :
    (slots f i xs).Nodup := by
  induction xs generalizing i with
  | nil => simp [slots,enumerateFrom]
  | cons a as ih =>
    have no : i ∉ slots f (i+1) as := fun h => Nat.not_succ_le_self _ (lower f _ _ as h)
    specialize ih (i+1)
    cases e : f a <;> simp only [slots,enumerateFrom,List.filterMap_cons,e] at * <;>
      simp_all

theorem sub (xs : List AtomSpec) (i : ℕ) :
    slots AtomSpec.mobileHydrogenDonor i xs ⊆ slots AtomSpec.mobileHydrogenAcceptor i xs := by
  intro j hj
  obtain ⟨⟨k,a⟩,mem,h⟩ := List.mem_filterMap.mp hj
  refine List.mem_filterMap.mpr ⟨(k,a),mem,?_⟩
  change (if a.mobileHydrogenDonor then some k else none) = some j at h
  change (if a.mobileHydrogenAcceptor then some k else none) = some j
  have eq : a.mobileHydrogenDonor = (a.explicitHydrogens > 0 && a.mobileHydrogenAcceptor) := rfl
  rw [eq] at h
  split at h
  next yes => simp only [Bool.and_eq_true] at yes; rw [yes.2]; exact h
  contradiction

private def move (i j : ℕ) : Option TautomerMove :=
  if i = j then none else some ⟨.mobileHydrogenTransfer,i,j⟩

private theorem skip (i : ℕ) (xs : List ℕ) (h : i ∉ xs) :
    (xs.filterMap (move i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at h
    simp [move,h.1] at *
    exact ih h

private theorem row (i : ℕ) (xs : List ℕ) (nd : xs.Nodup) (h : i ∈ xs) :
    (xs.filterMap (move i)).length + 1 = xs.length := by
  induction xs with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : i = j
    · subst j
      have : move i i = none := by simp [move]
      simp [this,skip i js fresh]
    · have : move i j = some ⟨.mobileHydrogenTransfer,i,j⟩ := by simp [move,eq]
      have hj := ih tail ((List.mem_cons.mp h).resolve_left eq)
      simp only [List.filterMap_cons,this,List.length_cons]
      omega

theorem moves_length (d a : List ℕ) (nd : a.Nodup) (ha : d ⊆ a) :
    (tautomerMoves d a).length = d.length * (a.length-1) := by
  induction d with
  | nil => simp [tautomerMoves,listBind]
  | cons i is ih =>
    have h := row i a nd (ha (by simp))
    change (a.filterMap (move i) ++ tautomerMoves is a).length = _
    rw [List.length_append,ih (fun _ hx => ha (List.mem_cons_of_mem i hx)),List.length_cons,
      Nat.succ_mul]
    omega

theorem size (m : RawMolecule) :
    let t := tautomerNormalize m
    t.moves.length = t.mobileHydrogenDonors.length * (t.mobileHydrogenAcceptors.length - 1) :=
  moves_length _ _ (unique _ 0 m.atoms) (sub m.atoms 0)

theorem max_size (m : RawMolecule) :
    (tautomerNormalize m).moves.length ≤ m.atomCount * (m.atomCount-1) := by
  have le (f : AtomSpec → Bool) : (slots f 0 m.atoms).length ≤ m.atomCount := by
    have h (xs : List AtomSpec) (i : ℕ) : (enumerateFrom i xs).length = xs.length := by
      induction xs generalizing i with
      | nil => rfl
      | cons a as ih => simp [enumerateFrom,ih]
    exact (List.length_filterMap_le _ _).trans (h m.atoms 0).le
  exact (size m).le.trans (Nat.mul_le_mul (le AtomSpec.mobileHydrogenDonor)
    (Nat.sub_le_sub_right (le AtomSpec.mobileHydrogenAcceptor) 1))

def nh : AtomSpec := {element := .N, explicitHydrogens? := some 1}

theorem all_nh (m : RawMolecule) (n : ℕ) (h : m.atoms = List.replicate n nh) :
    (normalizeRawMolecule m).tautomer.moves.length = n * (n-1) := by
  have full (f : AtomSpec → Bool) (e : f nh = true) (k i : ℕ) :
      (slots f i (List.replicate k nh)).length = k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      specialize ih (i+1)
      simp [slots,List.replicate_succ,enumerateFrom,e] at ih ⊢
      exact ih
  have s := size m.normalizeUnspecifiedBonds
  refine s.trans ?_
  change (slots AtomSpec.mobileHydrogenDonor 0 m.atoms).length *
    ((slots AtomSpec.mobileHydrogenAcceptor 0 m.atoms).length - 1) = _
  rw [h,full AtomSpec.mobileHydrogenDonor rfl,full AtomSpec.mobileHydrogenAcceptor rfl]

assert_kernel_only moves_length
assert_kernel_only size
assert_kernel_only max_size
assert_kernel_only all_nh
end TetraStereo.Combinatorics.UniversalStereo.Mobile
