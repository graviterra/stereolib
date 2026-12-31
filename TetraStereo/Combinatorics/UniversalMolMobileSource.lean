import TetraStereo.Combinatorics.UniversalMolMobileState

/-!
# Linear strings forcing quadratic transfer output

Each member of this family is an input to the certified parser.
Writing the complete list explicitly takes at least one record per ordered
pair of distinct sites. This concerns the selected representation and
gives no lower bound for a geometry solver that skips this metadata.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Mobile
open OneCenter

def suffix : ℕ → List Char
  | 0 => ['1']
  | k+1 => '[' :: 'N' :: 'H' :: ']' :: suffix k

def src (k : ℕ) := String.ofList ("[NH]1[NH]".toList ++ suffix k)

theorem src_length (k : ℕ) : (src k).toList.length = 4*(k+2)+2 := by
  have h : (suffix k).length = 4*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [suffix,List.length_cons]; omega
  simp only [src,String.toList_ofList,List.length_append,h]
  change 9+(4*k+1) = _
  omega

theorem syntaxSuffix (k i f : ℕ) (h : k+2 ≤ f) :
    openSMILESSyntaxValidFuel f (suffix k) {currentPresent := true,atomsSeen := i} = true := by
  induction k generalizing f i with
  | zero =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f => exact ih (i+1) f (by omega)

theorem accepted (k : ℕ) : openSMILESSyntaxValid (src k) = true := by
  rw [openSMILESSyntaxValid,src_length]
  simp only [src,String.toList_ofList]
  rw [show 4*(k+2)+2+1 = (4*k+8)+3 by omega]
  exact syntaxSuffix k 2 (4*k+8) (by omega)

theorem suffix_state (k i f : ℕ) (h : k+2 ≤ f) :
    parseCharsFuel f (suffix k) (path i) = .ok (closed (i+k)) := by
  induction k generalizing i f with
  | zero =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    change (do
      let s ← (path i).handleRingDigit 1
      parseCharsFuel (u+1) [] s) = _
    rw [finish]
    rfl
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f =>
      change parseCharsFuel f (suffix k) ((path i).addAtom nh) = _
      rw [advance,ih _ _ (by omega),show i+1+k = i+k.succ by omega]

theorem full_state (k : ℕ) : parseChars (src k).toList {} = .ok (closed k) := by
  rw [parseChars,src_length]
  simp only [src,String.toList_ofList]
  rw [show 4*(k+2)+2+1 = (4*k+8)+3 by omega]
  change parseCharsFuel (4*k+8) (suffix k) (path 0) = _
  rw [suffix_state _ _ _ (by omega),Nat.zero_add]

theorem parse (k : ℕ) (pos : 0 < k) : parseOpenSMILES (src k) = .ok (cycle k) :=
  parseOpenSMILES_eq_ok_of _ _ _ (accepted k) (full_state k) (finalized k pos) (provenance k)

theorem attains (n : ℕ) (h : 3 ≤ n) :
    ∃ (s : String) (c : CertifiedChemistryNormalizationResult),
      s.toList.length = 4*n+2 ∧ parseAndNormalizeOpenSMILESCertified s = .ok c ∧
      c.result.parsed = cycle (n-2) ∧ c.result.parsed.atomCount = n ∧
      c.result.tautomer.moves.length = n*(n-1) := by
  obtain ⟨c,hc,hr⟩ := certified (n-2) (by omega)
  refine ⟨src (n-2),c,?_,?_,?_,?_,?_⟩
  · rw [src_length]; omega
  · simp only [parseAndNormalizeOpenSMILESCertified,parseAndNormalizeOpenSMILES,
      parse _ (by omega : 0 < n-2)]
    change (match (normalizeRawMolecule (cycle (n-2))).certify? with
      | some a => Except.ok a
      | none => Except.error "normalized molecule failed structural, valence, or Rule-2 mass admission") = _
    rw [hc]
  · rw [hr]
    exact stable _
  · rw [hr]
    change (cycle (n-2)).normalizeUnspecifiedBonds.atomCount = _
    rw [stable,count]; omega
  · rw [hr,(linear (n-2)).2.2.2.2,show n-2+2 = n by omega,show n-2+1 = n-1 by omega]

#guard src 1 == "[NH]1[NH][NH]1"
#guard match parseAndNormalizeOpenSMILESCertified (src 8) with
  | .ok c => c.result.tautomer.moves.length == 90
  | .error _ => false

assert_kernel_only src_length
assert_kernel_only accepted
assert_kernel_only full_state
assert_kernel_only parse
assert_kernel_only attains
end TetraStereo.Combinatorics.UniversalStereo.Mobile
