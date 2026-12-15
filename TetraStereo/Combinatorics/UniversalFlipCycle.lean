import TetraStereo.Combinatorics.UniversalFlipConeBase

/-!
# A triangulation for every labelled cycle

The fan at vertex 0 is listed in reverse construction order. Coning
each triangle over the same auxiliary label gives a tetrahedral tree.
Every cyclic edge, including the closing edge, occurs in a triangle.
Only the interior spokes are used to attach successive triangles.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

def wedge (n i : ℕ) (h : i ≤ n) : Tri (Fin (n+3)) :=
  ![0,⟨i+1,by omega⟩,⟨i+2,by omega⟩]

private def wedges (n : ℕ) : (m : ℕ) → m ≤ n → List (Tri (Fin (n+3)))
  | 0,h => [wedge n 0 h]
  | m+1,h => wedge n (m+1) h :: wedges n m (by omega)

/-- A cycle of length n+3, triangulated into n+1 faces. -/
def cycle (n : ℕ) : List (Tri (Fin (n+3))) := wedges n n le_rfl

private theorem wedges_ne_nil {n m : ℕ} (hm : m ≤ n) : wedges n m hm ≠ [] := by
  cases m <;> simp [wedges]

private theorem head_mem {n m : ℕ} (hm : m ≤ n) : wedge n m hm ∈ wedges n m hm := by
  cases m <;> simp [wedges]

private theorem mem_wedges {n m : ℕ} (hm : m ≤ n) (e : Tri (Fin (n+3))) :
    e ∈ wedges n m hm ↔ ∃ i, ∃ h : i ≤ n, i ≤ m ∧ e = wedge n i h := by
  induction m with
  | zero =>
    simp only [wedges,List.mem_singleton]
    constructor
    · exact fun eq => ⟨0,hm,le_rfl,eq⟩
    rintro ⟨i,h,le,rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero le
    rfl
  | succ m ih =>
    rw [wedges,List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,h,le,eq⟩)
      · exact ⟨_,hm,le_rfl,eq⟩
      exact ⟨i,h,by omega,eq⟩
    rintro ⟨i,h,le,rfl⟩
    rcases le.eq_or_lt with eq|lt
    · subst i; exact Or.inl rfl
    exact Or.inr ⟨i,h,by omega,rfl⟩

theorem mem_cycle_iff (n : ℕ) (e : Tri (Fin (n+3))) :
    e ∈ cycle n ↔ ∃ i, ∃ h : i ≤ n, e = wedge n i h := by
  rw [cycle,mem_wedges]
  exact ⟨fun ⟨i,h,_,eq⟩ => ⟨i,h,eq⟩,fun ⟨i,h,eq⟩ => ⟨i,h,h,eq⟩⟩

private theorem wedges_built {n m : ℕ} (hm : m ≤ n) :
    Tree.Built ((wedges n m hm).map cone) := by
  induction m with
  | zero =>
    rw [wedges,List.map_singleton]
    apply Tree.Built.root
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [cone,wedge,Fin.ext_iff] at eq ⊢
  | succ m ih =>
    have lt : m ≤ n := by omega
    rw [wedges,List.map_cons]
    refine Tree.Built.graft (ih lt) ⟨?_,?_⟩
    · intro f hf j
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
      obtain ⟨i,h,le,rfl⟩ := (mem_wedges lt e).mp he
      fin_cases j <;> simp [cone,wedge,Fin.ext_iff] <;> omega
    refine ⟨_,List.mem_map_of_mem (head_mem lt),![0,1,3],?_⟩
    intro j
    fin_cases j <;> rfl

theorem cycle_built (n : ℕ) : Tree.Built ((cycle n).map cone) := wedges_built le_rfl

theorem cycle_inj (n : ℕ) (e : Tri (Fin (n+3))) (h : e ∈ cycle n) :
    Function.Injective e := by
  obtain ⟨k,hk,rfl⟩ := (mem_cycle_iff n e).mp h
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp [wedge,Fin.ext_iff] at eq ⊢

theorem cycle_edges (n : ℕ) (i : Fin (n+3)) :
    ∃ e ∈ cycle n, ∃ j k, e j = i ∧ e k = i+1 := by
  have mem (j : ℕ) (h : j ≤ n) : wedge n j h ∈ cycle n :=
    (mem_cycle_iff n _).mpr ⟨j,h,rfl⟩
  by_cases first : i.val = 0
  · refine ⟨_,mem 0 (by omega),0,1,Fin.ext first.symm,Fin.ext ?_⟩
    change 1 = (i+1).val
    rw [Fin.val_add_eq_ite,Fin.val_one]
    split <;> omega
  by_cases last : i.val = n+2
  · refine ⟨_,mem n le_rfl,2,0,Fin.ext last.symm,Fin.ext ?_⟩
    change 0 = (i+1).val
    rw [Fin.val_add_eq_ite,Fin.val_one]
    split <;> omega
  refine ⟨_,mem (i.val-1) (by omega),1,2,Fin.ext ?_,Fin.ext ?_⟩
  · change i.val - 1 + 1 = i.val
    omega
  change i.val - 1 + 2 = (i+1).val
  rw [Fin.val_add_eq_ite,Fin.val_one]
  split <;> omega

theorem cycle_length (n : ℕ) : (cycle n).length = n+1 := by
  suffices h : ∀ m, ∀ hm : m ≤ n, (wedges n m hm).length = m+1 from h n le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => rw [wedges,List.length_cons,ih]

theorem cycle_spoke (n : ℕ) (e : Tri (Fin (n+3))) (h : e ∈ (cycle n).dropLast) :
    e 0 = 0 ∧ 2 ≤ (e 1).val ∧ (e 1).val ≤ n+1 := by
  suffices aux : ∀ m, ∀ hm : m ≤ n, e ∈ (wedges n m hm).dropLast →
      e 0 = 0 ∧ 2 ≤ (e 1).val ∧ (e 1).val ≤ n+1 from aux n le_rfl h
  intro m hm
  induction m with
  | zero => simp [wedges]
  | succ m ih =>
    rw [wedges,List.dropLast_cons_of_ne_nil (wedges_ne_nil (by omega)),List.mem_cons]
    rintro (rfl|mem)
    · exact ⟨rfl,by change 2 ≤ m+1+1; omega,by change m+1+1 ≤ n+1; omega⟩
    exact ih (by omega) mem

assert_kernel_only cycle_built
assert_kernel_only cycle_inj
assert_kernel_only cycle_edges
assert_kernel_only cycle_length
assert_kernel_only cycle_spoke

end TetraStereo.Combinatorics.Universal.Flip.Cone
