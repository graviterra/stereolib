import TetraStereo.Combinatorics.UniversalContactPath

/-!
# A reversal blocked by a contact between the other two tips

Tip 0 has the unique largest parameter. Its two contacts fit both
endpoints and its forced flat position. The lower bound r on the
remaining squared distance can still separate the endpoints. Its
endpoint value is 8/3, whereas at flattening it is at most 2.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Remote

open Set HexagonStrip
noncomputable section

abbrev Sites := (Fin 3 ⊕ Fin 3) → V
abbrev Edge := Fin 3 × Fin 3

def k (i : Fin 3) : ℝ := if i = 0 then 2 else 1
def es : List Edge := [(0,1),(0,2),(1,2)]
def lo (r : ℝ) (e : Edge) := if e.1 = 0 then 1/3 else r
def hi (e : Edge) : ℝ := if e.1 = 0 then 3 else 4
def screen (r : ℝ) := Contacts es Prod.fst Prod.snd (lo r) hi
def system (r : ℝ) := System 1 2 k (screen r)

theorem k_pos (i : Fin 3) : 0 < k i := by unfold k; split <;> norm_num

structure Endpoint (b : Bool) (p : Sites) : Prop where
  fit : ∀ i, Fits 1 (k i) (p ∘ cell i)
  tip : if b then 0 < orient (p ∘ cell 0) else orient (p ∘ cell 0) < 0
  one : 0 < orient (p ∘ cell 1)
  two : orient (p ∘ cell 2) < 0

variable {p q z : Sites} {b : Bool} {r t : ℝ}

theorem screen_iff : p ∈ screen r ↔
    sepSq p 0 1 ∈ Icc (1/3:ℝ) 3 ∧ sepSq p 0 2 ∈ Icc (1/3:ℝ) 3 ∧
    sepSq p 1 2 ∈ Icc r 4 := by
  simp [screen,Contacts,es,lo,hi]

theorem mono (h : r ≤ t) : system t ⊆ system r := by
  intro x hx
  obtain ⟨a,b,c⟩ := screen_iff.mp hx.2
  exact ⟨hx.1,screen_iff.mpr ⟨a,b,h.trans c.1,c.2⟩⟩

theorem injective (hr : 0 < r) (m : p ∈ system r) : Function.Injective p := by
  apply (m.1.injective_iff one_pos k_pos).mpr
  have d := (screen_iff.mp m.2).2.2.1
  have dif : p (.inr 1) ≠ p (.inr 2) := by
    intro eq
    simp [sepSq,eq] at d
    exact hr.not_ge d
  intro i j ne eq
  have bad : (1:ℝ) ≠ 2 := by norm_num
  fin_cases i <;> fin_cases j <;> first
    | exact dif
    | exact dif.symm
    | exact (ne rfl).elim
    | exact (bad eq).elim
    | exact (bad eq.symm).elim

private theorem marked (s : ℝ) (hs : s ∈ Icc (1:ℝ) 2) (b : Bool) :
    ∃ p : Sites, (∀ i, Fits s (k i) (p ∘ cell i)) ∧
      (if b then 0 ≤ orient (p ∘ cell 0) else orient (p ∘ cell 0) ≤ 0) ∧
      0 < orient (p ∘ cell 1) ∧ orient (p ∘ cell 2) < 0 := by
  have pos := zero_lt_one.trans_le hs.1
  have bound (i) : s ≤ 4-k i := by
    apply hs.2.trans
    unfold k
    split <;> norm_num
  let mark (i : Fin 3) := if i = 0 then b else decide (i = 1)
  obtain ⟨p,h⟩ := exists_marked_fan k s pos (hs.2.trans_lt (by norm_num)) k_pos bound mark
  have nz (i : Fin 3) (ne : i ≠ 0) : orient (p ∘ cell i) ≠ 0 := by
    apply mt ((h i).1.flat_iff pos (k_pos i)).mp
    exact (hs.2.trans_lt (by norm_num [k,ne])).ne
  refine ⟨p,fun i => (h i).1,?_,?_,?_⟩
  · simpa [mark] using (h 0).2
  · exact lt_of_le_of_ne (by simpa [mark] using (h 1).2) (nz 1 (by decide)).symm
  exact lt_of_le_of_ne (by simpa [mark] using (h 2).2) (nz 2 (by decide))

theorem endpoint (b : Bool) : ∃ p, Endpoint b p := by
  obtain ⟨p,h,t,a,c⟩ := marked 1 (by norm_num [mem_Icc]) b
  have nz : orient (p ∘ cell 0) ≠ 0 :=
    mt ((h 0).flat_iff one_pos (k_pos 0)).mp (by norm_num [k])
  refine ⟨p,h,?_,a,c⟩
  cases b
  · exact lt_of_le_of_ne t nz
  exact lt_of_le_of_ne t nz.symm

private theorem remote_options {s : ℝ} (hs : 0 < s) (ht : s < 4)
    (fit : ∀ i, Fits s (k i) (p ∘ cell i)) :
    sepSq p 1 2 = 0 ∨ (4-s)*(4-sepSq p 1 2) = 4 := by
  have h := pair_circle (fit 1) (fit 2) hs ht
  rw [show k 1 = 1 by rfl,show k 2 = 1 by rfl] at h
  rw [← sub_eq_zero (b := (4:ℝ)),← mul_eq_zero]
  unfold sepSq
  linarith only [h]

private theorem separated {s : ℝ} (hs : 0 < s) (fit : ∀ i, Fits s (k i) (p ∘ cell i))
    (one : 0 < orient (p ∘ cell 1)) (two : orient (p ∘ cell 2) < 0) :
    sepSq p 1 2 ≠ 0 := by
  intro zero
  have eq : p (.inr 1) = p (.inr 2) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp zero))
  have other : Fits s (k 1) (p ∘ cell 2) := by simpa [k] using fit 2
  exact (two.trans one).ne ((tied_sign (fit 1) other hs (k_pos 1)).mp eq).symm

theorem Endpoint.remote (hp : Endpoint b p) : sepSq p 1 2 = 8/3 := by
  have h := (remote_options one_pos (by norm_num) hp.fit).resolve_left
    (separated one_pos hp.fit hp.one hp.two)
  linarith only [h]

theorem Endpoint.incident (hp : Endpoint b p) (i : Fin 3) (ne : i ≠ 0) :
    sepSq p 0 i = 1/3 ∨ sepSq p 0 i = 3 := by
  have h := pair_circle (hp.fit 0) (hp.fit i) one_pos (by norm_num)
  norm_num [k,ne] at h
  have eq : (sepSq p 0 i - 1/3)*(sepSq p 0 i - 3) = 0 := by
    unfold sepSq
    linarith only [h]
  simpa only [mul_eq_zero,sub_eq_zero] using eq

theorem Endpoint.mem_iff (hp : Endpoint b p) : p ∈ system r ↔ r ≤ 8/3 := by
  have row (i : Fin 3) (ne : i ≠ 0) : sepSq p 0 i ∈ Icc (1/3:ℝ) 3 := by
    rcases hp.incident i ne with e|e <;> norm_num [e,mem_Icc]
  constructor
  · intro h
    exact ((screen_iff.mp h.2).2.2.1).trans_eq hp.remote
  intro h
  exact ⟨⟨1,by norm_num [mem_Icc],hp.fit⟩,screen_iff.mpr
    ⟨row 1 (by decide),row 2 (by decide),by rw [hp.remote]; exact ⟨h,by norm_num⟩⟩⟩

theorem Endpoint.injective (hp : Endpoint b p) : Function.Injective p :=
  Remote.injective (r := 2) (by norm_num) (hp.mem_iff.mpr (by norm_num))

theorem flat_row (m : Model 1 2 k z) (flat : orient (z ∘ cell 0) = 0) :
    sepSq z 0 1 = 1 ∧ sepSq z 0 2 = 1 ∧ (sepSq z 1 2 = 0 ∨ sepSq z 1 2 = 2) := by
  have row := m.flat_spacings one_pos k_pos flat
  refine ⟨(row 1).trans ?_,(row 2).trans ?_,?_⟩
  · change (2:ℝ)-1 = 1
    norm_num
  · change (2:ℝ)-1 = 1
    norm_num
  obtain ⟨s,hs,fit⟩ := m
  have e := ((fit 0).flat_iff (zero_lt_one.trans_le hs.1) (k_pos 0)).mp flat
  norm_num [k] at e
  subst s
  rcases remote_options (by norm_num) (by norm_num) fit with h|h
  · exact Or.inl h
  exact Or.inr (by linarith only [h])

theorem threshold (hp : Endpoint true p) (hq : Endpoint false q)
    (path : JoinedIn (system r) p q) : r ≤ 2 := by
  have opp : orient (p ∘ cell 0) * orient (q ∘ cell 0) < 0 := mul_neg_of_pos_of_neg hp.tip hq.tip
  obtain ⟨z,hz,flat⟩ := Tree.must_zero path (cell 0) opp
  have le := (screen_iff.mp hz.2).2.2.1
  rcases (flat_row hz.1 flat).2.2 with eq|eq <;> linarith only [le,eq]

/-- At the critical lower bound the two unchanged signs can be retained
at a flat pose, with all six sites distinct. -/
theorem midpoint (hp : Endpoint true p) (hq : Endpoint false q) :
    ∃ z, z ∈ system 2 ∧ Function.Injective z ∧ Compatible p z ∧ Compatible q z ∧
      sepSq z 0 1 = 1 ∧ sepSq z 0 2 = 1 ∧ sepSq z 1 2 = 2 := by
  obtain ⟨z,fit,_,one,two⟩ := marked 2 (by norm_num [mem_Icc]) true
  have m : Model 1 2 k z := ⟨2,by norm_num [mem_Icc],fit⟩
  have flat := ((fit 0).flat_iff (by norm_num) (k_pos 0)).mpr (by norm_num [k])
  obtain ⟨a,b,c⟩ := flat_row m flat
  have d := c.resolve_left (separated (by norm_num) fit one two)
  have mem : z ∈ system 2 := ⟨m,screen_iff.mpr (by norm_num [a,b,d,mem_Icc])⟩
  have agree {w : Sites} {flag : Bool} (x : Endpoint flag w) : Compatible w z := by
    intro i
    fin_cases i
    · change 0 ≤ orient (w ∘ cell 0) * orient (z ∘ cell 0)
      rw [flat,mul_zero]
    · exact (mul_pos x.one one).le
    exact (mul_pos_of_neg_of_neg x.two two).le
  exact ⟨z,mem,injective (by norm_num) mem,agree hp,agree hq,a,b,d⟩

/-- With the lower bound 5/2 both endpoint poses are feasible and
injective. Even a motion allowing vertex coincidences cannot join them. -/
theorem counterexample :
    ∃ p q, Endpoint true p ∧ Endpoint false q ∧ Function.Injective p ∧ Function.Injective q ∧
      p ∈ system (5/2) ∧ q ∈ system (5/2) ∧ ¬ JoinedIn (system (5/2)) p q := by
  obtain ⟨p,hp⟩ := endpoint true
  obtain ⟨q,hq⟩ := endpoint false
  exact ⟨p,q,hp,hq,hp.injective,hq.injective,hp.mem_iff.mpr (by norm_num),
    hq.mem_iff.mpr (by norm_num),fun path => (by norm_num : ¬ (5/2:ℝ) ≤ 2) (threshold hp hq path)⟩

assert_kernel_only k_pos
assert_kernel_only screen_iff
assert_kernel_only mono
assert_kernel_only injective
assert_kernel_only endpoint
assert_kernel_only Endpoint.remote
assert_kernel_only Endpoint.incident
assert_kernel_only Endpoint.mem_iff
assert_kernel_only Endpoint.injective
assert_kernel_only flat_row
assert_kernel_only threshold
assert_kernel_only midpoint
assert_kernel_only counterexample

end
end TetraStereo.Combinatorics.Universal.Flip.Fan.Remote
