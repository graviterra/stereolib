import TetraStereo.Combinatorics.UniversalMolFluxDepthRingSlide
import Mathlib.Data.Fintype.Sigma

/-!
# Counting undirected exchanges of the ring

Orient each exchange toward the higher free slot. The two records then
specify the common sign, a unique lower slot, and the three unchanged
marks. Conversely each choice of these data gives an oriented edge.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

namespace Move

variable {n : ℕ} {x y : Record n} {a b : Fin (width n)}

def Slide (x y : Record n) (a b : Fin (width n)) : Prop :=
  a ∈ x.2.val ∧ b ∉ x.2.val ∧ y.2.val = insert b (x.2.val.erase a)

theorem Slide.reverse (h : Slide x y a b) : Slide y x b a := by
  obtain ⟨ha,hb,e⟩ := h
  have ne : a ≠ b := fun eq => hb (eq ▸ ha)
  rw [Slide,e,Finset.erase_insert (by simp [hb]),Finset.insert_erase ha]
  simp [ne]

theorem Slide.unique {c d : Fin (width n)} (h : Slide x y a b) (g : Slide x y c d) :
    a = c := by
  by_contra ne
  have mem : a ∈ y.2.val := by
    rw [g.2.2]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,h.1⟩)
  have diff : a ≠ b := fun e => h.2.1 (e ▸ h.1)
  rw [h.2.2] at mem
  simp [diff] at mem

def Right (x y : Record n) : Prop :=
  x.1 = y.1 ∧ ∃ a b : Fin (width n), b.val = a.val + 1 ∧ Slide x y a b

theorem Right.asymm (h : Right x y) : ¬ Right y x := by
  obtain ⟨_,a,b,ab,f⟩ := h
  rintro ⟨_,c,d,cd,g⟩
  have := f.unique g.reverse
  have := f.reverse.unique g
  omega

theorem oriented (hn : 3 ≤ n) (x y : Record n) :
    Turn x y ↔ Right x y ∨ Right y x := by
  rw [turn_iff x y hn]
  constructor
  · rintro ⟨same,a,b,adj,h⟩
    change Slide x y a b at h
    unfold Nat.dist at adj
    rcases lt_or_ge a b with lt|ge
    · exact .inl ⟨same,a,b,by omega,h⟩
    exact .inr ⟨same.symm,b,a,by omega,h.reverse⟩
  rintro (⟨same,a,b,adj,h⟩ | ⟨same,a,b,adj,h⟩)
  · exact ⟨same,a,b,by unfold Nat.dist; omega,h⟩
  exact ⟨same.symm,b,a,by unfold Nat.dist; omega,h.reverse⟩

abbrev Edge (n : ℕ) := {p : Record n × Record n // Right p.1 p.2}
abbrev Gap (n : ℕ) := Fin (width n - 1)

def low (i : Gap n) : Fin (width n) := ⟨i.val,by omega⟩
def high (i : Gap n) : Fin (width n) := ⟨i.val+1,by omega⟩

theorem separate (i : Gap n) : high i ≠ low i := by simp [high,low]

def available (i : Gap n) : Finset (Fin (width n)) :=
  (Finset.univ.erase (low i)).erase (high i)

abbrev Fixed (i : Gap n) := ↥((available i).powersetCard 3)
abbrev Code (n : ℕ) := Bool × (Σ i : Gap n, Fixed i)

theorem fixed_spec {i : Gap n} (s : Fixed i) :
    s.val.card = 3 ∧ low i ∉ s.val ∧ high i ∉ s.val := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp s.property
  exact ⟨card,fun h => by simpa [available] using sub h,fun h => by simpa [available] using sub h⟩

def endpoints : Code n → Edge n
  | (c,⟨i,s⟩) => by
    have size := (fixed_spec s).1
    have lo := (fixed_spec s).2.1
    have hi := (fixed_spec s).2.2
    refine ⟨((c,⟨insert (low i) s.val,?_⟩),(c,⟨insert (high i) s.val,?_⟩)),
      rfl,low i,high i,rfl,?_⟩
    · rw [Finset.card_insert_of_notMem lo,size]
    · rw [Finset.card_insert_of_notMem hi,size]
    change low i ∈ insert (low i) s.val ∧ high i ∉ insert (low i) s.val ∧
      insert (high i) s.val = insert (high i) ((insert (low i) s.val).erase (low i))
    simp [separate,hi,Finset.erase_insert lo]

theorem injective : Function.Injective (endpoints (n := n)) := by
  rintro ⟨c,i,s⟩ ⟨d,j,t⟩ eq
  have same : c = d := congrArg (fun e : Edge n => e.val.1.1) eq
  have slide (b : Bool) (k : Gap n) (u : Fixed k) :
      Slide (endpoints (b,⟨k,u⟩)).val.1 (endpoints (b,⟨k,u⟩)).val.2 (low k) (high k) := by
    obtain ⟨_,lo,hi⟩ := fixed_spec u
    change low k ∈ insert (low k) u.val ∧ high k ∉ insert (low k) u.val ∧
      insert (high k) u.val = insert (high k) ((insert (low k) u.val).erase (low k))
    simp [separate,hi,Finset.erase_insert lo]
  have h := slide c i s
  rw [eq] at h
  have ij : i = j := Fin.ext (congrArg (Fin.val (n := width n)) (h.unique (slide d j t)))
  subst j
  subst d
  have data : insert (low i) s.val = insert (low i) t.val :=
    congrArg (fun e : Edge n => e.val.1.2.val) eq
  have e := congrArg (fun v : Finset (Fin (width n)) => v.erase (low i)) data
  dsimp only at e
  rw [Finset.erase_insert (fixed_spec s).2.1,Finset.erase_insert (fixed_spec t).2.1] at e
  cases Subtype.ext e
  rfl

theorem surjective : Function.Surjective (endpoints (n := n)) := by
  rintro ⟨⟨x,y⟩,same,a,b,ab,ha,hb,e⟩
  change x.1 = y.1 at same
  change a ∈ x.2.val at ha
  change b ∉ x.2.val at hb
  change y.2.val = insert b (x.2.val.erase a) at e
  let i : Gap n := ⟨a.val,by omega⟩
  have lo : low i = a := rfl
  have hi : high i = b := Fin.ext ab.symm
  have ok : x.2.val.erase a ∈ (available i).powersetCard 3 := by
    rw [Finset.mem_powersetCard,Finset.card_erase_of_mem ha,x.2.property]
    refine ⟨?_,rfl⟩
    intro z hz
    obtain ⟨za,hz⟩ := Finset.mem_erase.mp hz
    have zb : z ≠ b := fun eq => hb (eq ▸ hz)
    simp [available,lo,hi,za,zb]
  refine ⟨(x.1,⟨i,⟨x.2.val.erase a,ok⟩⟩),Subtype.ext (Prod.ext
    (Prod.ext rfl (Subtype.ext ?_)) (Prod.ext same (Subtype.ext ?_)))⟩
  · exact Finset.insert_erase ha
  change insert (high i) (x.2.val.erase a) = y.2.val
  rw [hi,e]

noncomputable def codeEquiv (n : ℕ) : Code n ≃ Edge n :=
  Equiv.ofBijective endpoints ⟨injective,surjective⟩

theorem fixed_card (i : Gap n) :
    Fintype.card (Fixed i) = Nat.choose (width n - 2) 3 := by
  have mem : high i ∈ Finset.univ.erase (low i) := by simp [separate]
  unfold Fixed
  rw [Fintype.card_coe,Finset.card_powersetCard,available,
    Finset.card_erase_of_mem mem,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,Nat.sub_sub]

theorem count (n : ℕ) :
    Nat.card (Edge n) = 2 * (width n - 1) * Nat.choose (width n - 2) 3 := by
  rw [← Nat.card_congr (codeEquiv n),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma]
  simp only [fixed_card,Finset.sum_const,Finset.card_univ,Gap,Fintype.card_fin,
    smul_eq_mul,mul_assoc]

theorem count_five : Nat.card (Edge 5) = 8008 := by
  rw [count]
  decide

assert_kernel_only Slide.reverse
assert_kernel_only Slide.unique
assert_kernel_only Right.asymm
assert_kernel_only oriented
assert_kernel_only codeEquiv
assert_kernel_only fixed_card
assert_kernel_only count
assert_kernel_only count_five

end Move
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
