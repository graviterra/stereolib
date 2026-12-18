import TetraStereo.Combinatorics.UniversalMolClarStripStrict

/-! # Every change is crossed by an optimal covering circulation

A missed orbit isolates a closed part of the circulation. The
strict area estimate forces that part to cost more than the
number of changes touching it. The exterior is bounded by the
general charging theorem.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] {E : I → I → Prop} {P : Perm I}
  {q : K → Perm I} {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}
  {m : Edge E → ℕ} {i : K}

structure Optimal (a : Chart E) (B : Finset Point) (P : Perm I) (K : Type*) [Fintype K]
    (m : Edge E → ℕ) : Prop where
  bal : Balanced (net a B) m
  cov : Covers (net a B) m
  cost : mass m (price P) = (Fintype.card K : ℤ)

def far {F : Type*} [Fintype F] (U : Finset F) := Uᶜ

theorem far_mem {F : Type*} [Fintype F] {U : Finset F} {x : F} : x ∉ U → x ∈ far U := mem_compl.mpr

variable (W : Family a P q S) (G : Solid a B) (M : Optimal a B P K m)
include W G M

theorem Family.strict_price (closed : Closed (net a B) m (S i)) :
    ((children a S i).card : ℤ) + 1 < mass (part (net a B) m (S i)) (price P) := by
  let D := net a B
  have u := W.reg i
  have val := inside_cost (calibrated G W.sw.base) M.bal closed u.out
    (fun f h => M.cov f (fun e => u.out ((show f = none from e) ▸ h)))
  by_cases many : (children a S i).Nonempty
  · have := W.strict G many
    omega
  have zero : (children a S i).card = 0 := by rw [not_nonempty_iff_eq_empty.mp many];rfl
  by_cases rich : (core a (S i)).Nonempty
  · obtain ⟨r,h⟩ := rich
    have := u.four_cells G ((mem_core r).mp h)
    omega
  have drop : mass (part D m (S i)) (price P) = 0 := by
    apply sum_eq_zero
    intro e _
    by_cases h : D.s e ∈ S i
    · by_cases z : m e = 0
      · simp [part,z]
      have ne : Moves P (q i) (R e) :=
        (mem_moved _).mp ((mem_union.mp (u.right G (e := e) (.inl h))).resolve_right
          (fun t => rich ⟨_,t⟩))
      have off : P (R e) ≠ L e := fun eq =>
        ((u.leaves _).mpr ⟨ne,eq⟩).2 ((closed e z).mp h)
      simp [price,off]
    simp [part,h]
  have t := card_pos.mpr u.nonempty
  unfold D at drop
  omega

theorem Family.meets (k : K) : Meets (net a B) m (mark (S k)) := by
  let D := net a B
  by_contra nk
  have missing : ¬ ∀ j ∈ (univ : Finset K), Meets D m (mark (S j)) :=
    fun t => nk (t _ (mem_univ k))
  obtain ⟨i,hi,f,nf,nz,alone⟩ := first_zone W.changes (escape G) missing
  have mf : f ∈ S i := by_contra fun h => nz (if_neg h)
  have closed : Closed D m (S i) :=
    fun e he => stable_mark a _ e (by_contra fun ne => nf ⟨e,he,ne⟩)
  have pc := W.strict_price G M closed
  let V := (univ.erase i).filter fun j => ¬Touch D (mark (S j)) (S i)
  have split : (children a S i).card + V.card = (univ.erase i).card :=
    card_filter_add_card_filter_not ..
  have er := card_erase_add_one hi
  rw [card_univ] at er
  have remain : Remaining D (fun j => mark (S j)) V (part D m (far (S i))) := by
    intro j hj no g ng
    obtain ⟨b,miss⟩ := mem_filter.mp hj
    obtain ⟨ne,mj⟩ := mem_erase.mp b
    have orig := trim miss no
    have out : g ∈ (far (S i)) := by
      refine far_mem fun h => ng (?_ : mark (S j) g = 0)
      have along (e) (z : PairIn D (S i) e) : mark (S j) (D.s e) = mark (S j) (D.t e) :=
        by_contra fun nd => miss ⟨e,.inl z.1,nd⟩
      exact ((W.reg i).connected G _ along h mf).trans (alone _ mj ne orig)
    rw [part_face D m out]
    exact M.cov g (fun e => ng (e.symm ▸ W.changes.base j))
  have rest := account W.changes (nonneg P) (escape G) (calibrated G W.sw.base)
    (area G W.sw W.diff) V (part_closed closed.compl M.bal) remain
  have tally := part_add D m (S i) (price P)
  rw [M.cost] at tally
  unfold D at tally
  omega

assert_kernel_only Family.meets
end
end TetraStereo.Clar.Hex.Strip
