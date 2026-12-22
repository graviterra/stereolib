import TetraStereo.Replication.GraphTurn
import TetraStereo.Replication.GraphSort

/-!
# Reduction of every feasible form to an ordered path count
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

open scoped Classical in
def active (L : I → I → ℝ) : Finset I := univ.filter fun u => ∃ v, Mixed L u v

lemma mem_active (i : I) : i ∈ active L ↔ ∃ j, Mixed L i j := by
  classical
  simp [active]

lemma decreases [DecidableEq I] {x d : I → ℝ} (h : Ready G L d) (hx : 0 ≤ x)
    (he : supply d L x = x) {i j : I} (hm : Mixed L i j) (Q : ℕ) :
    (active (turn L i j Q)).card < (active L).card := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have sub : active (turn L i j Q) ⊆ (active L).erase i := by
    intro u hu
    obtain ⟨v,hv⟩ := (mem_active u).mp hu
    rcases fewer e hv with ⟨m,ne⟩|⟨m,_,ne⟩
    · exact mem_erase.mpr ⟨ne,(mem_active _).mpr ⟨v,m⟩⟩
    · exact (ne (h.pair hx he m hm)).elim
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ((mem_active i).mpr ⟨j,hm⟩))

/-- Minimize the number of vertices incident to two-way edges
within the given budget. Every remaining interaction then points forward. -/
theorem supplied_normal (G : Graph I) (L : I → I → ℝ) (x d : I → ℝ)
    (h : Ready G L d) (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i := by
  classical
  let P := fun s : Finset I => ∃ A y b, Ready G A b ∧ 0 ≤ y ∧ supply b A y = y ∧
    (∑ i, y i) ≤ (∑ i, x i) ∧ active A = s
  obtain ⟨y,hy,hyx,ey⟩ := supply_below (fun a b => (h.form.2 a b).cell) h.pos hx hs
  have init : P (active L) := ⟨L,y,d,h,hy,ey,sum_le_sum (fun i _ => hyx i),rfl⟩
  obtain ⟨s,ms,minimal⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨active L, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),init⟩⟩
  obtain ⟨A,z,c,ha,hz,ez,hc,eq⟩ := (mem_filter.mp ms).2
  subst s
  have no_mixed : ∀ u v, ¬ Mixed A u v := by
    intro u v m
    obtain ⟨i,hi,mi⟩ := exists_min_image (active A) z ⟨u,(mem_active _).mpr ⟨v,m⟩⟩
    obtain ⟨j,mj⟩ := (mem_active i).mp hi
    have best (a b : I) (w : Mixed A a b) : z i ≤ z a := mi a ((mem_active a).mpr ⟨b,w⟩)
    have impossible (a b : I) (w : Mixed A a b)
        (y : I → ℝ) (nn : 0 ≤ y) (e : supply (reset c a b) (turn A a b (G.q a b)) y = y)
        (le : ∑ k, y k ≤ ∑ k, z k) : False := by
      have good : P (active (turn A a b (G.q a b))) :=
        ⟨_,_,_,ready_turn ha hz ez w,nn,e,le.trans hc,rfl⟩
      exact (decreases ha hz ez w (G.q a b)).not_ge
        (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),good⟩))
    rcases branch ha hz ez mj best with ⟨w,n,e,k⟩|⟨w,n,e,k⟩
    · exact impossible i j mj w n e k
    · exact impossible j i ⟨mj.2,mj.1⟩ w n e k
  have unit : step A z ≤ z := by
    intro i
    exact (add_le_add (ha.pure i (no_mixed i)) le_rfl).trans_eq (congrFun ez i)
  obtain ⟨w,hw,hwz,ew⟩ := fixed_below (fun i j => (ha.form.2 i j).cell) hz unit
  obtain ⟨t,ht,rfl⟩ := sort_pure ha.form hw ew no_mixed
  rw [order_eq_paths G t ew] at hwz
  exact ⟨t,ht,(sum_le_sum fun i _ => hwz i).trans hc⟩

theorem normal (G : Graph I) (L : I → I → ℝ) (x : I → ℝ)
    (h : Form G L) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i :=
  supplied_normal G L x _ (unit_ready h) hx hs

#print axioms supplied_normal

#print axioms decreases
#print axioms normal
end Replication.GraphMargin
