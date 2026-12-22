import TetraStereo.Replication.DelaySunNames
import TetraStereo.Replication.DelaySunRows
import TetraStereo.Replication.DelayCut

/-!
# The two certificates together exclude all costs below 44

Both sets of inequalities are necessary for the same vector of positive
position counts. The two sets of witnesses need no other compatibility.
-/
namespace Replication.GraphMargin.DelaySun
open Finset DelayCut

theorem joint_cost (N : Fin 6 → ℕ) (d : Fin 6 → Fin 6 → ℕ)
    (room : ∀ i, 1 + ∑ j, d i j ≤ N i)
    (edge : ∀ i j, graph.q i j = 2 →
      Points (1 + ∑ k, d i k) (d i j) (d j i) ∨
      Points (1 + ∑ k, d j k) (d j i) (d i j))
    (F : Fin 6 → Finset (Fin 6) → ℕ) (pos : ∀ i S, 0 < F i S)
    (start : ∀ i, F i ∅ = 1) (mon : ∀ i, Monotone (F i))
    (bound : ∀ i, F i univ ≤ N i)
    (law : ∀ i j, i ≠ j → ∀ S T : Finset (Fin 6), j ∉ S → i ∉ T →
      graph.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S) :
    44 ≤ ∑ i, N i := by
  by_contra! small
  let X := fun i => 1 + ∑ j, d i j
  let R := fun i j => Points (X i) (d i j) (d j i)
  have step {i j k : Fin 6} (ne : i ≠ k) (h : R j k) : d j i < d k j := by
    have z := sum_le_sum_of_subset_of_nonneg (f := d j)
      (subset_univ ({i,k} : Finset (Fin 6))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at z
    have s : 1 + ∑ t, d j t ≤ d j k + d k j := h.1
    omega
  have cycle (i j k : Fin 6) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k)
      (p : R i j) (q : R j k) (r : R k i) : False :=
    (step f q).not_ge ((step e.symm r).trans (step g.symm p)).le
  obtain ⟨a,b,c,u,v,w,p,q,r,au,bu,av,cv,bw,cw,ab,_,tot⟩ := names R edge cycle
  have ne {i j} (h : graph.q i j = 2) : i ≠ j := by
    rintro rfl
    rw [graph.diag] at h
    omega
  have leaf {i j k} (e : i ≠ j) (h : R i j) (l : graph.q i k = 2) (m : graph.q j k = 2) :
      ∃ t, Route t (X i) (X j) (X k) (d i k) (d k i) (d j k) (d k j) := by
    rcases edge _ _ l with z|z <;> rcases edge _ _ m with y|y
    · exact ⟨0,by simpa [Route] using And.intro z y⟩
    · exact ⟨1,by simpa [Route] using And.intro z y⟩
    · exact (cycle i j k e (ne l) (ne m) h y z).elim
    · exact ⟨2,by simpa [Route] using And.intro z y⟩
  have distinct (i : Fin 6) := tot (fun j => if j = i then 1 else 0)
  have ac : a ≠ c := by
    rintro rfl
    have := distinct a
    simp at this
    omega
  have bc : b ≠ c := by
    rintro rfl
    have := distinct b
    simp at this
    omega
  have aw : a ≠ w := by
    rintro rfl
    have := distinct a
    simp at this
  obtain ⟨_,x⟩ := leaf (ne ab) p au bu
  obtain ⟨_,y⟩ := leaf ac q av cv
  obtain ⟨_,z⟩ := leaf bc r bw cw
  have row (i) : X i = 1 + (d i a + d i b + d i c + d i u + d i v + d i w) :=
    congrArg (1+·) (tot (d i))
  have sx := sum_le_sum (s := univ) (f := X) (g := N) (fun i _ => room i)
  rw [tot X] at sx
  have cost : X a + X b + X c + X u + X v + X w ≤ 43 := Nat.le_of_lt_succ (sx.trans_lt small)
  have h := low_counts (a:=X a) (b:=X b) (c:=X c) (u:=X u) (v:=X v) (w:=X w)
    (by rw [row a]; omega) (by rw [row b]; omega) (by rw [row c]; omega)
    (by rw [row u]; omega) (by rw [row v]; omega) (by rw [row w]; omega)
    p q r x y z cost
  have cap (i) : X i ≤ N i := room i
  rw [tot N] at small
  exact exclude a b u w ab au bu bw aw F pos start mon law _ _ _ _
    (bound a) (bound b) (bound u) (bound w) (h.1.trans (cap a)) (h.2.1.trans (cap b))
    (h.2.2.1.trans (cap u)) (h.2.2.2.1.trans (cap w))
    (by have := cap c; have := cap v; omega)

#print axioms joint_cost
end Replication.GraphMargin.DelaySun
