import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Frequency leads of one half in three coordinates

Every profile has a half-unit private coordinate unless the family
is the three 0-1 vectors with exactly one zero. No size bound is assumed.
-/
noncomputable section
namespace Replication.Probe
open Finset

local notation "I" => Fin 3
abbrev Row := I → ℝ

def gain (p x y : Row) := ∑ i, p i * (x i - y i)

structure Mix (p : Row) : Prop where
  pos : ∀ i, 0 ≤ p i
  tot : ∑ i, p i = 1

structure Valid (g : ℝ) (A : Set Row) : Prop where
  box : ∀ x ∈ A, ∀ i, 0 ≤ x i ∧ x i ≤ 1
  win : ∀ x ∈ A, ∃ p, Mix p ∧ ∀ y ∈ A, x ≠ y → g ≤ gain p x y

def Anchor (A : Set Row) (x : Row) : Prop :=
  ∃ i, ∀ y ∈ A, x ≠ y → 1/2 ≤ x i - y i

structure Dist (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

variable {A : Set Row} {x y z p : Row} {g : ℝ} {i j k : I}

lemma Dist.rev (d : Dist i j k) : Dist j i k := ⟨d.ij.symm,d.jk,d.ik⟩
lemma Dist.rot (d : Dist i j k) : Dist j k i := ⟨d.jk,d.ij.symm,d.ik.symm⟩

lemma Dist.sum (d : Dist i j k) (f : Row) :
    ∑ t, f t = f i + f j + f k := by
  have h : univ = ({i,j,k} : Finset I) := by
    ext t
    simp
    have := d.ij
    have := d.ik
    have := d.jk
    omega
  rw [h]
  simp [d.ij, d.ik, d.jk, add_assoc]

lemma Mix.strict (hp : Mix p) (h : 1/2 ≤ gain p x y)
    (hi : 0 < p i) (hb : x i - y i < 1/2) : ∃ j, 0 < p j ∧ 1/2 < x j - y j := by
  by_contra! hle
  have hlt : gain p x y < ∑ t, p t * (1/2) :=
    sum_lt_sum (fun t _ => by
      rcases (hp.pos t).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (hle t e) e.le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left hb hi⟩
  rw [← sum_mul, hp.tot] at hlt
  linarith

lemma Mix.at (hp : Mix p) (d : Dist i j k) (h : 1/2 ≤ gain p x y)
    (hi : x i - y i < 1/2) (hj : x j - y j < 1/2) :
    1/2 ≤ x k - y k ∧ (x k - y k ≤ 1/2 → p i = 0 ∧ p j = 0) := by
  have t := hp.tot
  rw [d.sum] at t
  have lo : x k - y k ≤ 1/2 → p i = 0 ∧ p j = 0 := by
    intro hle
    have hno : ¬∃ l, 1/2 < x l - y l := by
      rintro ⟨l,hl⟩
      have a := d.ij
      have b := d.ik
      have c := d.jk
      rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl | rfl | rfl <;> linarith
    exact ⟨le_antisymm (le_of_not_gt fun a => hno (by obtain ⟨j,_,l⟩ := hp.strict h a hi; exact ⟨j,l⟩)) (hp.pos _),
      le_antisymm (le_of_not_gt fun a => hno (by obtain ⟨j,_,l⟩ := hp.strict h a hj; exact ⟨j,l⟩)) (hp.pos _)⟩
  refine ⟨?_,lo⟩
  by_contra! he
  obtain ⟨a,b⟩ := lo he.le
  have c : p k = 1 := by linarith
  unfold gain at h
  rw [d.sum,a,b,c] at h
  linarith

lemma third_high (v : Valid g A) (hg : 1/2 ≤ g) (d : Dist i j k)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (xi : 1/2 < x i) (xj : 1/2 < x j) : 1/2 < y k := by
  have lower (u : Row) (hu : u ∈ A) (h : x ≠ u) : 1/2 ≤ u k := by
    obtain ⟨p,hp,hp'⟩ := v.win _ hu
    have m := hp.at d (hg.trans (hp' _ hx h.symm)) (by linarith [(v.box _ hu i).2])
      (by linarith [(v.box _ hu j).2])
    linarith [m.1,(v.box _ hx k).1]
  by_contra! hle
  obtain ⟨p,hp,hp'⟩ := v.win _ hy
  have m := hp.at d (hg.trans (hp' _ hx hxy.symm)) (by linarith [(v.box _ hy i).2])
    (by linarith [(v.box _ hy j).2])
  obtain ⟨a,b⟩ := m.2 (by linarith [(v.box _ hx k).1])
  have c := hp.tot
  rw [d.sum,a,b] at c
  have h := hp' _ hz hyz
  unfold gain at h
  rw [d.sum,a,b,show p k = 1 by linarith] at h
  linarith [lower _ hz hxz]

lemma side_high (v : Valid g A) (hg : 1/2 ≤ g) (d : Dist i j k)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hyz : y ≠ z)
    (xj : 1/2 < x j) (yi : y i < 1/2) (zk : 1/2 < z k) :
    1/2 < y j := by
  obtain ⟨p,hp,w⟩ := v.win _ hy
  have m := hp.at d.rev.rot (hg.trans (w _ hz hyz))
    (by linarith [(v.box _ hz i).1]) (by linarith [(v.box _ hy k).2])
  by_contra! hle
  obtain ⟨a,b⟩ := m.2 (by linarith [(v.box _ hz j).1])
  have t := hp.tot
  rw [d.rev.rot.sum,a,b] at t
  have h := w _ hx hxy.symm
  unfold gain at h
  rw [d.rev.rot.sum,a,b, show p j = 1 by linarith] at h
  linarith

/-- Three different rows on the edges ij, ik, jk. -/
structure Edges (A : Set Row) (x y z : Row) (i j k : I) : Prop where
  d : Dist i j k
  hx : x ∈ A
  hy : y ∈ A
  hz : z ∈ A
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  xi : 1/2 < x i
  xj : 1/2 < x j
  yi : 1/2 < y i
  yk : 1/2 < y k
  zj : 1/2 < z j
  zk : 1/2 < z k
  xk : x k < 1/2
  yj : y j < 1/2
  zi : z i < 1/2

lemma Edges.flip (e : Edges A x y z i j k) : Edges A x z y j i k :=
  ⟨e.d.rev,e.hx,e.hz,e.hy,e.xz,e.xy,e.yz.symm,e.xj,e.xi,e.zj,e.zk,e.yi,e.yk,e.xk,e.zi,e.yj⟩

lemma Edges.turn (e : Edges A x y z i j k) : Edges A z x y j k i :=
  ⟨e.d.rot,e.hz,e.hx,e.hy,e.xz.symm,e.yz.symm,e.xy,e.zj,e.zk,e.xj,e.xi,e.yk,e.yi,e.zi,e.xk,e.yj⟩

lemma make_edges (v : Valid g A) (hg : 1/2 ≤ g) (hx : x ∈ A)
    (no : ¬Anchor A x) : ∃ y z i j k, Edges A x y z i j k := by
  obtain ⟨p,hp,w⟩ := v.win _ hx
  unfold Anchor at no
  push Not at no
  have step (t : I) (pt : 0 < p t) :
      ∃ u ∈ A, x ≠ u ∧ x t - u t < 1/2 ∧ ∃ l, 0 < p l ∧ 1/2 < x l - u l := by
    obtain ⟨u,hu,hxu,hu'⟩ := no t
    exact ⟨u,hu,hxu,hu',hp.strict (hg.trans (w _ hu hxu)) pt hu'⟩
  have pos : ∃ t, 0 < p t := by
    by_contra! h
    have h' : ∑ t, p t ≤ 0 := sum_nonpos fun t _ => h t
    linarith [hp.tot]
  obtain ⟨t,pt⟩ := pos
  obtain ⟨z,hz,xz,_,i,pi',hi⟩ := step _ pt
  obtain ⟨y,hy,xy,hi',j,_,hj⟩ := step _ pi'
  have ij : i ≠ j := by rintro rfl; linarith
  have yz : y ≠ z := by rintro rfl; linarith
  have extra : ∃ k : I, i ≠ k ∧ j ≠ k := by
    by_cases a : i = 0 ∨ j = 0
    · by_cases b : i = 1 ∨ j = 1
      · exact ⟨2, by omega, by omega⟩
      exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,by omega⟩
  obtain ⟨k,ik,jk⟩ := extra
  have d : Dist i j k := ⟨ij,ik,jk⟩
  have xi : 1/2 < x i := by linarith [(v.box _ hz i).1]
  have xj : 1/2 < x j := by linarith [(v.box _ hy j).1]
  have zi : z i < 1/2 := by linarith [(v.box _ hx i).2]
  have yj : y j < 1/2 := by linarith [(v.box _ hx j).2]
  have yk := third_high v hg d hx hy hz xy xz yz xi xj
  have zk := third_high v hg d hx hz hy xz xy yz.symm xi xj
  have yi := side_high v hg d.rev hx hy hz xy yz xi yj zk
  have zj := side_high v hg d hx hz hy xz yz.symm xj zi yk
  obtain ⟨q,hq,win⟩ := v.win _ hy
  have r := hq.at d (hg.trans (win _ hx xy.symm)) (by linarith [(v.box _ hy i).2])
    (by linarith)
  have xk : x k < 1/2 := by
    by_contra! hle
    obtain ⟨a,b⟩ := r.2 (by linarith [(v.box _ hy k).2])
    have tot := hq.tot
    rw [d.sum,a,b] at tot
    have h := win _ hz yz
    unfold gain at h
    rw [d.sum,a,b,show q k = 1 by linarith] at h
    linarith [(v.box _ hy k).2]
  exact ⟨y,z,i,j,k,d,hx,hy,hz,xy,xz,yz,xi,xj,yi,yk,zj,zk,xk,yj,zi⟩

/-- The least high entry can only be paired with an equal entry.
The other high entry in its row must be one. -/
lemma Edges.pin (e : Edges A x y z i j k) (v : Valid g A) (hg : 1/2 ≤ g)
    (a : x i ≤ y i) (b : x i ≤ z j) : x j = 1 ∧ z j = x i ∧ y i = x i := by
  obtain ⟨p,hp,w⟩ := v.win _ e.hx
  have t := hp.tot
  rw [e.d.sum] at t
  have hy := w _ e.hy e.xy
  have hz := w _ e.hz e.xz
  unfold gain at hy hz
  rw [e.d.sum] at hy hz
  have j1 := (v.box _ e.hx j).2
  have y0 := (v.box _ e.hy j).1
  have z0 := (v.box _ e.hz i).1
  have ky := mul_nonpos_of_nonneg_of_nonpos (hp.pos k)
    (show x k - y k ≤ 0 by linarith [e.xk,e.yk])
  have kz := mul_nonpos_of_nonneg_of_nonpos (hp.pos k)
    (show x k - z k ≤ 0 by linarith [e.xk,e.zk])
  have iy := mul_nonpos_of_nonneg_of_nonpos (hp.pos i) (sub_nonpos.mpr a)
  have jy : p j * (x j - y j) ≤ p j := by
    linarith [mul_le_mul_of_nonneg_left (show x j - y j ≤ 1 by linarith) (hp.pos j)]
  have pj : 1/2 ≤ p j := by linarith
  have iz : p i * (x i - z i) ≤ (1 - p j) * x i := by
    nlinarith [hp.pos i,hp.pos k,e.xi]
  have jz := mul_le_mul_of_nonneg_left (show x j - z j ≤ 1 - x i by linarith) (hp.pos j)
  have peq : p j = 1/2 := by
    nlinarith [e.xi]
  have xz : x j - z j = 1 - x i := by
    rw [peq] at hz iz
    linarith
  have pi : 0 < p i := by
    by_contra! h
    rw [show p i = 0 from le_antisymm h (hp.pos _),peq] at hz
    linarith [e.xi]
  have yi : y i = x i := by
    by_contra ne
    have bad := mul_neg_of_pos_of_neg pi (sub_neg.mpr (lt_of_le_of_ne a (Ne.symm ne)))
    linarith
  exact ⟨by linarith,by linarith,yi⟩

lemma Edges.minimum (e : Edges A x y z i j k) (v : Valid g A) (hg : 1/2 ≤ g)
    {s : ℝ} (m : s = x i) (a : s ≤ y i) (b : s ≤ z j) (c : s ≤ y k) : s = 1 := by
  subst s
  obtain ⟨h,h',_⟩ := e.pin v hg a b
  have pin := e.turn.pin v hg (by linarith [(v.box _ e.hx i).2]) (by linarith)
  linarith [pin.2.2]

lemma Edges.one (e : Edges A x y z i j k) (v : Valid g A) (hg : 1/2 ≤ g) : x i = 1 := by
  let s := min (min (x i) (y i)) (min (min (x j) (z j)) (min (y k) (z k)))
  have ms : s ≤ min (min (x i) (y i)) (min (min (x j) (z j)) (min (y k) (z k))) :=
    le_rfl
  simp only [le_min_iff] at ms
  obtain ⟨⟨a,b⟩,⟨c,d⟩,f,h⟩ := ms
  have he : s = 1 := by
    rcases min_choice (min (x i) (y i)) (min (min (x j) (z j)) (min (y k) (z k))) with u|u
    · rcases min_choice (x i) (y i) with r|r
      · exact e.minimum v hg (u.trans r) b d f
      · exact e.turn.turn.flip.minimum v hg (u.trans r) a h c
    · rcases min_choice (min (x j) (z j)) (min (y k) (z k)) with t|t
      · rcases min_choice (x j) (z j) with r|r
        · exact e.flip.minimum v hg ((u.trans t).trans r) d b h
        · exact e.turn.minimum v hg ((u.trans t).trans r) c f a
      · rcases min_choice (y k) (z k) with r|r
        · exact e.turn.turn.minimum v hg ((u.trans t).trans r) h a d
        · exact e.turn.flip.minimum v hg ((u.trans t).trans r) f c b
  linarith [(v.box _ e.hx i).2]

lemma Edges.zero (e : Edges A x y z i j k) (v : Valid g A) (hg : 1/2 ≤ g) :
    g = 1/2 ∧ y j = 0 := by
  obtain ⟨p,hp,w⟩ := v.win _ e.hx
  have t := hp.tot
  rw [e.d.sum] at t
  have hy := w _ e.hy e.xy
  have hz := w _ e.hz e.xz
  unfold gain at hy hz
  rw [e.d.sum,e.one v hg,e.flip.one v hg,e.turn.turn.flip.one v hg,e.turn.turn.one v hg] at hy
  rw [e.d.sum,e.one v hg,e.flip.one v hg,e.turn.one v hg,e.turn.flip.one v hg] at hz
  have ky := mul_nonpos_of_nonneg_of_nonpos (hp.pos k)
    (show x k - 1 ≤ 0 by linarith [e.xk])
  have iy := mul_nonneg (hp.pos i) (v.box _ e.hz i).1
  have jy := mul_nonneg (hp.pos j) (v.box _ e.hy j).1
  have pk := hp.pos k
  have pj : 1/2 ≤ p j := by linarith
  refine ⟨by linarith, ?_⟩
  by_contra ne
  have pos := mul_pos (show 0 < p j by linarith)
    (lt_of_le_of_ne (v.box _ e.hy j).1 (Ne.symm ne))
  linarith

def missing (k : I) : Row := fun l => if l = k then 0 else 1

def triangle := Set.range missing

lemma Dist.split (d : Dist i j k) (l : I) : l = i ∨ l = j ∨ l = k := by
  have a := d.ij
  have b := d.ik
  have c := d.jk
  omega

lemma Edges.eq_missing (e : Edges A x y z i j k) (v : Valid g A) (hg : 1/2 ≤ g) :
    x = missing k := by
  funext l
  rcases e.d.split l with rfl|rfl|rfl
  · simpa [missing,e.d.ik] using e.one v hg
  · simpa [missing,e.d.jk] using e.flip.one v hg
  · simpa [missing] using (e.turn.zero v hg).2

lemma Valid.force (v : Valid g A) (hg : 1/2 ≤ g) (incl : triangle ⊆ A) :
    A = triangle := by
  refine Set.Subset.antisymm ?_ incl
  intro x hx
  by_contra no
  obtain ⟨p,hp,w⟩ := v.win _ hx
  have l (i : I) : 1/2 ≤ p i := by
    have h := w (missing i) (incl ⟨i,rfl⟩) (by rintro rfl; exact no ⟨i,rfl⟩)
    calc
      1/2 ≤ gain p x (missing i) := hg.trans h
      _ ≤ ∑ j, if i = j then p i else 0 := by
        apply sum_le_sum
        intro j _
        by_cases e : i = j
        · subst j
          simp only [missing, if_true,sub_zero]
          exact mul_le_of_le_one_right (hp.pos _) (v.box _ hx _).2
        simp only [missing,if_neg e,if_neg (Ne.symm e)]
        exact mul_nonpos_of_nonneg_of_nonpos (hp.pos _) (sub_nonpos.mpr (v.box _ hx _).2)
      _ = p i := by simp
  have t := hp.tot
  rw [Fin.sum_univ_three] at t
  linarith [l 0,l 1,l 2]

/-- Sharp alternative in dimension three, with arbitrary family size. -/
theorem dichotomy (v : Valid g A) (hg : 1/2 ≤ g) :
    (∀ x ∈ A, Anchor A x) ∨ (g = 1/2 ∧ A = triangle) := by
  by_cases h : ∀ x ∈ A, Anchor A x
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx,no⟩ := h
  obtain ⟨y,z,i,j,k,e⟩ := make_edges v hg hx no
  refine Or.inr ⟨(e.zero v hg).1,v.force hg ?_⟩
  rintro _ ⟨l,rfl⟩
  rcases e.d.split l with rfl|rfl|rfl
  · rw [← e.turn.eq_missing v hg]; exact e.hz
  · rw [← e.turn.turn.eq_missing v hg]; exact e.hy
  · rw [← e.eq_missing v hg]; exact e.hx

#print axioms make_edges
#print axioms Edges.pin
#print axioms Edges.one
#print axioms Valid.force
#print axioms dichotomy
end Replication.Probe
