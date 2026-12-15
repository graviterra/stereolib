import TetraStereo.Combinatorics.UniversalGaugeMinimum

/-! # Pair costs compile to weighted contrapositives

The two positions can coincide. The same ordered or unordered pair may occur
many times. No independence of observations, graph, or geometry is assumed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

structure Reading (I W : Type) where
  left : I
  right : I
  cost : Bool → Bool → W

def Fits (val : W → ℝ) (rs : List (Reading I W)) (ε : ℝ) (x : I → Bool) :=
  ∀ r ∈ rs, val (r.cost (x r.left) (x r.right)) ≤ ε

structure Ban (I W : Type) where
  u : Lit I
  v : Lit I
  w : W

def Reading.ban (r : Reading I W) (a b : Bool) : Ban I W :=
  ⟨(r.left,a),(r.right,b),r.cost a b⟩

def Reading.bans (r : Reading I W) :=
  [r.ban false false,r.ban false true,r.ban true false,r.ban true true]

theorem Reading.mem (r : Reading I W) (k : Ban I W) :
    k ∈ r.bans ↔ ∃ a b, k = r.ban a b := by
  simp [bans,Bool.exists_bool,or_assoc]

def Respects (val : W → ℝ) (bs : List (Ban I W)) (ε : ℝ) (x : I → Bool) :=
  ∀ k ∈ bs, Chosen x k.u → Chosen x k.v → val k.w ≤ ε

variable {o : Ops W} {val : W → ℝ} {ε : ℝ} {x : I → Bool}
  {bs : List (Ban I W)} {rs : List (Reading I W)} {ls : List (Lit I)}

theorem respects_iff : Respects val (rs.flatMap Reading.bans) ε x ↔ Fits val rs ε x := by
  constructor
  · intro h r hr
    exact h (r.ban (x r.left) (x r.right))
      (List.mem_flatMap.mpr ⟨r,hr,(r.mem _).mpr ⟨_,_,rfl⟩⟩) rfl rfl
  intro h k hk u v
  obtain ⟨r,hr,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨a,b,rfl⟩ := (r.mem k).mp hk
  change x r.left = a at u
  change x r.right = b at v
  subst a b
  exact h r hr

section
variable [DecidableEq I]

def write [DecidableEq A] (o : Ops W) (D : Grid A W) (a b : A) (w : W) : Grid A W :=
  fun i j => if i = a ∧ j = b then o.hi (D i j) w else D i j

def insertBan (o : Ops W) (D : Grid (Lit I) W) (k : Ban I W) :=
  write o (write o D k.u (opp k.v) k.w) k.v (opp k.u) k.w

def build (o : Ops W) (bs : List (Ban I W)) :=
  bs.foldl (insertBan o) (fun _ _ => o.zero)

def Ban.points (k : Ban I W) (i j : Lit I) :=
  (i = k.u ∧ j = opp k.v) ∨ (i = k.v ∧ j = opp k.u)

theorem arc_write [DecidableEq A] (h : Interprets o val)
    (D : Grid A W) (a b i j : A) (w : W) :
    Arc val ε (write o D a b w) i j ↔ Arc val ε D i j ∨ (ε < val w ∧ i = a ∧ j = b) := by
  by_cases e : i = a ∧ j = b <;> simp [Arc,write,e,h.hi]

theorem arc_build (h : Interprets o val) (i j : Lit I) :
    Arc val ε (build o bs) i j ↔ ε < 0 ∨ ∃ k ∈ bs, ε < val k.w ∧ k.points i j := by
  suffices ∀ D, Arc val ε (bs.foldl (insertBan o) D) i j ↔
      Arc val ε D i j ∨ ∃ k ∈ bs, ε < val k.w ∧ k.points i j by
    simpa only [build,Arc,h.zero] using this (fun _ _ => o.zero)
  induction bs with
  | nil => simp
  | cons k ks ih =>
    intro D
    rw [List.foldl_cons, ih, insertBan, arc_write h, arc_write h]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    unfold Ban.points
    simp only [and_or_left,or_assoc]

theorem build_dual (h : Interprets o val) : Dual (Arc val ε (build o bs)) := by
  intro i j e
  rw [arc_build h] at e ⊢
  rcases e with e | ⟨k,hk,hw,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact .inl e
  · exact .inr ⟨k,hk,hw,.inr ⟨opp_opp _,rfl⟩⟩
  exact .inr ⟨k,hk,hw,.inl ⟨opp_opp _,rfl⟩⟩

theorem build_iff (h : Interprets o val) (he : 0 ≤ ε) :
    Models (Arc val ε (build o bs)) x ↔ Respects val bs ε x := by
  constructor
  · intro m k hk u v
    by_contra! bad
    exact (chosen_opp x k.v).mp (m _ _ ((arc_build h _ _).mpr
      (.inr ⟨k,hk,bad,.inl ⟨rfl,rfl⟩⟩)) u) v
  intro ok i j e u
  rcases (arc_build h _ _).mp e with e | ⟨k,hk,hw,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact (not_lt.mpr he e).elim
  · exact (chosen_opp _ _).mpr fun v => hw.not_ge (ok k hk u v)
  exact (chosen_opp _ _).mpr fun v => hw.not_ge (ok k hk v u)

def prepare (o : Ops W) (rs : List (Reading I W)) (ls : List (Lit I)) :=
  close o (build o (rs.flatMap Reading.bans)) ls

theorem optimum_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    val (critical o (prepare o rs ls) ls) ≤ ε ↔
      0 ≤ ε ∧ ∃ x, Fits val rs ε x := by
  rw [prepare,critical_iff h cover,← models_iff (build_dual h)]
  exact and_congr_right fun he => exists_congr fun _ =>
    (build_iff h he).trans respects_iff

theorem optimum_fits (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    let b := best o (prepare o rs ls) ls
    0 ≤ val b.1 ∧ Fits val rs (val b.1) b.2 := by
  have b := best_sound (D := build o (rs.flatMap Reading.bans)) h cover (fun _ => build_dual h)
  exact ⟨b.1,respects_iff.mp ((build_iff h b.1).mp b.2)⟩

end

assert_kernel_only respects_iff
assert_kernel_only arc_build
assert_kernel_only build_dual
assert_kernel_only build_iff
assert_kernel_only optimum_iff
assert_kernel_only optimum_fits

end TetraStereo.Combinatorics.UniversalStereo.Gauge
