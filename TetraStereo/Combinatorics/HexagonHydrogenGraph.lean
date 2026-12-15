import TetraStereo.Combinatorics.HexagonHydrogenArms
import TetraStereo.Combinatorics.HexagonFrameTwo

/-!
# The two forced induced subgraphs

The vertices are named by their triples in the local frame and bonds by
explicit pairs of names. Every edge and non-edge is checked. Ambient
carbon atoms outside the selected subgraph need not lie in this chart.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Template where
  sites : List Code
  bonds : List (Code × Code)

def coreSites (i j : Bool) : List Code :=
  [K.X,K.A,K.B,K.U,K.first i,K.I,K.W,K.second j,K.Y]

def coreBonds (i j : Bool) : List (Code × Code) :=
  [(K.A,K.X),(K.X,K.B),
   (K.A,K.U),(K.U,K.first i),(K.first i,K.I),(K.I,K.B),
   (K.A,K.W),(K.W,K.second j),(K.second j,K.Y),(K.Y,K.B)]

/-- A subdivided K4 with poles A, B and the two chair sites. -/
def adamantane : Template :=
  ⟨coreSites false false ++ [K.R],
   coreBonds false false ++ [(K.Cf,K.R),(K.R,K.Df)]⟩

/-- Two chair cycles joined by three links and three peripheral arms. -/
def bridged : Template :=
  ⟨coreSites true false ++ [K.M,K.N,K.R,K.P,K.Q,K.K₁,K.L,K.S,K.T],
   coreBonds true false ++
    [(K.X,K.M),(K.M,K.N),(K.N,K.Ct),
     (K.Df,K.R),(K.U,K.P),(K.P,K.R),(K.R,K.Q),(K.Q,K.I),
     (K.W,K.K₁),(K.K₁,K.L),(K.L,K.P),(K.Y,K.S),(K.S,K.T),(K.T,K.Q)]⟩

def dibarrelane : Template :=
  ⟨coreSites true true ++ [K.M,K.N,K.E,K.F],
   coreBonds true true ++
    [(K.X,K.M),(K.M,K.N),(K.N,K.Ct),(K.X,K.E),(K.E,K.F),(K.F,K.Dt)]⟩

abbrev Linked (g : Template) (x y : Code) := (x,y) ∈ g.bonds ∨ (y,x) ∈ g.bonds

/-- Both directions of the induced-edge condition, including absence
of coincidences. -/
abbrev Exact (g : Template) : Prop :=
  g.sites.Nodup ∧ g.bonds.Nodup ∧
  (∀ e ∈ g.bonds, e.1 ∈ g.sites ∧ e.2 ∈ g.sites ∧ (e.2,e.1) ∉ g.bonds) ∧
  ∀ x ∈ g.sites, ∀ y ∈ g.sites, (sq (x-y) = 0 ↔ x=y) ∧ (sq (x-y) = 27 ↔ Linked g x y)

def exactCheck (g : Template) : Bool :=
  decide (g.sites.Nodup ∧ g.bonds.Nodup) &&
  g.bonds.all (fun e => decide (e.1 ∈ g.sites ∧ e.2 ∈ g.sites ∧ (e.2,e.1) ∉ g.bonds)) &&
  g.sites.all (fun x => g.sites.all (fun y =>
    decide ((sq (x-y) = 0 ↔ x=y) ∧ (sq (x-y) = 27 ↔ Linked g x y))))

theorem check_spec (g : Template) (h : exactCheck g = true) : Exact g := by
  simpa only [exactCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc,
    Exact] using h

theorem adamantane_exact :
    Exact adamantane ∧ adamantane.sites.length = 10 ∧ adamantane.bonds.length = 12 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem bridged_exact :
    Exact bridged ∧ bridged.sites.length = 18 ∧ bridged.bonds.length = 24 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

theorem dibarrelane_exact :
    Exact dibarrelane ∧ dibarrelane.sites.length = 13 ∧ dibarrelane.bonds.length = 16 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

def Induced (C : V → Prop) (g : Template) (f : Code → V) : Prop :=
  (∀ x ∈ g.sites, C (f x)) ∧
  (∀ x ∈ g.sites, ∀ y ∈ g.sites, f x = f y → x = y) ∧
  (∀ x ∈ g.sites, ∀ y ∈ g.sites, ‖f x - f y‖^2 = 1 ↔ Linked g x y)

def Contains (C : V → Prop) (g : Template) : Prop := ∃ f, Induced C g f

variable {C : V → Prop} {H : V → V → Prop} {O a b c : V}

theorem induced_chart {g : Template} (T : Tetra a b c) (e : Exact g)
    (h : ∀ x ∈ g.sites, Has C O a b c x) : Induced C g (point O a b c) := by
  refine ⟨h,?_,?_⟩
  · intro x hx y hy hxy
    by_contra hn
    exact distinct_points T O (mt (e.2.2.2 x hx y hy).1.mp hn) hxy
  · intro x hx y hy
    rw [sq_point T, ← (e.2.2.2 x hx y hy).2]
    constructor
    · intro he
      exact_mod_cast (show (sq (x-y) : ℝ) = 27 by linarith only [he])
    · intro he
      rw [he]
      norm_num

theorem core_mem {i j : Bool} (p : Core C O a b c i j) :
    ∀ x ∈ coreSites i j, Has C O a b c x := by
  simp only [coreSites,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const,and_true]
  exact ⟨p.X,p.A,p.B,p.U,p.C₁,p.I,p.W,p.D,p.Y⟩

theorem chair_chair (G : Base C H) (T : Tetra a b c) (p : Pair C O a b c false false) :
    Induced C adamantane (point O a b c) := by
  apply induced_chart T adamantane_exact.1
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact core_mem p.core x h
  have hs : x = K.R := List.mem_singleton.mp h
  rw [hs]
  exact common_vertex G T p.core

theorem boat_chair (G : Strong C H) (T : Tetra a b c) (p : Pair C O a b c true false) :
    Induced C bridged (point O a b c) := by
  apply induced_chart T bridged_exact.1
  have a' := mixed_sites G T p.core
  have extra : ∀ x ∈ [K.M,K.N,K.R,K.P,K.Q,K.K₁,K.L,K.S,K.T], Has C O a b c x := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      forall_const,and_true]
    exact ⟨a'.M,a'.N,a'.R,a'.P,a'.Q,a'.K₁,a'.L,a'.S,a'.T⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (core_mem p.core x) (extra x)

theorem normal_completion {i j : Bool} (G : Strong C H) (T : Tetra a b c)
    (p : Pair C O a b c i j) : Contains C adamantane ∨ Contains C bridged := by
  cases i <;> cases j
  · exact .inl ⟨_,chair_chair (strong_base G) T p⟩
  · exact .inr ⟨_,boat_chair G T.fourth p.flip⟩
  · exact .inr ⟨_,boat_chair G T p⟩
  · exact (double_excluded G T p.core).elim

/-- From the metric two-edge overlap, without an input chart. -/
theorem forced_completion {X A B U F Z W D Y : V} (G : Strong C H)
    (localData : Two X A B U F Z W D Y) (hX : C X) (hA : C A) (hB : C B)
    (hU : C U) (hF : C F) (hZ : C Z) (hW : C W) (hD : C D) (hY : C Y) :
    Contains C adamantane ∨ Contains C bridged := by
  obtain ⟨a,b,c,i,j,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := localData.normal
  exact normal_completion (i:=i) (j:=j) (O:=X) G ht ⟨hX,hA,hB,hU,hF,hZ,hW,hD,hY⟩

assert_kernel_only adamantane_exact
assert_kernel_only bridged_exact
assert_kernel_only dibarrelane_exact
assert_kernel_only induced_chart
assert_kernel_only chair_chair
assert_kernel_only boat_chair
assert_kernel_only normal_completion
assert_kernel_only forced_completion

end
end TetraStereo.Combinatorics.HexagonHydrogen
