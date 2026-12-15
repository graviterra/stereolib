import TetraStereo.Combinatorics.UniversalHingeAvoid

/-!
# A right angle cannot block a clean extension

Each requested new arm must be skew and nonorthogonal to every disjoint
old bar. Its forbidden coplanarity plane can contain the circle only if
the old bar is orthogonal to the base. Its forbidden orthogonality plane
can contain the circle only if the old bar is parallel to the base.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {a b c d x : V}

theorem plane_across (h : Bent a c d)
    (g : b ≠ c → b ≠ d → ⟪b-a,d-c⟫_ℝ ≠ 0) :
    Across a b (cp (c-a) (d-a)) := by
  let n := cp (c-a) (d-a)
  have u : ⟪n,c-a⟫_ℝ = 0 := normal_left ..
  have v : ⟪n,d-a⟫_ℝ = 0 := normal_right ..
  by_cases bc : b = c
  · subst c; exact normal_nonparallel h u
  by_cases bd : b = d
  · subst d; exact normal_nonparallel h v
  have e : ⟪n,d-c⟫_ℝ = 0 := by
    rw [← sub_sub_sub_cancel_right d c a,inner_sub_right,u,v,sub_self]
  rintro ⟨t,eq⟩
  unfold n at e
  rw [eq,real_inner_smul_left] at e
  have ht := (mul_eq_zero.mp e).resolve_right (g bc bd)
  apply h
  rw [eq,ht,zero_smul]

theorem bar_across (bc : Bent a c d)
    (g : b ≠ c → b ≠ d → Skew a b c d) : Across a b (d-c) := by
  rintro ⟨t,eq⟩
  by_cases e : b = c
  · subst c
    exact bc.swap.not_parallel (-t) (by rw [neg_smul,← smul_neg,neg_sub]; exact eq)
  by_cases f : b = d
  · subst d
    exact bc.flip.swap.not_parallel t (by rw [← neg_sub b c,eq,← smul_neg,neg_sub])
  exact (g e f).not_parallel t eq

theorem Safe.one_bar (h : Bent a c d)
    (g : b ≠ c → b ≠ d → Good a b c d) : Safe a b (fun x => Good a x c d) := by
  have f := Safe.plane (plane_across h (fun i j => (g i j).2)) a
  have k := Safe.plane (bar_across h (fun i j => (g i j).1)) a
  refine (f.both k).weaken fun x e => ?_
  rw [normal_dot] at e
  exact ⟨e.1,by rw [real_inner_comm]; exact e.2⟩

variable {G : Scene}

def Arm (G : Scene) (a x : V) :=
  ∀ {c d}, G.Links c d → Far a x c d → Good a x c d

theorem Clean.arm (h : Clean G) (ha : a ∈ G.sites)
    (g : ∀ {c d}, G.Links c d → Far a b c d → Good a b c d) :
    Safe a b (Arm G a) := by
  let R := fun (e : V × V) (x : V) => Far a x e.1 e.2 → Good a x e.1 e.2
  have f : ∀ e ∈ G.bars, Safe a b (R e) := by
    rintro ⟨c,d⟩ he
    by_cases ac : a = c
    · exact Safe.free fun _ far => (far.1 ac).elim
    by_cases ad : a = d
    · exact Safe.free fun _ far => (far.2.1 ad).elim
    obtain ⟨hc,hd,cd⟩ := h.ends (a:=c) (b:=d) he
    have t := h.bent ha hc hd ac ad cd
    exact (Safe.one_bar t (fun i j => g he ⟨ac,ad,i,j⟩)).weaken (fun _ ok _ => ok)
  refine (Safe.each _ R f).weaken fun x hx c d e => hx (c,d) e

def Scene.insert (G : Scene) (a b x : V) :=
  Scene.mk (x::G.sites) ((a,x)::(x,b)::G.bars)

theorem Scene.insert_sites (G : Scene) (a b x : V) : (G.insert a b x).sites = x::G.sites := rfl

theorem Scene.insert_links (G : Scene) (a b x c d : V) :
    (G.insert a b x).Links c d ↔ (c = a ∧ d = x) ∨ (c = x ∧ d = b) ∨ G.Links c d := by
  simp [Scene.Links,Scene.insert]

theorem Clean.insert (h : Clean G) (base : G.Links a b) (hx : x ∉ G.sites)
    (bend : ∀ c ∈ G.sites, ∀ d ∈ G.sites, c ≠ d → Bent c d x)
    (left : Arm G a x) (right : Arm G b x) : Clean (G.insert a b x) := by
  obtain ⟨ha,hb,_⟩ := h.ends base
  constructor
  · intro i j e
    rcases (Scene.insert_links ..).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
    · exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_self ..,fun f => hx (f ▸ ha)⟩
    · exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hb,fun f => hx (f.symm ▸ hb)⟩
    obtain ⟨hi,hj,ne⟩ := h.ends e
    exact ⟨List.mem_cons_of_mem _ hi,List.mem_cons_of_mem _ hj,ne⟩
  · intro i j k hi hj hk ij ik jk
    simp only [Scene.insert_sites,List.mem_cons] at hi hj hk
    rcases hi with rfl|hi
    · exact (bend j (hj.resolve_left ij.symm) k (hk.resolve_left ik.symm) jk).flip.swap
    rcases hj with rfl|hj
    · exact (bend i hi k (hk.resolve_left jk.symm) ik).flip
    rcases hk with rfl|hk
    · exact bend i hi j hj ij
    exact h.bent hi hj hk ij ik jk
  intro i j k l e0 f0 far
  rcases (Scene.insert_links ..).mp e0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e <;>
    rcases (Scene.insert_links ..).mp f0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|f
  · exact (far.1 rfl).elim
  · exact (far.2.2.1 rfl).elim
  · exact left f far
  · exact (far.2.1 rfl).elim
  · exact (far.1 rfl).elim
  · exact (right f far.rev).rev
  · exact (left e far.symm).symm
  · exact (right e far.symm.rev).rev.symm
  · exact h.good e f far

theorem Clean.safe (h : Clean G) (base : G.Links a b) :
    Safe a b (fun x => x ∉ G.sites ∧ Clean (G.insert a b x)) := by
  obtain ⟨ha,hb,ab⟩ := h.ends base
  have k := h.arm ha (h.good base)
  have m := h.arm hb (fun e f => (h.good base e f.rev).rev)
  refine ((Safe.points ab G.sites).both (k.both m.symm)).weaken fun x g => ?_
  exact ⟨g.1.1,h.insert base g.1.1 g.1.2 g.2.1 g.2.2⟩

assert_kernel_only plane_across
assert_kernel_only bar_across
assert_kernel_only Safe.one_bar
assert_kernel_only Clean.arm
assert_kernel_only Clean.insert
assert_kernel_only Clean.safe
end
end TetraStereo.Combinatorics.Universal.Hinge
