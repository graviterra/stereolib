import TetraStereo.Combinatorics.UniversalHingePose
import TetraStereo.Combinatorics.UniversalHingeGuard
import TetraStereo.Combinatorics.UniversalHingeCircle

/-!
# Lifting scalar elimination back to a common spatial drawing

Temporary edges remain in the scene even after a series operation.
Thus every later lift avoids collisions with every earlier subnetwork,
including subnetworks attached to the same pair of vertices.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Growth (G H : Scene) (xs : List V) (es : List (V × V)) : Prop where
  clean : Clean H
  sites : H.sites = xs ++ G.sites
  nd : H.sites.Nodup
  old : G.bars ⊆ H.bars
  used : es ⊆ H.bars

variable {G H K : Scene} {a b x : V} {xs ys : List V} {es fs : List (V × V)}

theorem Growth.link (g : Growth G H xs es) (h : G.Links a b) : H.Links a b := g.old h

theorem Growth.chain (g : Growth G H xs es) (h : Growth H K ys fs) :
    Growth G K (ys ++ xs) (es ++ fs) := by
  refine ⟨h.clean,by rw [h.sites,g.sites,List.append_assoc],h.nd,g.old.trans h.old,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (fun m => h.old (g.used m)) (fun m => h.used m)

theorem Growth.insert (nd : G.sites.Nodup) (m : x ∉ G.sites) (h : Clean (G.insert a b x)) :
    Growth G (G.insert a b x) [x] [] :=
  ⟨h,rfl,List.nodup_cons.mpr ⟨m,nd⟩,fun _ e => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ e),List.nil_subset _⟩

theorem Growth.incident (g : Growth G H xs es) (e : Net.Incident es a b) :
    a ∈ H.sites ∧ b ∈ H.sites ∧ a ≠ b := by
  rcases e with e|e
  · exact g.clean.ends (g.used e)
  obtain ⟨u,v,w⟩ := g.clean.ends (a:=b) (b:=a) (g.used e)
  exact ⟨v,u,w.symm⟩

theorem Growth.drawing (g : Growth G H xs es) : Net.Drawing (xs ++ G.sites) es := by
  rw [← g.sites]
  refine ⟨g.nd,?_,?_,?_⟩
  · intro u v w e f h
    obtain ⟨hu,hv,uv⟩ := g.incident e
    obtain ⟨_,hw,vw⟩ := g.incident f
    exact g.clean.bent hu hv hw uv h vw
  · intro u v w z e f h s t _ _
    exact (g.clean.good (g.used e) (g.used f) h).1.disjoint s t
  intro u v w e m i j t eq
  obtain ⟨hu,hv,uv⟩ := g.clean.ends (a:=u) (b:=v) (g.used e)
  exact (g.clean.bent hu hv m uv i.symm j.symm).not_parallel t (by rw [eq,add_sub_cancel_left])

theorem Clean.lift (h : Clean G) (base : G.Links a b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (i : r < s+‖a-b‖) (j : s < r+‖a-b‖) (k : ‖a-b‖ < r+s) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ x ∉ G.sites ∧ Clean (G.insert a b x) := by
  obtain ⟨S,u,v⟩ := h.safe base
  obtain ⟨x,hx,hy,t⟩ := circle_avoid a b r s hr hs (h.ends base).2.2 i j k S
    (fun q hq => ⟨(u q hq).ne,Or.inr (u q hq)⟩)
  exact ⟨x,hx,hy,v x t⟩

namespace Net

theorem place {N : Net} (fit : N.Fits ‖a-b‖) (h : Clean G) (nd : G.sites.Nodup)
    (base : G.Links a b) : ∃ H xs es, N.Pose a b xs es ∧ Growth G H xs es := by
  induction N generalizing G a b with
  | leaf w =>
    exact ⟨G,[],[(a,b)],.leaf fit,h,rfl,nd,List.Subset.refl _,by
      intro e he
      rw [List.mem_singleton.mp he]
      exact base⟩
  | parallel P Q l r =>
    rw [Fits] at fit
    obtain ⟨H,xs,es,p,g⟩ := l fit.1 h nd base
    obtain ⟨K,ys,fs,q,f⟩ := r fit.2 g.clean g.nd (g.link base)
    exact ⟨K,_,_,.parallel p q,g.chain f⟩
  | series P Q l r =>
    rw [Fits] at fit
    obtain ⟨u,v,hu,hv,i,j,k⟩ := fit
    obtain ⟨x,e,f,m,c⟩ := h.lift base (fits_pos hu) (fits_pos hv) i j k
    have step := Growth.insert nd m c
    rw [← e,norm_sub_rev] at hu
    rw [← f] at hv
    obtain ⟨H,xs,es,p,g⟩ := l hu c step.nd ((Scene.insert_links ..).mpr (.inl ⟨rfl,rfl⟩))
    obtain ⟨K,ys,fs,q,z⟩ := r hv g.clean g.nd
      (g.link ((Scene.insert_links ..).mpr (.inr (.inl ⟨rfl,rfl⟩))))
    exact ⟨K,_,_,.series p q,step.chain (g.chain z)⟩

def start (a b : V) := Scene.mk [a,b] [(a,b)]

theorem clean_start (h : a ≠ b) : Clean (start a b) := by
  constructor
  · simp [Scene.Links,start,h]
  · intro i j k hi hj hk ij ik jk
    simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hi hj hk
    grind
  · simp [Scene.Links,start,Far]
    grind

theorem embedded_iff (N : Net) (a b : V) : N.Embedded a b ↔ N.Fits ‖a-b‖ := by
  refine ⟨fun h => h.loose.fits,fun f => ?_⟩
  have ab := sub_ne_zero.mp (norm_pos_iff.mp (fits_pos f))
  obtain ⟨_,_,_,p,g⟩ := place f (clean_start ab) (by simp [start,ab]) (by simp [start,Scene.Links])
  exact ⟨_,_,p,g.drawing⟩

theorem embedded_of_loose {N : Net} (h : N.Loose a b) : N.Embedded a b :=
  (embedded_iff ..).mpr h.fits

theorem solve_spatial (N : Net) (a b : V) :
    (∃ w, N.solve = some w ∧ w.Holds ‖a-b‖) ↔ N.Embedded a b := by
  rw [embedded_iff,solve_iff]

theorem accept_spatial (N : Net) :
    N.acceptM.out = true ↔ ∃ a b, N.Embedded a b := by
  rw [acceptM_iff]
  constructor
  · rintro ⟨d,f⟩
    have eq : ‖(!₂[1,0,0] : V)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
      simp [Fin.sum_univ_succ]
    have one : ‖(!₂[1,0,0] : V)‖ = 1 := by nlinarith [norm_nonneg (!₂[1,0,0] : V)]
    refine ⟨d • (!₂[1,0,0] : V),0,(embedded_iff ..).mpr ?_⟩
    rwa [sub_zero,norm_smul,one,mul_one,Real.norm_eq_abs,abs_of_pos (fits_pos f)]
  rintro ⟨a,b,h⟩
  exact ⟨_,(embedded_iff ..).mp h⟩

assert_kernel_only place
assert_kernel_only embedded_of_loose
assert_kernel_only solve_spatial
assert_kernel_only accept_spatial
end Net
end
end TetraStereo.Combinatorics.Universal.Hinge
