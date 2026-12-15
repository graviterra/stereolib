import TetraStereo.Combinatorics.UniversalCellHinge

/-!
# Cartesian meaning of the obstacle model

A scene stores the fourth vertex in three coordinates and the point's
displacement along its fixed line. The Cartesian constraints independently
impose all four edge lengths, the half-space, the distance rule and the
angular energy. The two continuous coordinate maps preserve those tests.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Obstacle

open Energy HexagonStrip Set

abbrev Scene := V × ℝ

noncomputable def draw (q : Config) : Scene := (Hinge.D (project q),shift q)

def readScene (w : Scene) : Config := fromRing (Hinge.projectD w.1) w.2

theorem continuous_draw : Continuous draw :=
  (Hinge.continuous_D.comp continuous_project).prodMk continuous_shift

theorem continuous_readScene : Continuous readScene := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_snd
  exact (continuous_apply i).comp (Hinge.continuous_projectD.comp continuous_fst)

theorem continuous_centre : Continuous centre := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem read_draw (q : Config) : readScene (draw q) = q := by
  funext i
  cases i
  · rfl
  simp [readScene,draw,Hinge.projectD_D,fromRing,project]

theorem draw_read {w : Scene} (h : Hinge.Ring w.1) : draw (readScene w) = w :=
  Prod.ext (Hinge.recover h).2 rfl

/-- The first argument of the rule is squared Euclidean distance. -/
def room (contact : ℝ → ℝ → Prop) (a : ℝ) : Set Scene :=
  {w | Hinge.Ring w.1 ∧ 0 ≤ w.2 ∧ contact (‖w.1 - centre w.2‖^2) w.2 ∧
    Hinge.angular w.1 + w.2^2 ≤ a}

variable (contact : ℝ → ℝ → Prop) (a : ℝ)

theorem room_draw (q : Config) :
    draw q ∈ room contact a ↔ q ∈ space (fun p d => contact (gap p d) d) a := by
  have eq : Hinge.Ring (Hinge.D (project q)) ↔ project q ∈ region Hinge.hard Hinge.strain := by
    refine ⟨fun h => ?_,Hinge.edges⟩
    simpa only [Hinge.projectD_D] using (Hinge.recover h).1
  simp only [room,draw,mem_setOf_eq,space,gap,eq,Hinge.angular_eq]

theorem room_read {w : Scene} (hw : w ∈ room contact a) :
    readScene w ∈ space (fun p d => contact (gap p d) d) a := by
  rw [← room_draw,draw_read hw.1]
  exact hw

theorem room_embedded {w : Scene} (hw : w ∈ room contact a) :
    UniversalStereo.Separated Hinge.A Hinge.B Hinge.C w.1 ∧
    UniversalStereo.Separated Hinge.B Hinge.C w.1 Hinge.A :=
  Hinge.embedded hw.1

def Cartesian (contact : ℝ → ℝ → Prop) (a : ℝ) :=
  JoinedIn (room contact a) (Hinge.D (realPoint Hinge.start),0)
    (Hinge.D (realPoint Hinge.finish),0)

theorem cartesian_iff :
    Cartesian contact a ↔ Motion (fun p d => contact (gap p d) d) a := by
  have hs : draw (realPoint start) = (Hinge.D (realPoint Hinge.start),0) :=
    Prod.ext rfl Rat.cast_zero
  have hf : draw (realPoint finish) = (Hinge.D (realPoint Hinge.finish),0) :=
    Prod.ext rfl Rat.cast_zero
  rw [Cartesian,← hs,← hf]
  constructor
  · rintro ⟨γ,h⟩
    have lift : JoinedIn (space (fun p d => contact (gap p d) d) a)
        (readScene (draw (realPoint start))) (readScene (draw (realPoint finish))) :=
      ⟨γ.map continuous_readScene,fun t => room_read contact a (h t)⟩
    rwa [read_draw,read_draw] at lift
  rintro ⟨γ,h⟩
  exact ⟨γ.map continuous_draw,fun t => (room_draw contact a _).mpr (h t)⟩

def sceneRule : Mode → ℝ → ℝ → Prop
  | .contact => fun g u => u = 0 ∧ 1 ≤ g
  | .pinned => fun g u => u = 0 ∧ 1 < g
  | .sliding => fun g _ => 1 < g

theorem symbolic_cartesian (m : Mode) :
    a ∈ ray (symbolic m) ↔ Cartesian (sceneRule m) a := by
  rw [symbolic,spectrum_iff _ _ _ _ _ full,level_eq,cartesian_iff]
  cases m <;> rfl

theorem cartesian_weak {r : ℝ} (hr : 0 ≤ r) :
    Cartesian (fun g _ => (1+r)^2 ≤ g) a ↔ (1+r)^2 ≤ 13/5 ∧ 4+r^2 ≤ a :=
  (cartesian_iff _ a).trans (weak_iff hr)

theorem cartesian_strict {r : ℝ} (hr : 0 ≤ r) :
    Cartesian (fun g _ => (1+r)^2 < g) a ↔ (1+r)^2 < 13/5 ∧ 4+r^2 < a :=
  (cartesian_iff _ a).trans (strict_iff hr)

assert_kernel_only continuous_centre
assert_kernel_only read_draw
assert_kernel_only draw_read
assert_kernel_only room_embedded
assert_kernel_only cartesian_iff
assert_kernel_only symbolic_cartesian
assert_kernel_only cartesian_weak
assert_kernel_only cartesian_strict

end TetraStereo.Combinatorics.Universal.Cell.Obstacle
