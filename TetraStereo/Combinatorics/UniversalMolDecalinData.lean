import TetraStereo.OneCenter.ExplicitHydrogens
import TetraStereo.Combinatorics.UniversalStereoDecide

/-!
# Two explicit fused-ring inputs in the published SDF atom order

The graph is the molecule of Examples.DecalinFrames. The coordinates
reproduce Examples.DecalinPublishedCoordinates without importing its
full CIP ranking dependency tree. Data source: compounds_3d.sdf, VS211
and VS212, CIPValidationSuite/ValidationSuite commit
6b9f9db46dadc6749da8234b05164e1e0fb413b9, SHA-256
28a000b36506dabe5a45f6d7672451c61c6e34f3e0f027f2599000d850273325.
Atom indices start at zero. The stored integers are in 0.0001 Å units.
These two records illustrate a bounded model, not general bond thresholds.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDecalin
open TetraStereo.OneCenter HexagonStrip

def graph : RawMolecule := {
  atoms := (List.replicate 10 Element.C ++ List.replicate 18 Element.H).map AtomSpec.aliphatic
  bonds := [(0,2),(0,6),(0,1),(0,10),(1,3),(1,8),(1,11),(2,4),(3,5),(4,5),
    (6,7),(7,9),(8,9),(2,12),(2,13),(3,14),(3,15),(4,16),(4,17),(5,18),
    (5,19),(6,20),(6,21),(7,22),(7,23),(8,24),(8,25),(9,26),(9,27)].map
      fun (a,b) => ⟨a,b,.single⟩ }

abbrev Atom := Fin graph.atomCount

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ

def vs211 : List Point := [
  ⟨23063,-12280,-1137⟩, ⟨23059,-27931,-1330⟩, ⟨10648,-5513,-7002⟩, ⟨10171,-35138,-6320⟩,
  ⟨-2102,-12963,-3708⟩, ⟨-1722,-26482,-10480⟩, ⟨35478,-5521,-7009⟩, ⟨48225,-12972,-3711⟩,
  ⟨35946,-35144,-6314⟩, ⟨47842,-26494,-10478⟩, ⟨23067,-9565,9538⟩, ⟨23056,-30356,9350⟩,
  ⟨11559,-4728,-17919⟩, ⟨9937,4728,-3276⟩, ⟨6756,-41740,1709⟩, ⟨12351,-41888,-14612⟩,
  ⟨-10702,-7271,-7333⟩, ⟨-3264,-14049,7152⟩, ⟨-11078,-31871,-8465⟩, ⟨-1416,-25013,-21307⟩,
  ⟨36193,4723,-3291⟩, ⟨34566,-4744,-17927⟩, ⟨49386,-14054,7150⟩, ⟨56827,-7284,-7337⟩,
  ⟨33765,-41898,-14602⟩, ⟨39359,-41742,1718⟩, ⟨57196,-31885,-8462⟩, ⟨47535,-25028,-21305⟩]

def vs212 : List Point := [
  ⟨22974,-8693,-8087⟩, ⟨22992,-18107,-20305⟩, ⟨10399,127,-8103⟩, ⟨10178,-26513,-20816⟩,
  ⟨-2400,-8103,-9011⟩, ⟨-2213,-17566,-20997⟩, ⟨35586,30,-8020⟩, ⟨48349,-8301,-8766⟩,
  ⟨35648,-26774,-20506⟩, ⟨48168,-18057,-20481⟩, ⟨22915,-14743,1049⟩, ⟨23177,-11959,-29360⟩,
  ⟨10757,7074,-16539⟩, ⟨10127,6288,967⟩, ⟨9710,-33258,-12215⟩, ⟨10167,-32843,-29778⟩,
  ⟨-11040,-1376,-9780⟩, ⟨-3720,-13863,172⟩, ⟨-11238,-23710,-20984⟩, ⟨-2375,-11726,-30246⟩,
  ⟨35816,6261,939⟩, ⟨35374,6914,-16578⟩, ⟨49556,-13893,596⟩, ⟨56996,-1682,-9588⟩,
  ⟨35692,-33176,-29356⟩, ⟨35797,-33455,-11780⟩, ⟨57108,-24391,-20154⟩, ⟨48695,-12421,-29897⟩]

def atSite (x : List Point) (a : Atom) : Point := x.getD a.val ⟨0,0,0⟩

def q (x : List Point) (a : Coord Atom) : ℚ :=
  let v := atSite x a.1
  ((![v.x,v.y,v.z] a.2 : ℤ) : ℚ) / 10000

noncomputable def pose (x : List Point) : Atom → V :=
  decode (fun a => (q x a : ℝ))

/-- For the fixed atom numbering only. The second index is larger
and hydrogen indices begin at 10. All bonds in this graph are single. -/
def law (_i j order : ℕ) : Band :=
  if order = 0 then { lower := some (172/100) }
  else if j < 10 then .closed (150/100) (157/100)
  else .closed (109/100) (111/100)

theorem sizes : graph.atomCount = 28 ∧ graph.bonds.length = 29 ∧
    vs211.length = graph.atomCount ∧ vs212.length = graph.atomCount := by decide

theorem admitted : graph.StereochemicalAdmissible :=
  graph.stereochemicalAdmissible?_eq_true_iff.mp (by decide +kernel)

assert_kernel_only sizes
assert_kernel_only admitted
end TetraStereo.Combinatorics.UniversalStereo.MolDecalin
