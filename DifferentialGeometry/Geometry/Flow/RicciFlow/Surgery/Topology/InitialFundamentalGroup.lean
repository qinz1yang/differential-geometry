module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapFreeFactor
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteFreeFactors
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteIndecomposable
public import DifferentialGeometry.Topology.FundamentalGroup.FiniteGeneration.CompactFundamentalGroup
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem initial_fundamentalGroup_fg (P : OrientedThreeStage.{u}) (p : P.Carrier) :
    Group.FG (FundamentalGroup P.Carrier p) := by
  let M := P.toClosedOrientedManifold
  let c := ConnectedComponents.mk (show M.Carrier from p)
  let x : (M.component c).Carrier := ⟨p, rfl⟩
  let : Group.FG (FundamentalGroup (M.component c).Carrier x) :=
    DifferentialGeometry.Topology.compact_normed_charts_fundamentalGroup_fg ThreeSpace (M.component c).Carrier x
  let e := DifferentialGeometry.RicciFlow.Surgery.componentFundamentalGroupEquiv M c x
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

theorem initial_freeFactor_fg_complement (P : OrientedThreeStage.{u}) (p : P.Carrier)
    (G : Type u) [Group G]
    (h : DifferentialGeometry.GroupTheory.IsFreeFactor G (FundamentalGroup P.Carrier p)) :
    Group.FG G ∧ ∃ (K : Type u) (_ : Group K), Group.FG K ∧
      Nonempty (FundamentalGroup P.Carrier p ≃* Monoid.Coprod G K) := by
  let : Group.FG (FundamentalGroup P.Carrier p) := initial_fundamentalGroup_fg P p
  exact DifferentialGeometry.GroupTheory.freeFactor_fg_complement h

theorem initial_finiteIndecomposablePresentation
    (P : OrientedThreeStage.{u}) (p : P.Carrier) :
    DifferentialGeometry.GroupTheory.HasFiniteIndecomposablePresentation (FundamentalGroup P.Carrier p) := by
  let : Group.FG (FundamentalGroup P.Carrier p) := initial_fundamentalGroup_fg P p
  exact DifferentialGeometry.GroupTheory.finiteIndecomposablePresentation_of_fg (FundamentalGroup P.Carrier p)

end DifferentialGeometry.RicciFlow.Surgery
