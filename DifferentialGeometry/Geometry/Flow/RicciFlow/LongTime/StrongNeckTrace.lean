module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

structure RegularOpenBackwardTraceWithCrossings (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) : Prop where
  survive : ∀ x ∈ U,
    Nonempty (BackwardPointTrace H first (Fin.last H.eventCount) (Fin.le_last first) x)
  localDiffeo : ∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount),
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (fun x : U =>
      H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
        ⟨x.1, survive x.1 x.2⟩)

namespace RegularOpenBackwardTraceWithCrossings

variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier}

def atStage (E : RegularOpenBackwardTraceWithCrossings H first U) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) : U → (H.stage j).Carrier := fun x =>
  H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
    ⟨x.1, E.survive x.1 x.2⟩

theorem atStage_isLocalDiffeomorph (E : RegularOpenBackwardTraceWithCrossings H first U)
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) :
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (E.atStage j hj hl) :=
  E.localDiffeo j hj hl

theorem atStage_last (E : RegularOpenBackwardTraceWithCrossings H first U) (x : U) :
    E.atStage (Fin.last H.eventCount) (Fin.le_last first) le_rfl x = x.1 :=
  H.backwardSurvivorMap_last first (Fin.last H.eventCount) (Fin.le_last first) _

theorem atStage_crossing (E : RegularOpenBackwardTraceWithCrossings H first U) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (hl : i.succ ≤ Fin.last H.eventCount) (x : U) :
    (H.event i).RegularCrossing
      (E.atStage i.castSucc hf ((Fin.castSucc_lt_succ (i := i)).le.trans hl) x)
      (E.atStage i.succ (hf.trans (Fin.castSucc_lt_succ (i := i)).le) hl x) :=
  (Classical.choice (E.survive x.1 x.2)).crossing i hf hl

end RegularOpenBackwardTraceWithCrossings

theorem ofBot (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1)) :
    RegularOpenBackwardTraceWithCrossings H first ⊥ where
  survive x hx := absurd hx (by simp)
  localDiffeo j hj hl x := by
    have hx : x.1 ∈ (⊥ : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) := x.2
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_bot] at hx
    exact absurd hx (Set.notMem_empty _)

theorem ofLast (H : ObservedHistory.{u})
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) :
    RegularOpenBackwardTraceWithCrossings H (Fin.last H.eventCount) U where
  survive x _ := ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x⟩
  localDiffeo j hj hl := by
    obtain rfl : j = Fin.last H.eventCount := le_antisymm hl hj
    have hfun : (fun x : U => H.backwardSurvivorMap (Fin.last H.eventCount)
        (Fin.last H.eventCount) (Fin.le_last _) (Fin.last H.eventCount) hj hl
        ⟨x.1, ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x.1⟩⟩) = Subtype.val :=
      funext fun x => H.backwardSurvivorMap_last _ _ _ _
    rw [hfun]
    exact isLocalDiffeomorph_subtype_val U

end DifferentialGeometry.RicciFlow.LongTime
