module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Boundary.ClosedModel

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Boundary DifferentialGeometry.Geometry.Collapse

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  (M : Boundary.ClosedModel W g)

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi_bij (x : M.X) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model M.ψ x) :=
  (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective

def _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.orientation_UL : ManifoldOrientation (𝓡 3) M.X 3 :=
  Topology.Manifold.manifoldOrientationPullback (𝓡 3) W.model finrank_euclideanSpace_fin M.ψ
    M.ψ.contMDiff M.psi_bij W.orientation

abbrev _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.carrier : CompactCarrier.{0} where
  kind := .closed
  Carrier := M.X
  orientation := M.orientation_UL

def _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi : M.carrier.Carrier ≃ₘ⟮M.carrier.model, W.model⟯ W.Carrier := M.ψ

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi_UL_preservesOrientation :
    M.psi.preservesOrientation M.carrier.orientation W.orientation := by
  rintro (x : M.X)
  refine Eq.trans ?_ (Topology.Manifold.orientation_map_manifoldOrientationPullback (𝓡 3)
    W.model finrank_euclideanSpace_fin M.ψ M.ψ.contMDiff M.psi_bij W.orientation x)
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x ≃ₗ[ℝ]
      TangentSpace W.model (M.ψ x) => Orientation.map (Fin 3) L (M.orientation_UL.orientation x))
    (LinearEquiv.ext fun v => rfl)

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.curvatureRadius_ne_top (hfin : ∀ p, curvatureRadius g p ≠ ⊤) (p : M.X) :
    curvatureRadius M.gX p ≠ ⊤ := by
  rw [M.curvatureRadius_eq]
  exact hfin _

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.closedCollapseHypotheses {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (h : Collapse.closedCollapseHypotheses W g K A w₀) :
    Collapse.closedCollapseHypotheses M.carrier M.gX K A w₀ := by
  refine ⟨?_, ?_, ?_⟩
  · have hb := M.ψ.preimage_boundary (n := ∞) (by simp)
    rw [h.1] at hb
    exact hb.symm.trans (Set.preimage_empty)
  · rintro (p : M.X) r hr hrad
    have e1 : curvatureRadius g (M.ψ p) = ENNReal.ofReal r := by
      rw [← M.curvatureRadius_eq]
      exact hrad
    exact (M.ballVolume_eq p r).trans_le (h.2.1 (M.ψ p) r hr e1)
  · rintro (p : M.X) w r hw hw' hr hrad hvol k hk (q : M.X) hq
    have e1 : ENNReal.ofReal r < curvatureRadius g (M.ψ p) := by
      rw [← M.curvatureRadius_eq]
      exact hrad
    have e2 : ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g (M.ψ p) r := by
      rw [← M.ballVolume_eq]
      exact hvol
    have e3 : M.ψ q ∈ riemannianBallOf g (M.ψ p) r := (M.ball_eq_preimage p r).le hq
    have e4 := h.2.2 (M.ψ p) w r hw hw' hr e1 e2 k hk (M.ψ q) e3
    rw [← M.curvatureDerivativeNorm_eq] at e4
    exact e4

end DifferentialGeometry.Geometry.Boundary.ClosedModel

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Boundary

theorem closed_aux_univ {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (hDI : ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Riemannian.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hfin : ∀ p, curvatureRadius g p ≠ ⊤) (hcol : closedCollapseHypotheses W g K A w₀) :
    Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        Riemannian.SectionalBoundedBelow g' 0) := by
  obtain ⟨M⟩ := Boundary.nonempty_closedModel W g ⟨hcol.1, inferInstance⟩
  have : ConnectedSpace M.carrier.Carrier :=
    M.ψ.toHomeomorph.connectedSpace_iff.mpr inferInstance
  rcases hDI M.carrier M.gX (M.curvatureRadius_ne_top hfin)
      (M.closedCollapseHypotheses hcol) with ⟨⟨G₀⟩⟩ | ⟨-, g₀, hg₀⟩
  · exact Or.inl ⟨G₀.liftAlong M.psi M.psi_UL_preservesOrientation⟩
  · exact Or.inr ⟨hcol.1, Diffeomorph.pullbackMetricCross g₀ M.psi.symm,
      sectionalBoundedBelow_pullbackMetricCross g₀ M.psi.symm hg₀⟩

end DifferentialGeometry.Geometry.Collapse
