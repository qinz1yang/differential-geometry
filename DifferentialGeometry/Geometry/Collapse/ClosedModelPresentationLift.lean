module

public import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveBoundaryGraphPresentationModelLift

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem nonempty_boundaryModel_oriented (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) :
    ∃ M : BoundaryCuspModel W g B,
      M.ψ.preservesOrientation M.W₀.orientation W.orientation := by
  let S : SmallManifoldModel (I := W.model) W.Carrier := smallManifoldModel
  have kS : CompactSpace S.Carrier := S.diffeo.toHomeomorph.symm.compactSpace
  obtain ⟨o₀, ho⟩ := S.exists_orientation W.orientation
  let W₀ : CompactCarrier.{0} := { kind := W.kind, Carrier := S.Carrier, orientation := o₀ }
  let ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier := S.diffeo
  have cS : ConnectedSpace W₀.Carrier := (ψ.toHomeomorph.connectedSpace_iff).mpr inferInstance
  refine ⟨{
    W₀ := W₀
    connected₀ := cS
    ψ := ψ
    g₀ := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ
    metric_eq := rfl
    B₀ := B.pullback ψ
    count_eq := rfl
    component_eq := fun i => image_preimage_eq _ ψ.surjective
    collar_toFun := fun i => by
      funext q
      exact ψ.apply_symm_apply _
    collar_cusp := fun i => rfl }, ?_⟩
  have h' := Diffeomorph.preservesOrientation_symm ho
  have he : S.diffeo.symm.symm = S.diffeo := by
    ext x
    rfl
  rw [he] at h'
  exact h'

theorem a01_boundary_lift (K : ℕ) (A : ℝ → ℝ)
    (h0 : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨w₀, hw₀, hwu, H⟩ := h0
  refine ⟨w₀, hw₀, hwu, fun W _ g B hvc hcd => ?_⟩
  obtain ⟨M, hψ⟩ := nonempty_boundaryModel_oriented W g B
  have := M.connected₀
  obtain ⟨G₀, e₀, he₀⟩ := H M.W₀ M.g₀ M.B₀ (BoundaryModel.boundaryVolumeCollapsed_iff.mpr hvc)
    (BoundaryModel.curvatureDerivativesControlled_iff.mpr hcd)
  refine ⟨G₀.liftAlong M.ψ hψ, (finCongr M.count_eq.symm).trans e₀, fun i => ?_⟩
  refine (Geometrization.GraphPresentation.RawGraphPresentation.liftAlong_range G₀ M.ψ hψ
    (e₀ (finCongr M.count_eq.symm i))).trans ?_
  rw [he₀ (finCongr M.count_eq.symm i), M.component_eq (finCongr M.count_eq.symm i)]
  exact congrArg B.component (Fin.ext rfl)

end DifferentialGeometry.Geometry.Collapse

end

end MoveBoundaryGraphPresentationModelLift

section MoveClosedModelUniverseLift

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.Naturality.Pullback
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Boundary.ClosedModel

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Boundary DifferentialGeometry.Geometry.Collapse

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  (M : Boundary.ClosedModel W g)

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi_bij (x : M.X) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model M.ψ x) :=
  (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective

abbrev _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.carrier : CompactCarrier.{0} where
  kind := .closed
  Carrier := M.X
  orientation := M.orientation

def _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi : M.carrier.Carrier ≃ₘ⟮M.carrier.model, W.model⟯ W.Carrier := M.ψ

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.psi_preservesOrientation :
    M.psi.preservesOrientation M.carrier.orientation W.orientation := by
  rintro (x : M.X)
  refine Eq.trans ?_ (Topology.Manifold.orientation_map_manifoldOrientationPullback (𝓡 3)
    W.model finrank_euclideanSpace_fin M.ψ M.ψ.contMDiff M.psi_bij W.orientation x)
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x ≃ₗ[ℝ]
      TangentSpace W.model (M.ψ x) => Orientation.map (Fin 3) L (M.orientation.orientation x))
    (LinearEquiv.ext fun v => rfl)

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.curvatureRadius_ne_top (hfin : ∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) (p : M.X) :
    CurvatureRadius.curvatureRadius M.gX p ≠ ⊤ := by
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
    have e1 : CurvatureRadius.curvatureRadius g (M.ψ p) = ENNReal.ofReal r := by
      rw [← M.curvatureRadius_eq]
      exact hrad
    exact (M.ballVolume_eq p r).trans_le (h.2.1 (M.ψ p) r hr e1)
  · rintro (p : M.X) w r hw hw' hr hrad hvol k hk (q : M.X) hq
    have e1 : ENNReal.ofReal r < CurvatureRadius.curvatureRadius g (M.ψ p) := by
      rw [← M.curvatureRadius_eq]
      exact hrad
    have e2 : ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g (M.ψ p) r := by
      rw [← M.ballVolume_eq]
      exact hvol
    have e3 : M.ψ q ∈ riemannianBallOf g (M.ψ p) r := (M.ball_eq_preimage p r).le hq
    have e4 := h.2.2 (M.ψ p) w r hw hw' hr e1 e2 k hk (M.ψ q) e3
    rw [← M.curvatureDerivativeNorm_eq] at e4
    exact e4

end DifferentialGeometry.Geometry.Boundary.ClosedModel

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Boundary

theorem closed_aux_univ {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (hDI : ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hfin : ∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) (hcol : closedCollapseHypotheses W g K A w₀) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        Comparison.SectionalBoundedBelow g' 0) := by
  obtain ⟨M⟩ := Boundary.nonempty_closedModel W g ⟨hcol.1, inferInstance⟩
  have : ConnectedSpace M.carrier.Carrier :=
    M.ψ.toHomeomorph.connectedSpace_iff.mpr inferInstance
  rcases hDI M.carrier M.gX (M.curvatureRadius_ne_top hfin)
      (M.closedCollapseHypotheses hcol) with ⟨⟨G₀⟩⟩ | ⟨-, g₀, hg₀⟩
  · exact Or.inl ⟨G₀.liftAlong M.psi M.psi_preservesOrientation⟩
  · exact Or.inr ⟨hcol.1, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g₀ M.psi.symm,
      sectionalBoundedBelow_pullbackMetricCross g₀ M.psi.symm hg₀⟩

end DifferentialGeometry.Geometry.Collapse

end

end MoveClosedModelUniverseLift
