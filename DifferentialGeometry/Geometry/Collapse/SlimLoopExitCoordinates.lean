import DifferentialGeometry.Geometry.Fibration.StageChainSlimLoopCircle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopExitsOfDiffeo
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimLoopCircle
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
import DifferentialGeometry.Geometry.Fibration.StageChainEJA
import DifferentialGeometry.Geometry.Fibration.StageChainSlimAtlas
import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomain
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

local instance closureSphereConnected_RLE74r : ConnectedSpace ClosureSphere.{0} :=
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem exists_slimLoopExitWithCoordinates
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
    {Cu : CuspCores W E} (D : SmoothCompactOneDomain C.slimBs) (j : Fin D.l) :
    ∃ x : SlimPieceExit Z Cu, range x.piece.map = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
      ((∃ l : SphereLoopExit W, x = .sphereLoop l ∧
          l.region.O = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
          ∀ y ∈ l.region.O, ∀ t : ℝ,
            l.p y = Circle.exp (2 * Real.pi * t) ↔ C.slimMap (φ.symm y) = D.loop j t) ∨
        (∃ l : TorusLoopExit W, x = .torusLoop l ∧
          l.region.O = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
          ∀ y ∈ l.region.O, ∀ t : ℝ,
            l.p y = Circle.exp (2 * Real.pi * t) ↔ C.slimMap (φ.symm y) = D.loop j t)) := by
  obtain ⟨hOo, hOc, p, hp, hsub, hrel, hF⟩ := C.slim_loop_circle hK D j
  have hrelW : ∀ y ∈ φ '' (C.slimMap ⁻¹' range (D.loop j)), ∀ t : ℝ,
      p (φ.symm y) = Circle.exp (2 * Real.pi * t) ↔
        C.slimMap (φ.symm y) = D.loop j t := by
    rintro y ⟨x, hx, rfl⟩ t
    simpa only [φ.symm_apply_apply] using hrel x hx t
  rcases hF with ⟨F₀, hr⟩ | ⟨F₀, hr⟩
  · have hconn := isPreconnected_of_circleSubmersion hOo hOc hp hsub (by
      rw [← hr]
      exact isPreconnected_range F₀.isSmoothEmbedding.contMDiff.continuous)
    let l : SphereLoopExit W := SphereLoopExit.ofDiffeo φ hW hOo hOc hconn hp hsub
      F₀.isSmoothEmbedding hr
    exact ⟨.sphereLoop l, range_sphereLoopPiece l, Or.inl ⟨l, rfl, rfl, hrelW⟩⟩
  · have hconn := isPreconnected_of_circleSubmersion hOo hOc hp hsub (by
      rw [← hr]
      exact isPreconnected_range F₀.isSmoothEmbedding.contMDiff.continuous)
    let l : TorusLoopExit W := TorusLoopExit.ofDiffeo φ hW hOo hOc hconn hp hsub
      F₀.isSmoothEmbedding hr
    exact ⟨.torusLoop l, range_torusLoopPiece l, Or.inr ⟨l, rfl, rfl, hrelW⟩⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
