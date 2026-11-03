module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InnerBallVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

local instance ClosedSlabVolume.instSigmaCompactSpaceSubtypeCarrierMemOpensTerminalRegularOpenRestrictIncoming {P : OrientedThreeStage.{u}} {b s : ℝ} (A : P.ClosedSlab b s) :
    SigmaCompactSpace (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen.isOpen)

private theorem scaled_endpoint_restrict_CXSP {P : OrientedThreeStage.{u}} {b s : ℝ}
    (A : P.ClosedSlab b s) (Q : ℝ) (hQ : 0 < Q) :
    scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric =
      (scaleMetric Q hQ (A.flow.base.metric s)).restrictOpen
        (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

private theorem scaled_endpoint_edist_CXSP {P : OrientedThreeStage.{u}} {b s : ℝ}
    (A : P.ClosedSlab b s) (Q : ℝ) (hQ : 0 < Q)
    (x y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    riemannianEDistOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x y =
      riemannianEDistOf (scaleMetric Q hQ (A.flow.base.metric s)) x.val y.val := by
  rw [scaled_endpoint_restrict_CXSP]
  apply riemannianEDistOf_restrictOpen_of_isClosed
  change IsClosed (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
  rw [A.terminalRegularRegion_eq_univ P]
  exact isClosed_univ

theorem scaled_limitMetric_ball_volume {P : OrientedThreeStage.{u}} {b s : ℝ}
    (A : P.ClosedSlab b s) (Q : ℝ) (hQ : 0 < Q)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (r : ℝ) :
    riemannianVolumeMeasure ThreeModel _
        (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric)
        (riemannianBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x r) =
      ballVolume (scaleMetric Q hQ (A.flow.base.metric s)) x.val r := by
  rw [scaled_endpoint_restrict_CXSP]
  apply riemannianVolumeMeasure_ball_restrictOpen_of_isClosed
  change IsClosed (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
  rw [A.terminalRegularRegion_eq_univ P]
  exact isClosed_univ

theorem exists_closed_slab_inner_volume (ε C1 C2 : ℝ) {S R J C : ℝ}
    (hS : 0 ≤ S) (hSR : S < R) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ S + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ {P : OrientedThreeStage.{u}} {b s : ℝ} (A : P.ClosedSlab b s)
        (Q : ℝ) (hQ : 0 < Q)
        (p : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
        (W : SpatialCanonicalWitness (A.flow.base.metric s) ε C1 C2 p.val),
        W.capTubeHasNeckChart ε →
        ∀ y ∈ connectedComponent p.val,
          C2 * metricScalarAt (A.flow.base.metric s) y <
            metricScalarAt (A.flow.base.metric s) p.val →
        (∀ z ∈ riemannianClosedBallOf
            (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) p R,
          Real.sqrt (normSq0S (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric)
            z 4 (metricRm04At (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) z))
              ≤ J) →
        ∀ x ∈ riemannianClosedBallOf
            (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) p S,
          ENNReal.ofReal (κ * a ^ 3) ≤ riemannianVolumeMeasure ThreeModel _
            (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric)
            (riemannianBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric)
              x a) := by
  obtain ⟨a, κ, ha, hκ, haR, haC, hvol⟩ :=
    exists_inner_ball_volume_of_canonical_curvature.{u} ε C1 C2 hS hSR hJ hC
  refine ⟨a, κ, ha, hκ, haR, haC, ?_⟩
  intro P b s A Q hQ p W hchart y hy hgap hRm x hx
  rw [scaled_limitMetric_ball_volume]
  have hgapQ : C2 * metricScalarAt (scaleMetric Q hQ (A.flow.base.metric s)) y <
      metricScalarAt (scaleMetric Q hQ (A.flow.base.metric s)) p.val := by
    simp only [metricScalarAt_scaleMetric]
    calc
      _ = Q⁻¹ * (C2 * metricScalarAt (A.flow.base.metric s) y) := by ring
      _ < _ := mul_lt_mul_of_pos_left hgap (inv_pos.mpr hQ)
  refine hvol (W.scaleMetric Q hQ) (hchart.scaleMetric Q hQ) y hy hgapQ ?_ x.val ?_
  · intro z hz
    have hzU : z ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
      change z ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
      rw [A.terminalRegularRegion_eq_univ P]
      trivial
    have hzR : (⟨z, hzU⟩ : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
        ∈ riemannianClosedBallOf
          (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) p R := by
      change riemannianEDistOf _ p ⟨z, hzU⟩ ≤ ENNReal.ofReal R
      rw [scaled_endpoint_edist_CXSP]
      exact hz
    have h := hRm ⟨z, hzU⟩ hzR
    rw [scaled_endpoint_restrict_CXSP,
      DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.rmNormSq_restrictOpen]
      at h
    exact h
  · change riemannianEDistOf _ p x ≤ ENNReal.ofReal S at hx
    rwa [scaled_endpoint_edist_CXSP] at hx

end DifferentialGeometry.RicciFlow.LongTime
