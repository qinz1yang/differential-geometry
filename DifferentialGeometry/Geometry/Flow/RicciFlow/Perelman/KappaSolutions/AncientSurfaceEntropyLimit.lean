module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceCompactness
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyContinuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import Mathlib.Topology.UniformSpace.Uniformizable
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
public import DifferentialGeometry.Geometry.Metric.Convergence.IntegralFunctionals
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.GlobalizedMetricConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyFlow
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyPullback
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientEntropyLimitTopology : TopologicalSpace F.M := F.topology
local instance ancientEntropyLimitCharted : ChartedSpace H F.M := F.charted
local instance ancientEntropyLimitSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientEntropyLimitC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientEntropyLimitT2 : T2Space F.M := F.t2
local instance ancientEntropyLimitSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientKappaSurface_exists_backward_entropy_minimum
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
    ∃ rho : ℕ → ℝ,
      (∀ k : ℕ, 0 < rho k) ∧ Tendsto rho atTop atTop ∧
        Tendsto (fun k => surfaceEntropy (F.S.family.metric (-rho k))) atTop
          (𝓝 (totalScalarCurvature (F.S.family.metric 0) *
            Real.log (totalScalarCurvature (F.S.family.metric 0)))) := by
  classical
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := by
    intro i
    dsimp only [tau]
    positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, hphi, Phi, C, hcanonical, _, _, hgeometry⟩ :=
    exists_compact_backward_surface_limit F hF hdim tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : Nonempty L.M := ⟨L.basepoint⟩
  obtain ⟨hcompact, _, hscalar⟩ := hgeometry
  let _ : CompactSpace L.M := hcompact
  have hconnected : ∀ k : ℕ,
      @ConnectedSpace ((backwardSliceSequence F tau htau q).obj (phi k)).M
        ((backwardSliceSequence F tau htau q).obj (phi k)).topology :=
    fun k => backwardSliceSequence_connected F hF tau htau q (phi k)
  obtain ⟨k0, e, _, hconv⟩ :=
    compactLimit_global_pullback_metric_convergence Phi C hcanonical hcompact hconnected
  let G : ℕ → SmoothRiemannianMetric I L.M := fun k =>
    Diffeomorph.pullbackMetric (I := I)
      ((backwardSliceSequence F tau htau q).obj (phi (k0 + k))).metric (e k)
  have hGconv : MetricCInfConvergenceOnCompacts (I := I) G L.metric L.metric := hconv
  obtain ⟨_, hCconv, hNconv⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.metric_integrals_tendsto_of_metricCInf
      G L.metric hGconv
  let rho : ℕ → ℝ := fun k => tau (phi (k0 + k))
  have hrho : ∀ k : ℕ, 0 < rho k := fun k => htau (phi (k0 + k))
  have hshift : Tendsto (fun k : ℕ => k0 + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k0
  have hrhoEscape : Tendsto rho atTop atTop :=
    hescape.comp (hphi.tendsto_atTop.comp hshift)
  let C0 := totalScalarCurvature (F.S.family.metric 0)
  have hCseq (k : ℕ) : totalScalarCurvature (G k) = C0 := by
    dsimp only [G]
    rw [totalScalarCurvature_pullbackMetric]
    change totalScalarCurvature
        (scaleMetric (tau (phi (k0 + k)))⁻¹ (inv_pos.mpr (htau (phi (k0 + k))))
          (F.S.base.metric (-tau (phi (k0 + k))))) = C0
    rw [totalScalarCurvature_scaleMetric _ hdim]
    exact ancientSurfaceFlow_totalScalar_eq_terminal F.S F.isSolution hdim
      (neg_nonpos.mpr (htau (phi (k0 + k))).le)
  have hCfun : (fun k => totalScalarCurvature (G k)) = fun _ : ℕ => C0 :=
    funext hCseq
  rw [hCfun] at hCconv
  have hClimit : totalScalarCurvature L.metric = C0 :=
    tendsto_nhds_unique hCconv tendsto_const_nhds
  have hlimitPositive : ∀ x : L.M, 0 < metricScalarAt (I := I) L.metric x := by
    intro x
    rw [hscalar x]
    norm_num
  have hNlimit : surfaceEntropy L.metric = C0 * Real.log C0 := by
    have heq : surfaceEntropy L.metric =
        totalScalarCurvature L.metric * Real.log (totalScalarCurvature L.metric) :=
      (DifferentialGeometry.Analysis.Integration.surfaceEntropy_minimum
        L.metric hlimitPositive).2.mpr ⟨1, hscalar⟩
    rw [hClimit] at heq
    exact heq
  have hNseq (k : ℕ) : surfaceEntropy (G k) =
      surfaceEntropy (F.S.family.metric (-rho k)) := by
    dsimp only [G]
    rw [surfaceEntropy_pullbackMetric]
    change surfaceEntropy
        (scaleMetric (tau (phi (k0 + k)))⁻¹ (inv_pos.mpr (htau (phi (k0 + k))))
          (F.S.base.metric (-tau (phi (k0 + k))))) =
      surfaceEntropy (F.S.family.metric (-rho k))
    rw [surfaceEntropy_scaleMetric _ hdim]
    rfl
  have hNfun : (fun k => surfaceEntropy (G k)) =
      fun k => surfaceEntropy (F.S.family.metric (-rho k)) := funext hNseq
  rw [hNfun, hNlimit] at hNconv
  exact ⟨rho, hrho, hrhoEscape, hNconv⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
