module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceShrinker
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
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.TotalScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceMetricEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceScalarPositive
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ConstantScalar
public import DifferentialGeometry.Topology.Covering.SphereDeck
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

section SurfaceRoundScaling

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]

local instance surfaceRoundMeasurable : MeasurableSpace M := borel M
local instance surfaceRoundBorel : BorelSpace M := ⟨rfl⟩

section NonemptySurface

variable [Nonempty M]

private theorem surfaceRound_totalScalar_positive
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x)
    (hconstant : ∃ c : Real, ∀ x : M, metricScalarAt (I := I) g x = c) :
    0 < totalScalarCurvature g := by
  let x : M := Classical.choice (inferInstance : Nonempty M)
  rw [totalScalarCurvature_eq_area_mul_of_spatially_constant g hconstant x]
  exact mul_pos (surfaceArea_pos g) (hpositive x)

variable [I.Boundaryless]

theorem ancientSurfaceFlow_scalar_profile_of_spatially_constant
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ t ≤ 0, ∀ x : M, 0 < S.scalar t x)
    (hconstant : ∀ t ≤ 0, ∃ c : Real, ∀ x : M, S.scalar t x = c) :
    let T := surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0)
    0 < T ∧ ∀ t : Real, t ≤ 0 → ∀ x : M, S.scalar t x = 1 / (T - t) := by
  let A₀ := surfaceArea (S.metric 0)
  let C₀ := totalScalarCurvature (S.metric 0)
  let T := A₀ / C₀
  have hCpos : 0 < C₀ := surfaceRound_totalScalar_positive (S.metric 0)
    (hpositive 0 le_rfl) (hconstant 0 le_rfl)
  have hCne : C₀ ≠ 0 := hCpos.ne'
  have hTpos : 0 < T := div_pos (surfaceArea_pos (S.metric 0)) hCpos
  refine ⟨hTpos, ?_⟩
  intro t ht x
  have hvalue : C₀ = surfaceArea (S.metric t) * S.scalar t x := by
    calc
      C₀ = totalScalarCurvature (S.metric t) :=
        (DimensionTwo.ancientSurfaceFlow_totalScalar_eq_terminal S hS hdim ht).symm
      _ = surfaceArea (S.metric t) * S.scalar t x :=
        totalScalarCurvature_eq_area_mul_of_spatially_constant
          (S.metric t) (hconstant t ht) x
  have hscalar : S.scalar t x = C₀ / surfaceArea (S.metric t) := by
    apply (eq_div_iff (surfaceArea_pos (S.metric t)).ne').2
    rw [mul_comm]
    exact hvalue.symm
  have harea : surfaceArea (S.metric t) = C₀ * (T - t) := by
    calc
      surfaceArea (S.metric t) = A₀ - C₀ * t :=
        DimensionTwo.ancientSurfaceFlow_area_eq_terminal_sub S hS hdim ht
      _ = C₀ * (T - t) := by
        change A₀ - C₀ * t = C₀ * (A₀ / C₀ - t)
        rw [mul_sub, mul_div_cancel₀ A₀ hCne]
  change S.scalar t x = 1 / (T - t)
  rw [hscalar, harea, div_mul_cancel_left₀ hCne, one_div]

theorem ancientSurfaceFlow_roundScaling_of_spatially_constant
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ t ≤ 0, ∀ x : M, 0 < S.scalar t x)
    (hconstant : ∀ t ≤ 0, ∃ c : Real, ∀ x : M, S.scalar t x = c) :
    let T := surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0)
    ∃ hT : 0 < T,
      (∀ t : Real, t ≤ 0 → totalScalarCurvature (S.metric t) =
        totalScalarCurvature (S.metric 0)) ∧
      (∀ t : Real, t ≤ 0 → surfaceArea (S.metric t) =
        surfaceArea (S.metric 0) - totalScalarCurvature (S.metric 0) * t) ∧
      (∀ t : Real, t ≤ 0 → ∀ x : M, S.scalar t x = 1 / (T - t)) ∧
      (∀ (t : Real) (ht : t ≤ 0), S.metric t =
        scaleMetric ((T - t) / T) (div_pos (by linarith) hT) (S.metric 0)) := by
  obtain ⟨hT, hprofile⟩ :=
    ancientSurfaceFlow_scalar_profile_of_spatially_constant S hS hdim hpositive hconstant
  refine ⟨hT, ?_, ?_, hprofile, ?_⟩
  · exact fun _ ht => DimensionTwo.ancientSurfaceFlow_totalScalar_eq_terminal S hS hdim ht
  · exact fun _ ht => DimensionTwo.ancientSurfaceFlow_area_eq_terminal_sub S hS hdim ht
  · intro t ht
    exact DimensionTwo.surfaceMetric_eq_scale_of_scalar_profile S hS hdim rfl rfl hT hprofile ht

end NonemptySurface

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end SurfaceRoundScaling

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance ancientSurfaceCompactTopology : TopologicalSpace F.M := F.topology
local instance ancientSurfaceCompactCharted : ChartedSpace H F.M := F.charted
local instance ancientSurfaceCompactSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSurfaceCompactT2 : T2Space F.M := F.t2

theorem exists_compact_backward_surface_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         CompactSpace L.M ∧ ConnectedSpace L.M ∧
           ∀ x : L.M, metricScalarAt (I := I) L.metric x = 1) := by
  obtain ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hgeometry⟩ :=
    exists_backward_slice_asymptotic_shrinker F hF tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨hconnected, hnonflat, f, hsoliton⟩ := hgeometry
  let _ : ConnectedSpace L.M := hconnected
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := ⟨hcomplete⟩
  obtain ⟨hcompact, hscalar⟩ :=
    DifferentialGeometry.Geometry.Metric.RicciSoliton.complete_surface_shrinker_compact_constant_scalar (I := I)
      L.metric f (by norm_num : (0 : ℝ) < 1) hdim hmetricComplete hsoliton hnonflat
  exact ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hcompact, hconnected, hscalar⟩

theorem ancientKappaSurface_compact {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) : CompactSpace F.M := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := by
    intro i
    dsimp only [tau]
    positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, _, Phi, _, _, _, _, hgeometry⟩ :=
    exists_compact_backward_surface_limit F hF hdim tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  obtain ⟨hcompact, _, _⟩ := hgeometry
  have hconnected : ∀ k : ℕ,
      @ConnectedSpace ((backwardSliceSequence F tau htau q).obj (phi k)).M
        ((backwardSliceSequence F tau htau q).obj (phi k)).topology :=
    fun k => backwardSliceSequence_connected F hF tau htau q (phi k)
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.compactLimit_eventually_globalizes Phi hcompact hconnected
  obtain ⟨_, _, _, _, _, _, hcompactSource⟩ := hk0 k0 le_rfl
  exact hcompactSource

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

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
        Tendsto (fun k => surfaceEntropy (F.S.metric (-rho k))) atTop
          (𝓝 (totalScalarCurvature (F.S.metric 0) *
            Real.log (totalScalarCurvature (F.S.metric 0)))) := by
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
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.compactLimit_global_pullback_metric_convergence Phi C hcanonical hcompact hconnected
  let G : ℕ → SmoothRiemannianMetric I L.M := fun k =>
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
      ((backwardSliceSequence F tau htau q).obj (phi (k0 + k))).metric (e k)
  have hGconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (I := I) G L.metric L.metric := hconv
  obtain ⟨_, hCconv, hNconv⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.metric_integrals_tendsto_of_metricCInf
      G L.metric hGconv
  let rho : ℕ → ℝ := fun k => tau (phi (k0 + k))
  have hrho : ∀ k : ℕ, 0 < rho k := fun k => htau (phi (k0 + k))
  have hshift : Tendsto (fun k : ℕ => k0 + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k0
  have hrhoEscape : Tendsto rho atTop atTop :=
    hescape.comp (hphi.tendsto_atTop.comp hshift)
  let C0 := totalScalarCurvature (F.S.metric 0)
  have hCseq (k : ℕ) : totalScalarCurvature (G k) = C0 := by
    dsimp only [G]
    rw [totalScalarCurvature_pullbackMetric]
    change totalScalarCurvature
        (scaleMetric (tau (phi (k0 + k)))⁻¹ (inv_pos.mpr (htau (phi (k0 + k))))
          (F.S.metric (-tau (phi (k0 + k))))) = C0
    rw [totalScalarCurvature_scaleMetric _ hdim]
    exact DimensionTwo.ancientSurfaceFlow_totalScalar_eq_terminal F.S F.isSolution hdim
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
      surfaceEntropy (F.S.metric (-rho k)) := by
    dsimp only [G]
    rw [surfaceEntropy_pullbackMetric]
    change surfaceEntropy
        (scaleMetric (tau (phi (k0 + k)))⁻¹ (inv_pos.mpr (htau (phi (k0 + k))))
          (F.S.metric (-tau (phi (k0 + k))))) =
      surfaceEntropy (F.S.metric (-rho k))
    rw [surfaceEntropy_scaleMetric _ hdim]
  have hNfun : (fun k => surfaceEntropy (G k)) =
      fun k => surfaceEntropy (F.S.metric (-rho k)) := funext hNseq
  rw [hNfun, hNlimit] at hNconv
  exact ⟨rho, hrho, hrhoEscape, hNconv⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientRoundFlowTopology : TopologicalSpace F.M := F.topology
local instance ancientRoundFlowCharted : ChartedSpace H F.M := F.charted
local instance ancientRoundFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientRoundFlowC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientRoundFlowT2 : T2Space F.M := F.t2
local instance ancientRoundFlowSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientKappaSurface_entropy_minimum_and_scalar_constant
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
    ∀ t : ℝ, t ≤ 0 →
      surfaceEntropy (F.S.metric t) =
        totalScalarCurvature (F.S.metric 0) *
          Real.log (totalScalarCurvature (F.S.metric 0)) ∧
        ∃ c : ℝ, ∀ x : F.M, F.S.scalar t x = c := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  let _ : ConnectedSpace F.M := hF.connected
  have hpositive : ∀ t : ℝ, t ≤ 0 → ∀ x : F.M, 0 < F.S.scalar t x :=
    fun _ ht x => ancientKappaSurface_scalar_pos F hdim hF ht x
  obtain ⟨rho, _, hrho, hbackward⟩ :=
    ancientKappaSurface_exists_backward_entropy_minimum F hF hdim
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact surfaceEntropy_rigidity_of_backward_minimum F.S.metric
    (totalScalarCurvature (F.S.metric 0))
    (fun _ ht => DimensionTwo.ancientSurfaceFlow_totalScalar_eq_terminal F.S F.isSolution hdim ht)
    hpositive (DimensionTwo.ancientSurfaceEntropy_antitoneOn F.S F.isSolution hdim hpositive)
    rho hrho hbackward

theorem ancientKappaSurface_roundScaling
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
    let T := surfaceArea (F.S.metric 0) /
      totalScalarCurvature (F.S.metric 0)
    ∃ hT : 0 < T,
      (∀ t : ℝ, t ≤ 0 → totalScalarCurvature (F.S.metric t) =
        totalScalarCurvature (F.S.metric 0)) ∧
      (∀ t : ℝ, t ≤ 0 → surfaceArea (F.S.metric t) =
        surfaceArea (F.S.metric 0) - totalScalarCurvature (F.S.metric 0) * t) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : F.M, F.S.scalar t x = 1 / (T - t)) ∧
      (∀ (t : ℝ) (ht : t ≤ 0), F.S.metric t =
        scaleMetric ((T - t) / T) (div_pos (by linarith) hT) (F.S.metric 0)) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  have hpositive : ∀ t : ℝ, t ≤ 0 → ∀ x : F.M, 0 < F.S.scalar t x :=
    fun _ ht x => ancientKappaSurface_scalar_pos F hdim hF ht x
  have hrigid := ancientKappaSurface_entropy_minimum_and_scalar_constant F hF hdim
  exact ancientSurfaceFlow_roundScaling_of_spatially_constant F.S F.isSolution hdim
    hpositive (fun t ht => (hrigid t ht).2)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientFixedCoverTopology : TopologicalSpace F.M := F.topology
local instance ancientFixedCoverCharted : ChartedSpace H F.M := F.charted
local instance ancientFixedCoverSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientFixedCoverC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientFixedCoverT2 : T2Space F.M := F.t2
local instance ancientFixedCoverSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientKappaSurface_fixed_round_cover
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
    let T := surfaceArea (F.S.metric 0) /
      totalScalarCurvature (F.S.metric 0)
    0 < T ∧ ∃ pi : SphereTwo → F.M,
      IsLocalDiffeomorph (𝓡 2) I ∞ pi ∧ IsCoveringMap pi ∧ Function.Surjective pi ∧
      (∀ (t : ℝ), t ≤ 0 → ∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
        (F.S.metric t).inner (pi x)
            (mfderiv (𝓡 2) I pi x v) (mfderiv (𝓡 2) I pi x w) =
          (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w) ∧
      ((∃ e : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, e x = pi x) ∨
        ∀ x y : SphereTwo, pi x = pi y ↔ y = x ∨ y = -x) ∧
      (∀ d : SphereTwo ≃ₜ SphereTwo, pi ∘ d = pi →
        d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  let _ : ConnectedSpace F.M := hF.connected
  let T := surfaceArea (F.S.metric 0) /
    totalScalarCurvature (F.S.metric 0)
  obtain ⟨hT, _, _, hscalar, hscale⟩ := ancientKappaSurface_roundScaling F hF hdim
  have hTpos : 0 < T := hT
  have hscalar0 : ∀ x : F.M,
      metricScalarAt (I := I) (F.S.metric 0) x = 1 / T := by
    intro x
    change F.S.scalar 0 x = 1 / T
    simpa only [sub_zero] using hscalar 0 le_rfl x
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    RiemannianMetricComplete.of_compact (F.S.metric 0)
  obtain ⟨pi, hlocal, hcover, hsurj, hmetric, hfibres⟩ :=
    complete_surface_constant_scalar_round_cover (F.S.metric 0) hdim
      (1 / T) (one_div_pos.mpr hTpos) hcomplete hscalar0
  refine ⟨hTpos, pi, hlocal, hcover, hsurj, ?_, ?_,
    fun d hd => DifferentialGeometry.Topology.eq_refl_or_forall_eq_neg_of_isCoveringMap_sphere hcover hfibres (d := d) hd⟩
  · intro t ht x v w
    rw [hscale t ht, scaleMetric_inner, hmetric]
    have hfactor : (2 : ℝ) / (1 / T) = 2 * T := by
      simp only [one_div, div_inv_eq_mul]
    rw [hfactor]
    change ((T - t) / T) * (2 * T * _) = (2 * (T - t)) * _
    have hcoefficient : ((T - t) / T) * (2 * T) = 2 * (T - t) := by
      calc
        ((T - t) / T) * (2 * T) = 2 * (((T - t) / T) * T) := by ring
        _ = 2 * (T - t) := by rw [div_mul_cancel₀ _ hTpos.ne']
    rw [← mul_assoc, hcoefficient]
  · rcases hfibres with hinjective | hantipodal
    · exact Or.inl ⟨hlocal.diffeomorphOfBijective ⟨hinjective, hsurj⟩, fun _ => rfl⟩
    · exact Or.inr hantipodal

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
