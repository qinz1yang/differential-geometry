module

public import DifferentialGeometry.Analysis.ODE.QuadraticComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Metric.ScalarComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

section Spatial

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem scalarDifferential_eq_mfderiv_metricScalarAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    scalarDifferential (I := I) S t x v =
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ)
        (fun y : M => metricScalarAt (I := I) (S.base.metric t) y) x v) :=
  rfl

end Spatial

section Flow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance scaleComparisonTopology : TopologicalSpace F.M := F.topology
local instance scaleComparisonCharted : ChartedSpace H F.M := F.charted
local instance scaleComparisonSmooth : IsManifold I ∞ F.M := F.smooth
local instance scaleComparisonC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
local instance scaleComparisonSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance scaleComparisonT2 : T2Space F.M := F.t2
local instance scaleComparisonTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

omit [I.Boundaryless] in
def ScalarDifferentialBounds (η : ℝ) : Prop :=
  ∀ t ∈ D.carrier, ∀ x : F.M,
    (∀ v : TangentSpace I x,
      |scalarDifferential (I := I) F.S t x v| ≤
        η * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
          Real.sqrt ((F.S.base.metric t).inner x v v)) ∧
    0 ≤ derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t ∧
    derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t ≤ η * F.S.scalar t x ^ 2

omit [I.Boundaryless] in
theorem ancientKappa_spatial_scale_comparison
    (hF : IsAncientKappaSolution kappa F) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ t ≤ (0 : ℝ), ∀ x : F.M, 0 < F.S.scalar t x)
    (hb : ScalarDifferentialBounds F η) {t : ℝ} (ht : t ≤ 0) (x y : F.M)
    (hxy : riemannianEDistOf (I := I) (F.S.base.metric t) x y ≤
      ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x))) :
    4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
      F.S.scalar t y ≤ 4 * F.S.scalar t x := by
  have htc : t ∈ D.carrier := by
    simpa only [hF.carrier_eq, Set.mem_Iic] using ht
  exact DifferentialGeometry.Geometry.scalar_spatial_scale_comparison
    (I := I) (F.S.base.metric t) hη
    (fun z => hpos t ht z) (fun z w => (hb t htc z).1 w) x y hxy

omit [I.Boundaryless] in
theorem ancientKappa_temporal_scale_comparison
    (hF : IsAncientKappaSolution kappa F) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ t ≤ (0 : ℝ), ∀ x : F.M, 0 < F.S.scalar t x)
    (hb : ScalarDifferentialBounds F η) {t : ℝ} (ht : t ≤ 0) (x : F.M) :
    ∀ s ∈ Icc (t - (2 * η * F.S.scalar t x)⁻¹) t,
      2 / 3 * F.S.scalar t x ≤ F.S.scalar s x ∧ F.S.scalar s x ≤ F.S.scalar t x := by
  have hsub : Icc (t - (2 * η * F.S.scalar t x)⁻¹) t ⊆ D.carrier := by
    rw [hF.carrier_eq]
    exact fun s hs => le_trans hs.2 ht
  refine DifferentialGeometry.Analysis.ODE.scalar_temporal_scale_comparison
    (R := fun s : ℝ => F.S.scalar s x)
    (R' := fun s : ℝ => derivWithin (fun r : ℝ => F.S.scalar r x) D.carrier s)
    hη (hpos t ht x) (fun s hs => hpos s (le_trans hs.2 ht) x) (fun s hs => ?_)
    (fun s hs => (hb s (hsub hs) x).2.1) (fun s hs => (hb s (hsub hs) x).2.2)
  exact ((F.isSolution.scalarTime (hsub hs) (subset_refl D.carrier) x).hasDerivWithinAt).mono
    hsub

omit [I.Boundaryless] in
theorem ancientKappa_scalar_scale_comparison_of_scalar_pos
    (hF : IsAncientKappaSolution kappa F) {η : ℝ} (hη : 1 ≤ η)
    (hpos : ∀ t ≤ (0 : ℝ), ∀ x : F.M, 0 < F.S.scalar t x)
    (hb : ScalarDifferentialBounds F η) :
    ∀ t ≤ (0 : ℝ),
      (∀ x y : F.M, riemannianEDistOf (I := I) (F.S.base.metric t) x y ≤
          ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x)) →
        4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
          F.S.scalar t y ≤ 4 * F.S.scalar t x) ∧
      (∀ x : F.M, ∀ s ∈ Icc (t - (2 * η * F.S.scalar t x)⁻¹) t,
        2 / 3 * F.S.scalar t x ≤ F.S.scalar s x ∧
          F.S.scalar s x ≤ F.S.scalar t x) := by
  have hη0 : 0 < η := lt_of_lt_of_le zero_lt_one hη
  exact fun t ht =>
    ⟨fun x y hxy =>
        ancientKappa_spatial_scale_comparison F hF hη0 hpos hb ht x y hxy,
      fun x => ancientKappa_temporal_scale_comparison F hF hη0 hpos hb ht x⟩

theorem ancientKappa_scalar_scale_comparison
    (hF : IsAncientKappaSolution kappa F)
    {η : ℝ} (hη : 1 ≤ η) (hb : ScalarDifferentialBounds F η) :
    ∀ t ≤ (0 : ℝ),
      (∀ x y : F.M, riemannianEDistOf (I := I) (F.S.base.metric t) x y ≤
          ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x)) →
        4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
          F.S.scalar t y ≤ 4 * F.S.scalar t x) ∧
      (∀ x : F.M, ∀ s ∈ Icc (t - (2 * η * F.S.scalar t x)⁻¹) t,
        2 / 3 * F.S.scalar t x ≤ F.S.scalar s x ∧
          F.S.scalar s x ≤ F.S.scalar t x) := by
  refine ancientKappa_scalar_scale_comparison_of_scalar_pos F hF hη ?_ hb
  intro t ht x
  exact ancientKappa_scalar_pos F hF ht x

end Flow

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
