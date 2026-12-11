module

public import DifferentialGeometry.Analysis.ODE.QuadraticComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Metric.ScalarComparison
public import DifferentialGeometry.Analysis.Calculus.TerminalSlope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeEstimates
public import DifferentialGeometry.Topology.Manifold.WorldBridges
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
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
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    Evolution.Curvature.scalarDifferential (I := I) S t x v =
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ)
        (fun y : M => metricScalarAt (I := I) (S.metric t) y) x v) :=
  rfl

end Spatial

section Flow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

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
      |Evolution.Curvature.scalarDifferential (I := I) F.S t x v| ≤
        η * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
          Real.sqrt ((F.S.metric t).inner x v v)) ∧
    0 ≤ derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t ∧
    derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t ≤ η * F.S.scalar t x ^ 2

omit [I.Boundaryless] in
theorem ancientKappa_spatial_scale_comparison
    (hF : IsAncientKappaSolution kappa F) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ t ≤ (0 : ℝ), ∀ x : F.M, 0 < F.S.scalar t x)
    (hb : ScalarDifferentialBounds F η) {t : ℝ} (ht : t ≤ 0) (x y : F.M)
    (hxy : riemannianEDistOf (I := I) (F.S.metric t) x y ≤
      ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x))) :
    4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
      F.S.scalar t y ≤ 4 * F.S.scalar t x := by
  have htc : t ∈ D.carrier := by
    simpa only [hF.carrier_eq, Set.mem_Iic] using ht
  exact DifferentialGeometry.Geometry.scalar_spatial_scale_comparison
    (I := I) (F.S.metric t) hη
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
      (∀ x y : F.M, riemannianEDistOf (I := I) (F.S.metric t) x y ≤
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
      (∀ x y : F.M, riemannianEDistOf (I := I) (F.S.metric t) x y ≤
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

end

noncomputable section
set_option autoImplicit false
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem rpow_mixedCurvatureWeight_zero_zero (R : ℝ) :
    R ^ mixedCurvatureWeight 0 0 = R := by
  have hw : mixedCurvatureWeight 0 0 = 1 := by
    simp only [mixedCurvatureWeight]; norm_num
  rw [hw, Real.rpow_one]

private theorem rpow_mixedCurvatureWeight_one_zero {R : ℝ} (hR : 0 < R) :
    R ^ mixedCurvatureWeight 1 0 = R * Real.sqrt R := by
  have hw : mixedCurvatureWeight 1 0 = 1 + 1 / 2 := by
    simp only [mixedCurvatureWeight]; norm_num
  rw [hw, Real.rpow_add hR, Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem rpow_mixedCurvatureWeight_two_zero (R : ℝ) :
    R ^ mixedCurvatureWeight 2 0 = R ^ 2 := by
  have hw : mixedCurvatureWeight 2 0 = ((2 : ℕ) : ℝ) := by
    simp only [mixedCurvatureWeight]; norm_num
  rw [hw, Real.rpow_natCast]

def scalarDifferentialConstant (C₀ C₁ C₂ : ℝ) : ℝ :=
  max 1 (max (9 * C₁) (729 * C₂ + 162 * C₀ ^ 2))

theorem one_le_scalarDifferentialConstant (C₀ C₁ C₂ : ℝ) :
    1 ≤ scalarDifferentialConstant C₀ C₁ C₂ :=
  le_max_left _ _

theorem abs_scalarDifferential_le_of_universal {C₁ : ℝ}
    (h10 : UniversalMixedJetBound.{u} 1 0 C₁) (kappa : ℝ)
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (x : F.M)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    |Evolution.Curvature.scalarDifferential (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t x v| ≤
      9 * C₁ * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
        Real.sqrt ((F.S.metric t).inner x v v) := by
  have hR : 0 < F.S.scalar t x := ancientKappa_scalar_pos F hF ht x
  have hbase := abs_scalarDifferential_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t x v
  simp only [Topology.Manifold.finrank_threeSpace_eq_three, Nat.cast_ofNat] at hbase
  have hjet : Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 1 t x) =
      Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 1 0 t x := rfl
  rw [hjet] at hbase
  have hbound : Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 1 0 t x ≤
      C₁ * (F.S.scalar t x * Real.sqrt (F.S.scalar t x)) := by
    have h := h10 kappa F hF t ht x
    rwa [rpow_mixedCurvatureWeight_one_zero hR] at h
  have hv : (0 : ℝ) ≤ Real.sqrt ((F.S.metric t).inner x v v) := Real.sqrt_nonneg _
  calc |Evolution.Curvature.scalarDifferential (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t x v|
      ≤ (3 : ℝ) ^ 2 * Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 1 0 t x *
          Real.sqrt ((F.S.metric t).inner x v v) := hbase
    _ ≤ (3 : ℝ) ^ 2 * (C₁ * (F.S.scalar t x * Real.sqrt (F.S.scalar t x))) *
          Real.sqrt ((F.S.metric t).inner x v v) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound (by norm_num)) hv
    _ = 9 * C₁ * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
          Real.sqrt ((F.S.metric t).inner x v v) := by ring

theorem abs_deriv_scalar_le_of_universal {C₀ C₂ : ℝ}
    (h00 : UniversalMixedJetBound.{u} 0 0 C₀) (h20 : UniversalMixedJetBound.{u} 2 0 C₂)
    (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t < 0) (x : F.M) :
    |deriv (fun s : ℝ => F.S.scalar s x) t| ≤
      (729 * C₂ + 162 * C₀ ^ 2) * F.S.scalar t x ^ 2 := by
  have hR : 0 < F.S.scalar t x := ancientKappa_scalar_pos F hF ht.le x
  have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using ht
  have hnhds : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ∈ nhds t :=
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg
  have hevol := scalar_curvature_evolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S F.isSolution ⟨t, htreg⟩ x
  have hderiv : deriv (fun s : ℝ => F.S.scalar s x) t =
      DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S) t (F.S.scalar t) x +
        2 * normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x) :=
    (hevol.hasDerivAt hnhds).deriv
  have hlap0 := Estimates.abs_laplacian_scalar_le_second_curvature (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t x
  simp only [Topology.Manifold.finrank_threeSpace_eq_three, Nat.cast_ofNat] at hlap0
  have hjet2 : Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 2 t x) =
      Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 2 0 t x := rfl
  rw [hjet2] at hlap0
  have hm2 : Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 2 0 t x ≤ C₂ * F.S.scalar t x ^ 2 := by
    have h := h20 kappa F hF t ht.le x
    rwa [rpow_mixedCurvatureWeight_two_zero] at h
  have hlap : |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S) t (F.S.scalar t) x| ≤
      729 * (C₂ * F.S.scalar t x ^ 2) :=
    hlap0.trans (by
      simpa only [show (3 : ℝ) ^ 6 = 729 by norm_num] using
        mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ (3 : ℝ) ^ 6))
  have hric : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x) ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 4 *
        nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 0 t x :=
    ricciSq_le_riemannCurvature04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) (F.S.metric t) x
  simp only [Topology.Manifold.finrank_threeSpace_eq_three, Nat.cast_ofNat] at hric
  have hnn0 : (0 : ℝ) ≤ nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 0 t x :=
    normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) _ _ _ _
  have hsq0 : nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 0 t x =
      Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 0 t x ^ 2 := by
    have hid : Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 0 t x =
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 0 t x) := rfl
    rw [hid, Real.sq_sqrt hnn0]
  have hm0 : Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 0 t x ≤ C₀ * F.S.scalar t x := by
    have h := h00 kappa F hF t ht.le x
    rwa [rpow_mixedCurvatureWeight_zero_zero] at h
  have hm0nn : (0 : ℝ) ≤ Evolution.Curvature.mixedCurvatureNorm F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 0 t x := Real.sqrt_nonneg _
  have hricsq : nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S 0 t x ≤
      C₀ ^ 2 * F.S.scalar t x ^ 2 := by
    rw [hsq0, ← mul_pow]
    exact pow_le_pow_left₀ hm0nn hm0 2
  have hricnn : (0 : ℝ) ≤ normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x) :=
    normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) _ _ _ _
  have hric' : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x) ≤
      81 * (C₀ ^ 2 * F.S.scalar t x ^ 2) := by
    simpa only [show (3 : ℝ) ^ 4 = 81 by norm_num] using
      hric.trans (mul_le_mul_of_nonneg_left hricsq
        (by norm_num : (0 : ℝ) ≤ (3 : ℝ) ^ 4))
  rw [hderiv]
  calc |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S) t (F.S.scalar t) x +
          2 * normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x)|
      ≤ |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S) t (F.S.scalar t) x| +
          |2 * normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x 2 (F.S.ricci t x)| := abs_add_le _ _
    _ ≤ 729 * (C₂ * F.S.scalar t x ^ 2) +
        2 * (81 * (C₀ ^ 2 * F.S.scalar t x ^ 2)) := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hricnn)]
      exact add_le_add hlap (mul_le_mul_of_nonneg_left hric' (by norm_num))
    _ = (729 * C₂ + 162 * C₀ ^ 2) * F.S.scalar t x ^ 2 := by ring

theorem abs_derivWithin_scalar_Iic_le_of_universal {C₀ C₂ B : ℝ}
    (h00 : UniversalMixedJetBound.{u} 0 0 C₀) (h20 : UniversalMixedJetBound.{u} 2 0 C₂)
    (hB : 729 * C₂ + 162 * C₀ ^ 2 ≤ B) (hB0 : 0 ≤ B) (kappa : ℝ)
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) (x : F.M) :
    |derivWithin (fun s : ℝ => F.S.scalar s x) (Set.Iic 0) 0| ≤ B * F.S.scalar 0 x ^ 2 := by
  have hK : KLim kappa F := ancientKappaThree_toKLim F hF Topology.Manifold.finrank_threeSpace_eq_three
  have hcont : ContinuousOn (fun s : ℝ => F.S.scalar s x) (Set.Icc (-1 : ℝ) 0) := by
    have hmap : Continuous (fun s : ℝ => (s, x)) := continuous_id.prodMk continuous_const
    have h := F.isSolution.scalarCont.comp hmap.continuousOn
      (fun s (hs : s ∈ Set.Icc (-1 : ℝ) 0) =>
        ⟨by simpa only [hF.carrier_eq, Set.mem_Iic] using hs.2, Set.mem_univ x⟩)
    simpa only [Function.comp_def] using h
  have hdiff : ∀ r ∈ Set.Ioo (-1 : ℝ) 0,
      DifferentiableAt ℝ (fun s : ℝ => F.S.scalar s x) r := by
    intro r hr
    have hrreg : r ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hr.2
    exact (F.isSolution.scalarTime (K := DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
      (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset hrreg) (fun _ hs => hs) x).differentiableAt
        (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds hrreg)
  have hbound : ∀ r ∈ Set.Ioo (-1 : ℝ) 0,
      |deriv (fun s : ℝ => F.S.scalar s x) r| ≤ B * F.S.scalar 0 x ^ 2 := by
    intro r hr
    have h1 := abs_deriv_scalar_le_of_universal h00 h20 kappa F hF hr.2 x
    have hmono : F.S.scalar r x ≤ F.S.scalar 0 x := hK.scalar_le_terminal hr.2.le x
    have hnn : 0 ≤ F.S.scalar r x := hK.scalar_nonneg hr.2.le x
    have hsq : F.S.scalar r x ^ 2 ≤ F.S.scalar 0 x ^ 2 := by nlinarith [hmono, hnn]
    calc |deriv (fun s : ℝ => F.S.scalar s x) r|
        ≤ (729 * C₂ + 162 * C₀ ^ 2) * F.S.scalar r x ^ 2 := h1
      _ ≤ B * F.S.scalar r x ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
      _ ≤ B * F.S.scalar 0 x ^ 2 := mul_le_mul_of_nonneg_left hsq hB0
  exact abs_derivWithin_Iic_le_of_interior_bound (fun s : ℝ => F.S.scalar s x)
    (a := -1) (b := 0) (by norm_num) (mul_nonneg hB0 (sq_nonneg _)) hcont hdiff hbound

theorem exists_universal_scalarDifferentialBounds {C₀ C₁ C₂ : ℝ}
    (h00 : UniversalMixedJetBound.{u} 0 0 C₀) (h10 : UniversalMixedJetBound.{u} 1 0 C₁)
    (h20 : UniversalMixedJetBound.{u} 2 0 C₂) :
    ∃ η : ℝ, 1 ≤ η ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F → ScalarDifferentialBounds F η := by
  refine ⟨scalarDifferentialConstant C₀ C₁ C₂, one_le_scalarDifferentialConstant C₀ C₁ C₂, ?_⟩
  set η : ℝ := scalarDifferentialConstant C₀ C₁ C₂ with hηdef
  have hη1 : 1 ≤ η := one_le_scalarDifferentialConstant C₀ C₁ C₂
  have hη0 : (0 : ℝ) ≤ η := le_trans zero_le_one hη1
  have hηgrad : 9 * C₁ ≤ η := le_trans (le_max_left _ _) (le_max_right _ _)
  have hηtime : 729 * C₂ + 162 * C₀ ^ 2 ≤ η := le_trans (le_max_right _ _) (le_max_right _ _)
  intro kappa F hF t htc x
  have ht : t ≤ 0 := by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using htc
  have hR : 0 < F.S.scalar t x := ancientKappa_scalar_pos F hF ht x
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hgrad := abs_scalarDifferential_le_of_universal h10 kappa F hF ht x v
    have hnn : (0 : ℝ) ≤ F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
        Real.sqrt ((F.S.metric t).inner x v v) :=
      mul_nonneg (mul_nonneg hR.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc |Evolution.Curvature.scalarDifferential (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t x v|
        ≤ 9 * C₁ * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
            Real.sqrt ((F.S.metric t).inner x v v) := hgrad
      _ = 9 * C₁ * (F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
            Real.sqrt ((F.S.metric t).inner x v v)) := by ring
      _ ≤ η * (F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
            Real.sqrt ((F.S.metric t).inner x v v)) :=
          mul_le_mul_of_nonneg_right hηgrad hnn
      _ = η * F.S.scalar t x * Real.sqrt (F.S.scalar t x) *
            Real.sqrt ((F.S.metric t).inner x v v) := by ring
  · exact (ancientKappaThree_toKLim F hF Topology.Manifold.finrank_threeSpace_eq_three).scalar_derivWithin_nonneg htc x
  · rcases lt_or_eq_of_le ht with htneg | rfl
    · have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
        simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using htneg
      have hnhds : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ∈ nhds t :=
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg
      rw [derivWithin_of_mem_nhds hnhds]
      have h1 := abs_deriv_scalar_le_of_universal h00 h20 kappa F hF htneg x
      have h2 : deriv (fun s : ℝ => F.S.scalar s x) t ≤
          (729 * C₂ + 162 * C₀ ^ 2) * F.S.scalar t x ^ 2 := le_trans (le_abs_self _) h1
      have h3 : (729 * C₂ + 162 * C₀ ^ 2) * F.S.scalar t x ^ 2 ≤ η * F.S.scalar t x ^ 2 :=
        mul_le_mul_of_nonneg_right hηtime (sq_nonneg _)
      linarith
    · rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
      exact le_trans (le_abs_self _)
        (abs_derivWithin_scalar_Iic_le_of_universal h00 h20 hηtime hη0 kappa F hF x)

theorem ancientKappa_scalar_scale_comparison_of_universal {C₀ C₁ C₂ : ℝ}
    (h00 : UniversalMixedJetBound.{u} 0 0 C₀) (h10 : UniversalMixedJetBound.{u} 1 0 C₁)
    (h20 : UniversalMixedJetBound.{u} 2 0 C₂) :
    ∃ η : ℝ, 1 ≤ η ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F → ∀ t ≤ (0 : ℝ),
          (∀ x y : F.M, riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x y ≤
              ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x)) →
            4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
              F.S.scalar t y ≤ 4 * F.S.scalar t x) ∧
          (∀ x : F.M, ∀ s ∈ Icc (t - (2 * η * F.S.scalar t x)⁻¹) t,
            2 / 3 * F.S.scalar t x ≤ F.S.scalar s x ∧
              F.S.scalar s x ≤ F.S.scalar t x) := by
  obtain ⟨η, hη, hb⟩ := exists_universal_scalarDifferentialBounds.{u} h00 h10 h20
  refine ⟨η, hη, ?_⟩
  intro kappa F hF
  exact ancientKappa_scalar_scale_comparison F hF hη (hb kappa F hF)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
