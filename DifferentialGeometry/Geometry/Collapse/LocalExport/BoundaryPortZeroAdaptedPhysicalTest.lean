import DifferentialGeometry.Analysis.InnerProductSpace.NearestProjectionErrorJets
import DifferentialGeometry.Geometry.Collapse.CircleFiberBundleApplications
import DifferentialGeometry.Geometry.Collapse.EventuallyCircleFiberBundleFamily
import DifferentialGeometry.Geometry.Collapse.EdgeReferenceChartRows
import DifferentialGeometry.Geometry.Collapse.EdgeRowSequenceApplications
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.ClosedSurfaceTypeApplications
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.JointZeroLimitStructure
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWithCarrier
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlim
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSplitting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspTaylor
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorBudget
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorLocalModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorRanks
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvature
import DifferentialGeometry.Geometry.Collapse.BoundaryWeakEdgeEligibility
import DifferentialGeometry.Geometry.Collapse.BoundaryJointConstruction
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyEdgeApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeComparisonList
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeSupportLink
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMapBridge
import DifferentialGeometry.Geometry.Collapse.BoundaryZeroBallRatio
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortQuantitativeApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRawAlignment
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeeting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeetingTcp
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueOscillation
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueEstimates
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyEdgeKernels
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyQuantitativeBounds
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyExhaustion
import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollarConstruction
import DifferentialGeometry.Geometry.Collapse.ScaleComparisonBounds
import DifferentialGeometry.Geometry.Collapse.ZeroShellSplitting
import DifferentialGeometry.Geometry.Collapse.ZeroShellSplittingConstruction
import DifferentialGeometry.Geometry.Collapse.LocalVolumeCube
import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeAnalyticData
import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCoordinatesReordered
import DifferentialGeometry.Geometry.Collapse.SimultaneousProductionBindings
import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimFibreTypeReordered
import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimCover
import DifferentialGeometry.Geometry.Collapse.SublevelCore.DistanceBallIsotopy
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModel
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.FiniteParallelSliceApplications
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardFieldApplications
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeShaveTopDimension
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SeparationApplications
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulCarrier
import DifferentialGeometry.Geometry.Comparison.OneDimensionalRecognition
import DifferentialGeometry.Geometry.Comparison.OriginalFactorGeometry
import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
import DifferentialGeometry.Geometry.Fibration.EdgeComparisonListApplications
import DifferentialGeometry.Geometry.Fibration.EdgeRawAlignment
import DifferentialGeometry.Geometry.Fibration.SlimComparisonList
import DifferentialGeometry.Geometry.Fibration.ManifoldBlockDerivativeApplications
import DifferentialGeometry.Geometry.Fibration.ZeroAdaptedPhysicalTest
import DifferentialGeometry.Geometry.Geodesic.Convergence.ChartMetricFlow
import DifferentialGeometry.Geometry.Metric.CloudSpectralJets
import DifferentialGeometry.Geometry.Metric.Subbundle
import DifferentialGeometry.Topology.Ehresmann.FaceTransport
import DifferentialGeometry.Topology.Ehresmann.LocalTriviality
import DifferentialGeometry.Topology.Manifold.ModelChange.ContinuousLinearEquiv
import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceRecognition
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications
import DifferentialGeometry.Topology.VectorBundle.LineOrientedSurfaceRows
import DifferentialGeometry.Topology.VectorBundle.SphereBundleEndsApplications
import DifferentialGeometry.Topology.VectorBundle.UnitOrientation
import DifferentialGeometry.Geometry.Boundary.BoundaryInteriorAnalytic
import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeAnalyticDataReordered
import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimCoverFixedDerivativeBounds
import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModelApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section CForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [hM : CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

end CForm

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Zero

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
  {vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricNZ_ZAP_KA5_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNZ_ZAP_KA5_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCZ_ZAP_KA5_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_radial_mdifferentiable_at
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) {k : X} (hk : k ∈ P.zero.centres) {x : X}
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius) :
    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x := by
  have hR := (P.zero.zero k hk).radius_pos
  have hc := P.zero.zero_center k hk
  obtain ⟨-, ⟨O, hO, hsub, hsm⟩, -⟩ := (P.zero.zero k hk).radial_spec
  have hxO : x ∈ O := by
    apply hsub
    change 3 / 40 ≤ (P.zero.zero k hk).radius⁻¹ * dist x (P.zero.zero k hk).center ∧
      (P.zero.zero k hk).radius⁻¹ * dist x (P.zero.zero k hk).center ≤ 11
    rw [hc, dist_comm]
    constructor
    · rw [le_inv_mul_iff₀ hR]; linarith
    · rw [inv_mul_le_iff₀ hR]; linarith
  exact (hsm.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)

theorem intrinsicGeodesic_rescale_radial (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {x y : X} (v : TangentSpace 𝓘(ℝ, E3) x)
    (h0 : let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          radialScaledContinuous g R⁻¹ (inv_pos.mpr hR)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x v (dist x y) = y) :
    let mr := mX.rescale R⁻¹ (inv_pos.mpr hR)
    let gr := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    let hmr := riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX) g hmetric hR
    let := mr.rescale lam hlam
    letI := (mr.rescale_completeSpace_iff lam hlam).mpr
      ((mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
        (‹_› : @CompleteSpace X mX.toUniformSpace))
    letI := radialScaledBundle gr lam hlam
    letI := radialScaledContinuous gr lam hlam
    letI := radialScaledManifold (m := mr) gr hmr lam hlam
    let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
    ∀ hEnorm : IsMetricNorm h, intrinsicGeodesic h hEnorm x (lam⁻¹ • v) (dist x y) = y := by
  have h1 := @intrinsicGeodesic_radialScaled_hit_c E3 _ _ _ _ _ _ 𝓘(ℝ, E3) _ X
    (mX.rescale R⁻¹ (inv_pos.mpr hR)) _ _ _
    (radialScaledBundle (m := mX.rescale R⁻¹ (inv_pos.mpr hR)) g R⁻¹ (inv_pos.mpr hR))
    (radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR))
    ((mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
      (‹_› : @CompleteSpace X mX.toUniformSpace))
    (radialScaledContinuous (m := mX.rescale R⁻¹ (inv_pos.mpr hR)) g R⁻¹ (inv_pos.mpr hR))
    (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g)
    (isMetricNorm_of_riemannianBundle _) lam hlam x y v h0
  intro mr gr hmr _ h hEnorm
  exact h1

private theorem zero_adapted_phys_rescale_cancel_KA5_BAUGP
    (R r d : ℝ) (hR : R ≠ 0) : R / r * (R⁻¹ * d) = d / r := by
  simp only [div_eq_mul_inv]
  calc
    R * r⁻¹ * (R⁻¹ * d) = (R * R⁻¹) * (d * r⁻¹) := by ring
    _ = d * r⁻¹ := by rw [mul_inv_cancel₀ hR, one_mul]

private theorem zero_adapted_phys_unit_scalar_KA5_BAUGP
    (R lam : ℝ) (hR : R ≠ 0) (hlam : lam ≠ 0) :
    lam ^ 2 * (R⁻¹ ^ 2 * (lam⁻¹ ^ 2 * (R ^ 2 * 1))) = 1 := by
  field_simp [hR, hlam] <;> ring

private theorem zero_adapted_phys_secant_cancel_KA5_BAUGP
    (R lam a b d : ℝ) (hR : R ≠ 0) (hlam : lam ≠ 0) (hd : d ≠ 0) :
    (lam * (R⁻¹ * a - R⁻¹ * b) - lam * (R⁻¹ * b - R⁻¹ * b)) /
      (lam * (R⁻¹ * d)) = (a - b) / d := by
  rw [sub_self, mul_zero, sub_zero]
  field_simp [hR, hlam, hd] <;> ring

theorem zero_adapted_physical
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) {k : X} (hk : k ∈ P.zero.centres) {x : X}
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius) {r : ℝ} (hr : 0 < r)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / r) (hζ : 0 < ζ) {y : X} (hy1 : r < dist x y)
    (hy2 : ζ * dist x y < r) (w₀ : TangentSpace 𝓘(ℝ, E3) x) (hw₀ : g.inner x w₀ w₀ = 1)
    (hgeo : ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          radialScaledContinuous g R⁻¹ (inv_pos.mpr hR)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x (R • w₀) (dist x y) = y) :
    |(P.zero.zero k hk).radius * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w₀ -
      (dist k y - dist k x) / dist x y| < ζ := by
  have hR : 0 < (P.zero.zero k hk).radius := (P.zero.zero k hk).radius_pos
  have hlam : 0 < (P.zero.zero k hk).radius / r := div_pos hR hr
  have hdiff := zero_radial_mdifferentiable_at P hk h1 h2
  have hd : 0 < dist x y := hr.trans hy1
  obtain ⟨hEnorm, Zf, mZ, z, κ, hκ, -, -, -, -, -, htest⟩ :=
    P.zero_adapted k hk x h1 h2 _ hlam hΛz
  have hx1 : (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x x) < 1 := by
    rw [dist_self]; norm_num
  have hy : (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist y x) < ζ⁻¹ := by
    rw [dist_comm]
    have he : (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x y) =
        dist x y / r :=
      zero_adapted_phys_rescale_cancel_KA5_BAUGP _ _ _ (ne_of_gt hR)
    rw [he, div_lt_iff₀ hr, inv_mul_eq_div, lt_div_iff₀ hζ]
    simpa only [mul_comm] using hy2
  have hsep : 1 < (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x y) := by
    have he : (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x y) =
        dist x y / r :=
      zero_adapted_phys_rescale_cancel_KA5_BAUGP _ _ _ (ne_of_gt hR)
    rw [he, one_lt_div hr]
    exact hy1
  have hu : (scaleMetric (((P.zero.zero k hk).radius / r) ^ 2) (pow_pos hlam 2)
      (scaleMetric ((P.zero.zero k hk).radius⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g)).inner x
      (((P.zero.zero k hk).radius / r)⁻¹ • ((P.zero.zero k hk).radius • w₀))
      (((P.zero.zero k hk).radius / r)⁻¹ • ((P.zero.zero k hk).radius • w₀)) = 1 := by
    rw [scaleMetric_inner, scaleMetric_inner, SmoothRiemannianMetric.metric_inner_smul_self, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
    exact zero_adapted_phys_unit_scalar_KA5_BAUGP _ _ (ne_of_gt hR) (ne_of_gt hlam)
  have hT := htest x hx1 y hy hsep _ hu
    (intrinsicGeodesic_rescale_radial g hmetric hR hlam ((P.zero.zero k hk).radius • w₀)
      (hgeo _ hR) hEnorm)
  rw [hκ y, hκ x] at hT
  have hψ : mvfderiv 𝓘(ℝ, E3) (fun x' => (P.zero.zero k hk).radius / r *
      ((P.zero.zero k hk).radial x' - (P.zero.zero k hk).radial x)) x
      (((P.zero.zero k hk).radius / r)⁻¹ • ((P.zero.zero k hk).radius • w₀)) =
      (P.zero.zero k hk).radius * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w₀ := by
    have hc := DifferentialGeometry.Topology.Ehresmann.mvfderiv_comp_real hdiff
      (g := fun t => (P.zero.zero k hk).radius / r * (t - (P.zero.zero k hk).radial x))
      (by fun_prop) (((P.zero.zero k hk).radius / r)⁻¹ • ((P.zero.zero k hk).radius • w₀))
    rw [hc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [deriv_const_mul_field', deriv_sub_const, deriv_id'', mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul]
  have hT' : |mvfderiv 𝓘(ℝ, E3) (fun x' => (P.zero.zero k hk).radius / r *
      ((P.zero.zero k hk).radial x' - (P.zero.zero k hk).radial x)) x
      (((P.zero.zero k hk).radius / r)⁻¹ • ((P.zero.zero k hk).radius • w₀)) -
      ((P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist k y -
          (P.zero.zero k hk).radius⁻¹ * dist k x) -
        (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist k x -
          (P.zero.zero k hk).radius⁻¹ * dist k x)) /
        ((P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x y))| < ζ := hT
  rw [hψ] at hT'
  have he : ((P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist k y -
          (P.zero.zero k hk).radius⁻¹ * dist k x) -
        (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist k x -
          (P.zero.zero k hk).radius⁻¹ * dist k x)) /
        ((P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist x y)) =
      (dist k y - dist k x) / dist x y := by
    exact zero_adapted_phys_secant_cancel_KA5_BAUGP _ _ _ _ _
      (ne_of_gt hR) (ne_of_gt hlam) (ne_of_gt hd)
  rw [he] at hT'
  exact hT'

theorem abs_zeroRadial_mvfderiv_le
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) {k : X} (hk : k ∈ P.zero.centres) {x : X}
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius) {r : ℝ} (hr : 0 < r)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / r) (v : TangentSpace 𝓘(ℝ, E3) x) :
    |(P.zero.zero k hk).radius * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x v| ≤
      (1 + ζ) * Real.sqrt (g.inner x v v) := by
  have hR : 0 < (P.zero.zero k hk).radius := (P.zero.zero k hk).radius_pos
  have hlam : 0 < (P.zero.zero k hk).radius / r := div_pos hR hr
  have hdiff := zero_radial_mdifferentiable_at P hk h1 h2
  obtain ⟨-, Zf, mZ, z, κ, -, -, -, hlip, -⟩ := P.zero_adapted k hk x h1 h2 _ hlam hΛz
  have hmem : ∀ a ∈ ball x r,
      (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist a x) < 1 := by
    intro a ha
    have he : (P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist a x) =
        dist a x / r := by field_simp
    rw [he, div_lt_one hr]
    exact mem_ball.mp ha
  have hlip' : ∀ a ∈ ball x r, ∀ c ∈ ball x r,
      |(P.zero.zero k hk).radial a - (P.zero.zero k hk).radial c| ≤
        (1 + ζ) * (P.zero.zero k hk).radius⁻¹ * dist a c := by
    intro a ha c hc
    have h := hlip a (hmem a ha) c (hmem c hc)
    change |(P.zero.zero k hk).radius / r *
        ((P.zero.zero k hk).radial a - (P.zero.zero k hk).radial x) -
      (P.zero.zero k hk).radius / r *
        ((P.zero.zero k hk).radial c - (P.zero.zero k hk).radial x)| ≤
      (1 + ζ) * ((P.zero.zero k hk).radius / r * ((P.zero.zero k hk).radius⁻¹ * dist a c)) at h
    have he1 : (P.zero.zero k hk).radius / r *
        ((P.zero.zero k hk).radial a - (P.zero.zero k hk).radial x) -
      (P.zero.zero k hk).radius / r *
        ((P.zero.zero k hk).radial c - (P.zero.zero k hk).radial x) =
        (P.zero.zero k hk).radius / r *
          ((P.zero.zero k hk).radial a - (P.zero.zero k hk).radial c) := by ring
    have he2 : (1 + ζ) * ((P.zero.zero k hk).radius / r *
        ((P.zero.zero k hk).radius⁻¹ * dist a c)) =
        (P.zero.zero k hk).radius / r * ((1 + ζ) * (P.zero.zero k hk).radius⁻¹ * dist a c) := by
      ring
    rw [he1, he2, abs_mul, abs_of_pos hlam] at h
    exact le_of_mul_le_mul_left h hlam
  have hb := abs_mvfderiv_le_of_lipschitzOn_riem g hmetric isOpen_ball (mem_ball_self hr) hdiff
    hlip' v
  rw [abs_mul, abs_of_pos hR]
  calc (P.zero.zero k hk).radius * |mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x v|
      ≤ (P.zero.zero k hk).radius *
          ((1 + ζ) * (P.zero.zero k hk).radius⁻¹ * Real.sqrt (g.inner x v v)) :=
        mul_le_mul_of_nonneg_left hb hR.le
    _ = (1 + ζ) * Real.sqrt (g.inner x v v) := by field_simp

end Zero

end DifferentialGeometry.Geometry.Collapse
