module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithEdgeFamily
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

structure LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [hXc : CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
    extends LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs U₁ U₂ Ue₁ Ue₂ where
  circle_residual : ∀ j (hj : j ∈ circle.centres),
    let c := circle.chart j hj
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ∀ x ∈ ball j 200, ‖c.coord x‖ ≤ 8 → x ∈ ball j 10
  edgeDiskB : ∀ j (hj : j ∈ edgeB.centres),
    let c := edgeB.chart j hj
    let Fs := edgeB.smoothing
    let A : Set X := closure
      {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}
    let hMc : CompleteSpace X := hXc
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    ∃ P : EdgeDiskCollarModel gR hnR Δ σc μ b γc βc A (fun x => ρ x / ρ j)
        (fun x => Fs x / ρ j), P.toEdgeChart = c
  edgeB_section : ∀ j (hj : j ∈ edgeB.centres),
    let c := edgeB.chart j hj
    let Fs := edgeB.smoothing
    let hMc : CompleteSpace X := hXc
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → X, Continuous sec ∧
      ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), c.coord (sec a) = a ∧
        Fs (sec a) / ρ j / (ρ (sec a) / ρ j) < Δ / 100 ∧ dist (sec a) j < 10 * Δ
  zero_local_comparison : ∀ c (hc : c ∈ zero.centres), ∀ q,
    dist c q ≤ 10 * (zero.zero c hc).radius → T / 20 ≤ (zero.zero c hc).radius / ρ q
  zero_shell_split : ∀ c (hc : c ∈ zero.centres), ∀ q, (zero.zero c hc).radius / 10 ≤ dist c q →
    dist c q ≤ 10 * (zero.zero c hc).radius →
    ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
      ∃ (z : Zf) (F : @KleinerLottApprox X
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
        (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
        q (WithLp.toLp 2 (0, z)) (β 1)),
        ∀ x : X, (@KleinerLottApprox.toFun X
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
          (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
          q (WithLp.toLp 2 (0, z)) (β 1) F x).fst = WithLp.toLp 2
          (Function.const (Fin 1) ((ρ q)⁻¹ * (dist c x - dist c q)))
  zero_adapted : ∀ c (hc : c ∈ zero.centres), ∀ q, (zero.zero c hc).radius / 10 ≤ dist c q →
    dist c q ≤ 10 * (zero.zero c hc).radius →
    ∀ (lam : ℝ) (hlam : 0 < lam), Λz ≤ lam →
    let R := (zero.zero c hc).radius
    let hR : 0 < R := (zero.zero c hc).radius_pos
    let η := (zero.zero c hc).radial
    let mr := mX.rescale R⁻¹ (inv_pos.mpr hR)
    let gr := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    let hmr := riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX) g
      hmetric hR
    let := mr.rescale lam hlam
    letI := (mr.rescale_completeSpace_iff lam hlam).mpr
      ((mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hXc)
    letI := radialScaledBundle gr lam hlam
    letI  : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (lam ^ 2) (pow_pos hlam 2) gr).toContinuousRiemannianMetric)
    letI := radialScaledManifold (m := mr) gr hmr lam hlam
    let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
    let ψ := fun x => lam * (η x - η q)
    ∃ hEnorm : IsMetricNorm h,
      ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
        ∃ (z : Zf) (κ : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)),
        (∀ x, (κ.toFun x).fst = lam *
          (@dist X mr.toDist c x - @dist X mr.toDist c q)) ∧
        ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ ψ (ball q 1) ∧ ψ q = 0 ∧
        (∀ x ∈ ball q 1, ∀ y ∈ ball q 1, |ψ x - ψ y| ≤ (1 + ζ) * dist x y) ∧
        (∀ x ∈ ball q 1, infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (ψ '' ball q 1) ≤ ζ) ∧
        ∀ x ∈ ball q 1, ∀ y ∈ ball q ζ⁻¹, 1 < dist x y →
          ∀ u : TangentSpace I3 x, h.inner x u u = 1 →
          intrinsicGeodesic h hEnorm x u (dist x y) = y →
          |mvfderiv (I := I3) ψ x u -
            ((κ.toFun y).fst - (κ.toFun x).fst) / dist x y| < ζ
  zero_curvature : ∀ c (hc : c ∈ zero.centres), ∀ y ∈ ball c (400 * (zero.zero c hc).radius),
    SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * ((zero.zero c hc).radius)⁻¹ ^ 2))

section Closed

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

def LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz) :
    LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      univ univ univ univ where
  toLocalChartFamilyWithEdgeFamilyOn := LocalChartFamilyWithEdgeFamilyOn.ofClosed P.toLocalChartAtlasWithSlimValue
  circle_residual := P.circle_residual
  edgeDiskB := P.edgeDisk
  edgeB_section := P.edge_section
  zero_local_comparison := P.zero_local_comparison
  zero_shell_split := P.zero_shell_split
  zero_adapted := P.zero_adapted
  zero_curvature := P.zero_curvature

end Closed

end DifferentialGeometry.Geometry.Collapse
