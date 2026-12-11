module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithScaleComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

structure LocalChartAtlasWithZeroShell (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ)
    extends
      LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    where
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
    let hmr := DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX) g
      hmetric hR
    let := mr.rescale lam hlam
    letI := (mr.rescale_completeSpace_iff lam hlam).mpr
      ((mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
        (@complete_of_compact X mX.toUniformSpace _))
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

end DifferentialGeometry.Geometry.Collapse
