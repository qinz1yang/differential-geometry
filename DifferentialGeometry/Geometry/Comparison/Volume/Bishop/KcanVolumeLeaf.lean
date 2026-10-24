import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.KcanVolumeChain
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.ChainVolume

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem normalized_ball_volume_of_centre
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)] [∀ n, T2Space (TangentBundle I (M n))]
    [∀ n, SigmaCompactSpace (M n)]
    (G : ∀ n, SmoothRiemannianMetric I (M n)) (x : ∀ n, M n) {rho κ a₀ : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀)
    (hvx : ∀ᶠ n in atTop, ∀ b : ℝ, 0 < b → b ≤ a₀ →
      ENNReal.ofReal (κ * b ^ 3) ≤
        riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) (x n) b))
    (hgeo : ∀ R : ℝ, R < rho → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
      ∀ z ∈ riemannianBallOf (G n) (x n) R, ∀ v : TangentSpace I z,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * (G n).inner z v v ≤
          ricciTensor (I := I) (G n) z v v) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (G n) (x n) r,
        ENNReal.ofReal (κ' * a ^ 3) ≤
          riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) y a) :=
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_ballVolume_lower_bound_of_centre_volume_of_pow
    (k := 3) G x hκ ha₀ hvx hgeo

end DifferentialGeometry.RicciFlow.LongTime
