import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.KcoreVolumeChainRev
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.ChainVolume

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

theorem ballVolume_small_of_centre (g : SmoothRiemannianMetric I M) (x : M) {q h : ℝ}
    (hq : 0 ≤ q) (hh : 0 < h) (N : ℕ)
    (hcpt : IsCompact (riemannianClosedBallOf g x ((N + 4) * h)))
    (hRic : ∀ z ∈ riemannianBallOf g x ((N + 4) * h), ∀ v : TangentSpace I z,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner z v v ≤
        ricciTensor (I := I) g z v v)
    {w p : M} (hw : riemannianEDistOf g x w < ENNReal.ofReal ((N + 1) * h))
    (hp : riemannianEDistOf g x p < ENNReal.ofReal ((N + 1) * h))
    {κ₀ : ℝ} (hκ₀ : ENNReal.ofReal κ₀ ≤ riemannianVolumeMeasure I M g (riemannianBallOf g w h))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
        (ℓ / (2 * h)) ^ Module.finrank ℝ E *
        (chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1)) * κ₀)) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p ℓ) :=
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume_lower_of_centre_volume
    g x hq hh N hcpt hRic hw hp hκ₀ hℓ hℓh

end DifferentialGeometry.RicciFlow.LongTime
