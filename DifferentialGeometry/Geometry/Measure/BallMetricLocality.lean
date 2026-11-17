module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBallsImage
public import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

@[expose] public section

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall
    (g g' : SmoothRiemannianMetric I M) {p x : M} {r ρ R : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hR : r + ρ ≤ R)
    (hx : x ∈ riemannianClosedBallOf g p r)
    (heq : ∀ z ∈ riemannianClosedBallOf g p R, g'.inner z = g.inner z)
    (hle : ∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) :
    riemannianVolumeMeasure I M g' (riemannianBallOf g' x ρ) =
      riemannianVolumeMeasure I M g (riemannianBallOf g x ρ) := by
  rw [riemannianBallOf_eq_of_eqOn_outer_closedBall g g' hr hρ hR hx heq hle]
  have hopen : IsOpen (riemannianBallOf g x ρ) :=
    isOpen_lt (by
      unfold riemannianEDistOf
      exact Riemannian.continuous_riemannianEDist g x) continuous_const
  apply Riemannian.VolumeComparison.riemannianVolumeMeasure_apply_eq_of_inner_eqOn
    g' g hopen.measurableSet
  intro z hz v
  change riemannianEDistOf g x z < ENNReal.ofReal ρ at hz
  have hzR := riemannianClosedBallOf_subset_of_add_radius_le g hr hρ hR hx (le_of_lt hz)
  exact congrArg (fun A => A v v) (heq z hzR)

section IsometricOnOpen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

theorem ballVolume_of_isometricOnOpen [CompactSpace N] [J.Boundaryless]
    [SigmaCompactSpace N] [SigmaCompactSpace M] (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hS : IsOpen S) (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) :
    ballVolume h₁ (Φ p) r = ballVolume g₁ p r := by
  set Φ' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS with hΦ'
  have hmetric := DifferentialGeometry.Geometry.Metric.restrict_isometry g₁ h₁ Φ hS hiso
  have hball' : riemannianBallOf g₁ p r ⊆ Φ'.source :=
    fun x hx => ⟨hSs (hball hx), hball hx⟩
  have himage := DifferentialGeometry.Geometry.image_riemannianBallOf_of_isometricOnOpen
    (S := Φ'.source) g₁ h₁ Φ' (fun _ hx => hx) (fun x hx v w => hmetric x hx v w) hball'
  have hΦp : Φ' p = Φ p := by
    rw [hΦ']
    simp [DifferentialGeometry.Topology.PartialDiffeomorph.restrict]
  unfold ballVolume
  rw [← hΦp, ← himage]
  exact (DifferentialGeometry.Geometry.Collapse.riemannianVolumeMeasure_image_eq_of_isometricOn
    (A := riemannianBallOf g₁ p r) g₁ h₁ Φ' hmetric
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g₁ p)
      continuous_const) hball').symm

end IsometricOnOpen

end DifferentialGeometry.Geometry.Measure
