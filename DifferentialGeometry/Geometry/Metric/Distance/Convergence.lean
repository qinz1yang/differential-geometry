import DifferentialGeometry.Geometry.Metric.Convergence.Metric.DistanceUpper
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem eventually_edist_le_of_tendsto_inner
    {g : ℝ → SmoothRiemannianMetric I M} {gInf : SmoothRiemannianMetric I M} {s : ℝ}
    (hconv : ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] s,
      ∀ x ∈ K, ∀ v : TangentSpace I x,
        |(g t).inner x v v - gInf.inner x v v| ≤ ε * gInf.inner x v v)
    {x y : M} (hfin : riemannianEDistOf gInf x y ≠ ⊤)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] s,
      riemannianEDistOf (g t) x y ≤ riemannianEDistOf gInf x y + ENNReal.ofReal η := by
  let D : ℝ := (riemannianEDistOf gInf x y).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hDeq : ENNReal.ofReal D = riemannianEDistOf gInf x y :=
    ENNReal.ofReal_toReal hfin
  let R : ℝ := D + η / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hshort : riemannianEDistOf gInf x y < ENNReal.ofReal R := by
    rw [← hDeq]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by dsimp [R]; linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt gInf hshort
  have hupper : ∀ K : Set M, IsCompact K → ∀ B : ℝ, 1 < B →
      ∀ᶠ t in 𝓝[<] s, ∀ z ∈ K, ∀ v : TangentSpace I z,
        (g t).inner z v v ≤ B ^ 2 * gInf.inner z v v := by
    intro K hK B hB
    have hδ : 0 < B ^ 2 - 1 := by nlinarith
    filter_upwards [hconv K hK (B ^ 2 - 1) hδ] with t ht
    intro z hz v
    have habs := (abs_le.mp (ht z hz v)).2
    nlinarith
  have hlim := eventually_riemannianEDistOf_lt_of_compact_metric_upper
    (I := I) (l := 𝓝[<] s) gInf g hupper x y hshort
  have hRle : ENNReal.ofReal R ≤ riemannianEDistOf gInf x y + ENNReal.ofReal η := by
    rw [← hDeq, ← ENNReal.ofReal_add hD hη.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [R]
    linarith
  filter_upwards [hlim] with t ht
  exact ht.le.trans hRle

end DifferentialGeometry.Geometry.Metric
