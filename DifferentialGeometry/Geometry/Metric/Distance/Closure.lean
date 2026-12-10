module

public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.MetricSpace.ClosedBallDensity

public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry

open scoped _root_.Manifold ContDiff ENNReal _root_.Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem closure_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x : M) {r : ℝ} (hr : 0 < r) :
    closure (riemannianBallOf g x r) = riemannianClosedBallOf g x r := by
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := hg.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g :=
    fun y v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hseg : ∀ x y : M, edist x y ≠ ⊤ → ∃ γ : Icc (0 : ℝ) 1 → M,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : Icc (0 : ℝ) 1,
        edist (γ s) (γ t) ≤ edist x y * ENNReal.ofReal (dist s t) := by
    intro x y hfin
    obtain ⟨v, hv, hnorm⟩ := DifferentialGeometry.Geometry.Exponential.minExp_of_ne_top
      g hEnorm x y hfin
    let γ : ℝ → M := DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm x v
    have hγ : Continuous γ :=
      DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic_continuous g hEnorm x v
    have hγ1 : γ 1 = y := hv
    refine ⟨fun t => γ t, hγ.comp continuous_subtype_val, ?_, ?_, ?_⟩
    · exact DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero g hEnorm x v
    · exact hγ1
    · intro s t
      have hsq : edist x y = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
        change Manifold.riemannianEDist I x y = ENNReal.ofReal (Real.sqrt (g.inner x v v))
        rw [hnorm]
        exact (ENNReal.ofReal_toReal (show Manifold.riemannianEDist I x y ≠ ⊤ from hfin)).symm
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts
      · have hle := DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le
          g hEnorm x v hst
        have hdist : dist s t = (t : ℝ) - s := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
          ring
        calc
          edist (γ s) (γ t) ≤
              ENNReal.ofReal (Real.sqrt (g.inner x v v) * ((t : ℝ) - s)) := hle
          _ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) *
              ENNReal.ofReal ((t : ℝ) - s) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)
          _ = edist x y * ENNReal.ofReal (dist s t) := by rw [hsq, hdist]
      · have hle := DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le
          g hEnorm x v hts
        have hdist : dist s t = (s : ℝ) - t := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
        calc
          edist (γ s) (γ t) = edist (γ t) (γ s) := edist_comm _ _
          _ ≤ ENNReal.ofReal (Real.sqrt (g.inner x v v) * ((s : ℝ) - t)) := hle
          _ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) *
              ENNReal.ofReal ((s : ℝ) - t) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)
          _ = edist x y * ENNReal.ofReal (dist s t) := by rw [hsq, hdist]
  have hmain := Metric.closure_eball_eq_closedEBall_of_segments hseg x hr
  convert hmain using 2
  · ext y
    simp only [riemannianBallOf, Metric.eball, riemannianEDistOf, edist_comm]
    change Manifold.riemannianEDist I x y < ENNReal.ofReal r ↔
      Manifold.riemannianEDist I x y < ENNReal.ofReal r
    rfl
  · ext y
    simp only [riemannianClosedBallOf, Metric.closedEBall, riemannianEDistOf, edist_comm]
    change Manifold.riemannianEDist I x y ≤ ENNReal.ofReal r ↔
      Manifold.riemannianEDist I x y ≤ ENNReal.ofReal r
    rfl

end DifferentialGeometry
