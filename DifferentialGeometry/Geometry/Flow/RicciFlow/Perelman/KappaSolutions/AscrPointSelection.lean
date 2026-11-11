module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticScalarRatio
public import DifferentialGeometry.Geometry.Metric.PointPicking
public import DifferentialGeometry.Geometry.Metric.PointSelection
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open scoped _root_.Topology

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_scalarAscrPointSelection
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) (hASCR : asymptoticScalarCurvatureRatio g p = ⊤) :
    let d := fun x y : M => (riemannianEDistOf (I := I) g x y).toReal
    ∃ (x : ℕ → M) (r eps : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ d p (x i) / 6 ∧ 0 < metricScalarAt (I := I) g (x i)) ∧
      (∀ i, 0 < eps i) ∧ StrictAnti eps ∧ Tendsto eps atTop (𝓝 0) ∧
      Pairwise (fun i j =>
        Disjoint {z : M | riemannianEDistOf (I := I) g z (x i) < ENNReal.ofReal (r i)}
          {z : M | riemannianEDistOf (I := I) g z (x j) < ENNReal.ofReal (r j)}) ∧
      Tendsto (fun i => d p (x i)) atTop atTop ∧
      Tendsto (fun i => metricScalarAt (I := I) g (x i) * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => d p (x i) / r i) atTop atTop ∧
      ∀ i z, d z (x i) < r i →
        metricScalarAt (I := I) g z ≤ (1 + eps i) * metricScalarAt (I := I) g (x i) := by
  classical
  have hfar := (asymptoticScalarCurvatureRatio_eq_top_iff g p).mp hASCR
  by_cases hz : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp hz
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology H := inferInstance
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let _ : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨y, hy, _⟩ := hfar 1 1 zero_lt_one zero_lt_one
    have hyp : y = p := Subsingleton.elim _ _
    rw [hyp, riemannianEDistOf_self, ENNReal.toReal_zero] at hy
    norm_num at hy
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let _ : T3Space M := inferInstance
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let _ : CompleteSpace M := hcomplete.complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    let _ : MetricSpace M := riemMetricSpace (I := I) (M := M)
    let _ : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    have hd (a b : M) : dist a b = (riemannianEDistOf (I := I) g a b).toReal := by
      rw [riemMetric_dist_eq (I := I),
        ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    have hfarMetric : ∀ A D : ℝ, 0 < A → 0 < D → ∃ y : M,
        D ≤ dist p y ∧ A < metricScalarAt (I := I) g y * dist p y ^ 2 := by
      simpa only [hd] using hfar
    obtain ⟨x, r, eps, hr, heps, hanti, hlim, hdisjoint, hescape, hprod, hratio, hctrl⟩ :=
      DifferentialGeometry.Geometry.Metric.exists_pointSelection_of_unbounded_weighted_function
        (metricScalar_smooth (I := I) g).continuous p hfarMetric
    refine ⟨x, r, eps, ?_, heps, hanti, hlim, ?_, ?_, hprod, ?_, ?_⟩
    · simpa only [hd] using hr
    · intro i j hij
      apply (hdisjoint hij).mono
      · intro z hzball
        rw [Metric.mem_ball, hd]
        exact ENNReal.toReal_lt_of_lt_ofReal hzball
      · intro z hzball
        rw [Metric.mem_ball, hd]
        exact ENNReal.toReal_lt_of_lt_ofReal hzball
    · simpa only [hd] using hescape
    · simpa only [hd] using hratio
    · simpa only [hd] using hctrl

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
