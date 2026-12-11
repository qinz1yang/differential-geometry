module

public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Cylinder

public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace RiemannianMetricComplete

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem cylinderMetric_of_compact [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    RiemannianMetricComplete (DifferentialGeometry.Geometry.Metric.cylinderMetric g) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : IsManifold (I.prod 𝓘(ℝ)) 1 (M × ℝ) := inferInstance
  let : TopologicalSpace.MetrizableSpace (M × ℝ) :=
    Manifold.metrizableSpace (I.prod 𝓘(ℝ)) (M × ℝ)
  let : T3Space (M × ℝ) := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (TangentSpace (I.prod 𝓘(ℝ)) : M × ℝ → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.cylinderMetric g).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ)) : M × ℝ → Type _) :=
    ⟨⟨(DifferentialGeometry.Geometry.Metric.cylinderMetric g).inner,
      (DifferentialGeometry.Geometry.Metric.cylinderMetric g).contMDiff.continuous,
      by intro q v w; rfl⟩⟩
  let : EMetricSpace (M × ℝ) := EMetricSpace.ofRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ)
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  have hz : CauchySeq (fun k : ℕ => (u k).2) := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    change riemannianEDistOf (DifferentialGeometry.Geometry.Metric.cylinderMetric g) (u m) (u n) < ε at hmn
    exact (DifferentialGeometry.Geometry.Metric.edist_snd_le_riemannianEDist_cylinderMetric g (u m) (u n)).trans_lt hmn
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hz
  obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq (fun k : ℕ => (u k).1)
  have hsub : Tendsto (u ∘ φ) atTop (𝓝 (p, z)) := by
    exact hp.prodMk_nhds (hz.comp hφ.tendsto_atTop)
  exact ⟨(p, z), tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hsub⟩

end RiemannianMetricComplete

end DifferentialGeometry

end
