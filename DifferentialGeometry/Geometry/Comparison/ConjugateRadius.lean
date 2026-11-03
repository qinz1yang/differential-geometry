module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.NoConjugatePoints

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Bundle Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_uniform_conjugate_radius [riemannianManifold : IsRiemannianManifold I M]
    [metricContinuous : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : TangentSpace I p, g.inner p u u = 1 →
      ∀ t ∈ Ioo (0 : ℝ) r,
        ¬ IsConjVec g hEnorm p ((t • u : TangentSpace I p) : E) := by
  obtain ⟨r, hr, hdist⟩ := radial_riemannianEDist_eq_of_small (I := I) g hEnorm p
  refine ⟨r, hr, ?_⟩
  intro u hu t ht
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    simp at hu
  let T : ℝ := (t + r) / 2
  have htT : t < T := by dsimp only [T]; linarith only [ht.2]
  have hTr : T < r := by dsimp only [T]; linarith only [ht.2]
  have hT0 : 0 < T := ht.1.trans htT
  have hTu : (T • u : TangentSpace I p) ≠ 0 :=
    smul_ne_zero hT0.ne' hu0
  have hmem : (T • u : TangentSpace I p) ∈ SegmentDom g hEnorm p := by
    rw [mem_segmentDom, sqrt_gInner_smul_self (I := I) g p hT0.le u, hu,
      Real.sqrt_one, mul_one, hdist hu hT0.le hTr,
      ENNReal.toReal_ofReal hT0.le]
  have hno := segmentDom_no_conj (I := I) g hEnorm hmem hTu
    (t := t / T) ⟨div_pos ht.1 hT0, (div_lt_one hT0).mpr htT⟩
  simpa only [smul_smul, div_mul_cancel₀ t hT0.ne'] using hno

end DifferentialGeometry.Geometry.Riemannian
