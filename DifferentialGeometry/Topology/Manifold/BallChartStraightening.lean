module

public import DifferentialGeometry.Topology.ThreeManifold.BallEmbeddingFamilyStraightening

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

open DifferentialGeometry.Topology.Homotopy.LoopModel
namespace DifferentialGeometry.Topology.Manifold

universe u

theorem ballChartIsotopicAwayFromCompact_of_modelIsotopy {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (b b' : BallChart 3 (𝓡 3) U) (C : Set U)
    (D : ℝ → Diffeomorph Background.ThreeModel Background.ThreeModel ThreeSpace ThreeSpace ∞)
    (hDc : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => D q.1 q.2))
    (hDi : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => (D q.1).symm q.2))
    (hD0 : D 0 = Diffeomorph.refl Background.ThreeModel ThreeSpace ∞)
    {K : Set ThreeSpace} (hK : IsCompact K) (hKt : K ⊆ b'.chart.source)
    (hKfix : ∀ t z, z ∉ K → D t z = z ∧ (D t).symm z = z)
    (havoid : Disjoint (b'.chart '' K) C)
    (hover : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target)
    (hact : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
      D 1 (b'.chart.symm (b.chart x)) = x) :
    ThreeManifold.ballChartIsotopicAwayFromCompact b b' C := by
  obtain ⟨J, hJc, hJi, hJe, hKc, -, hKfixU⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family
      (P := ℝ) b'.chart.symm.toOpenPartialHomeomorph b'.chart.contMDiffOn_invFun
      b'.chart.contMDiffOn_toFun D hDc hDi hK hKt hKfix
  have hset : (b'.chart.symm.toOpenPartialHomeomorph.symm : OpenPartialHomeomorph ThreeSpace U) '' K
      = b'.chart '' K := rfl
  have hJ0 : J 0 = Diffeomorph.refl Background.ThreeModel U ∞ := by
    apply Diffeomorph.ext
    intro y
    rw [(hJe 0 y).1]
    by_cases hy : y ∈ b'.chart.symm.toOpenPartialHomeomorph.source
    · have h1 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y
          = b'.chart.symm.toOpenPartialHomeomorph.symm
            (b'.chart.symm.toOpenPartialHomeomorph y) := by
        rw [hD0]
        exact ite_eq_left hy
      rw [h1, OpenPartialHomeomorph.left_inv _ hy]
      simp only [Diffeomorph.coe_refl, id_eq]
    · have h2 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y = y := by
        rw [hD0]
        exact ite_eq_right hy
      rw [h2]
      rfl
  refine ⟨J, b'.chart.symm.toOpenPartialHomeomorph.symm '' K, hKc, ?_, hJ0, hJc, hJi, ?_, ?_,
    ?_⟩
  · rw [hset]
    exact havoid
  · intro t x hx
    exact (hKfixU t x hx).1
  · intro t x hx
    exact (hKfixU t x hx).2
  · intro x hx
    rw [(hJe 1 (b.chart x)).1,
      DifferentialGeometry.Topology.extendChartById_chartSymm_of_target b' (D 1)
        (hover ⟨x, hx, rfl⟩),
      hact x hx]

theorem ballChartIsotopicAwayFromCompact_of_matching_refl {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (b b' : BallChart 3 (𝓡 3) U) (C : Set U)
    (hover : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target)
    (hpoint : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, b'.chart.symm (b.chart x) = x) :
    ThreeManifold.ballChartIsotopicAwayFromCompact b b' C := by
  refine ballChartIsotopicAwayFromCompact_of_modelIsotopy b b' C
    (fun _ => Diffeomorph.refl Background.ThreeModel ThreeSpace ∞) contDiff_snd contDiff_snd rfl
    isCompact_empty (by simp) (fun _ _ _ => ⟨rfl, rfl⟩) (by simp) hover ?_
  intro x hx
  simpa only [Diffeomorph.coe_refl, id_eq] using hpoint x hx

end DifferentialGeometry.Topology.Manifold
