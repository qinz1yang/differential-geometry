module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

theorem tensorFamily_normSq_continuousOn {r : ℕ} {J : Set ℝ} {g : ℝ → P.Metric}
    {A : (t : ℝ) → (x : P.Carrier) → Tensor0SSpace r ThreeModel x}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (hA : tensor0SFamilyContinuousOnSet r J A) :
    ContinuousOn (fun q : ℝ × P.Carrier => normSq0S (g q.1) q.2 r (A q.1 q.2))
      (J ×ˢ univ) := by
  intro q hq
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) q.2
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hx : q.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q.2
  have hlocal : ContinuousOn
      (fun z : ℝ × P.Carrier => normSq0S (g z.1) z.2 r (A z.1 z.2))
      (J ×ˢ e.baseSet) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine DifferentialGeometry.CheegerGromovCompactness.normSq_continuous_in_frame
      (I := ThreeModel) (M := P.Carrier) (Q := ↥(J ×ˢ e.baseSet)) (d := 3) (r := r) b q.2
      (fun z => z.1.2) (fun z => g z.1.1)
      (fun z => A z.1.1 z.1.2) (fun z => z.2.2) ?_ ?_
    · intro i j
      have h := continuousOn_iff_continuous_domRestrict.mp
        (DifferentialGeometry.CheegerGromovCompactness.tensorFamily_frame_continuousOn
          (I := ThreeModel) (M := P.Carrier) hg q.2 b ![i, j])
      simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    · intro n
      exact continuousOn_iff_continuous_domRestrict.mp
        (DifferentialGeometry.CheegerGromovCompactness.tensorFamily_frame_continuousOn
          (I := ThreeModel) (M := P.Carrier) hA q.2 b n)
  have hn : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (univ : Set P.Carrier)] q := by
    rw [mem_nhdsWithin]
    refine ⟨univ ×ˢ e.baseSet, isOpen_univ.prod e.open_baseSet, ⟨mem_univ _, hx⟩, ?_⟩
    intro z hz
    exact ⟨hz.2.1, hz.1.2⟩
  exact (hlocal q ⟨hq.1, hx⟩).mono_of_mem_nhdsWithin hn

theorem ClosedSlab.riemannNorm_continuousOn {u v : ℝ} (G : P.ClosedSlab u v) :
    ContinuousOn (fun q : ℝ × P.Carrier =>
      Real.sqrt (normSq0S (G.flow.base.metric q.1) q.2 4 (G.flow.base.rm04 q.1 q.2)))
      (Icc u v ×ˢ univ) :=
  (P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
    G.equation.rm04Cont).sqrt

theorem ClosedSlab.curvature_bound {u v : ℝ} (G : P.ClosedSlab u v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc u v, ∀ x : P.Carrier,
      Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (G.flow.base.rm04 t x)) ≤ K := by
  have hcompact : IsCompact (Icc u v ×ˢ (univ : Set P.Carrier)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨K, hK⟩ := (hcompact.image_of_continuousOn (G.riemannNorm_continuousOn P)).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun t ht x => ?_⟩
  exact (hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage
