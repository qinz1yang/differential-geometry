module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciTensorLimit

public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff BigOperators

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

theorem slabComparison_scalar_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    ContinuousOn (fun p : ℝ × L.space.M => metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  classical
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  intro p hp
  let B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2).open_baseSet
  have hpB : p.2 ∈ B := mem_baseSet_trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2
  obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hpB
  let G (q : ℝ × L.space.M) := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p.2 q.2
  have hGij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q => G q i j) (Set.Icc a b ×ˢ K) := by
    exact slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i) (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j)
      ((chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i).mono hKB)
      ((chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j).mono hKB)
  have hG : ContinuousOn G (Set.Icc a b ×ˢ K) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hGij i j
  have hGinv : ContinuousOn (fun q => (G q)⁻¹) (Set.Icc a b ×ˢ K) := by
    intro q hq
    have hdet : (G q).det ≠ 0 :=
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p.2 (hKB hq.2)).ne'
    have hRinv : ContinuousAt (Ring.inverse : ℝ → ℝ) (G q).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact Filter.Tendsto.comp (continuousAt_matrix_inv _ hRinv) (hG q hq)
  have hGinvij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q => (G q)⁻¹ i j) (Set.Icc a b ×ˢ K) :=
    continuousOn_pi.mp (continuousOn_pi.mp hGinv i) j
  have hRicij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q : ℝ × L.space.M => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) q.2
        (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i q.2)
        (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j q.2)) (Set.Icc a b ×ˢ K) :=
    slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i) (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j)
      ((chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i).mono hKB)
      ((chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j).mono hKB)
  have hscalar : ContinuousOn
      (fun q : ℝ × L.space.M => metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) q.2)
      (Set.Icc a b ×ˢ K) := by
    have hsum : ContinuousOn
        (fun q : ℝ × L.space.M =>
          ∑ i : Fin (Module.finrank ℝ ThreeSpace),
            ∑ j : Fin (Module.finrank ℝ ThreeSpace),
              (G q)⁻¹ i j * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) q.2
                (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 i q.2)
                (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 j q.2)) (Set.Icc a b ×ˢ K) :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ =>
        (hGinvij i j).mul (hRicij i j)
    refine hsum.congr (fun q hq => ?_)
    let β := chartBasisFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p.2 (hKB hq.2)
    have hinv : MetricInverseInBasis (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) q.2 β
        (fun i j => (G q)⁻¹ i j) := by
      simpa only [G, β, chartInvGramMatrix] using
        DifferentialGeometry.Geometry.Connection.chartInvGram_inverse
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p.2 (hKB hq.2)
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1)
      β (fun i j => (G q)⁻¹ i j) hinv]
    simp only [metricRicciAt_apply_eq_ricciTensor, β, chartBasisFamily_apply]
  have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ Set.univ] p := by
    have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
      prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
    exact ⟨ht, interior_subset hx⟩
  exact (hscalar.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem

theorem IsSlabLimit.scalar_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    ContinuousOn (fun p : ℝ × L.space.M => metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2)
      (Set.Icc (-delta) 0 ×ˢ Set.univ) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_scalar_continuousOn L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
