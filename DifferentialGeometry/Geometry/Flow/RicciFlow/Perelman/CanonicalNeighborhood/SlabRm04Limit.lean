module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabScalarLimit

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

private theorem slabRm04_formula
    (L : StaticTerminalLimit X depthBound)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M) (t : ℝ) (x : L.space.M)
    (V W Y Z : TangentSpace Topology.Manifold.ThreeSpaceModel x) :
    metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g t) x (vec4 V W Y Z) =
      -ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g t) x V Y * (g t).inner x W Z
        + ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g t) x W Y * (g t).inner x V Z
        + ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g t) x V Z * (g t).inner x W Y
        - ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g t) x W Z * (g t).inner x V Y
        + (metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) (g t) x / 2) *
          ((g t).inner x V Y * (g t).inner x W Z -
            (g t).inner x W Y * (g t).inner x V Z) := by
  classical
  have hdim : Module.finrank ℝ (TangentSpace Topology.Manifold.ThreeSpaceModel x) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  have hb := exists_orthonormal_basis (I := Topology.Manifold.ThreeSpaceModel) (g t) x
  rw [hdim] at hb
  obtain ⟨basis, hON⟩ := hb
  have horth : OrthonormalBasisAt (I := Topology.Manifold.ThreeSpaceModel) (g t) x basis := hON
  have hdata := SolutionOn.riemannFromRicci3DTraceDataAt (I := Topology.Manifold.ThreeSpaceModel)
    (flowOn (X.interval 0) g) (t := t) horth
  have h := kn_gform hdata V W Y Z
  dsimp only [flowOn, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    SolutionOn.scalar, SolutionFamily.scalar, SolutionFamily.rm04] at h
  simp only [neg_apply, metricRm04_apply, metricRicciAt_apply_eq_ricciTensor] at h
  linear_combination h

private theorem slabRm04_slots
    (L : StaticTerminalLimit X depthBound)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M) (t : ℝ) (x : L.space.M)
    (v : Fin 4 → TangentSpace Topology.Manifold.ThreeSpaceModel x) :
    metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g t) x v =
      metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g t) x (vec4 (v 0) (v 1) (v 2) (v 3)) := by
  congr 1
  funext i
  fin_cases i <;> rfl

theorem slabComparison_rm04Tensor_cont
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    tensor0SFamilyContinuousOnSet (I := Topology.Manifold.ThreeSpaceModel) 4 (Set.Icc a b)
      (fun t x => metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional Topology.Manifold.ThreeSpaceModel
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x0 => (trivializationAt ThreeSpace (TangentSpace Topology.Manifold.ThreeSpaceModel) x0).baseSet)
    (hN := fun x0 => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace Topology.Manifold.ThreeSpaceModel) x0))
  intro x0 idx
  let B := (trivializationAt ThreeSpace (TangentSpace Topology.Manifold.ThreeSpaceModel) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace Topology.Manifold.ThreeSpaceModel) x0).open_baseSet
  let f : ℝ × L.space.M → ℝ := fun p => metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g p.1) p.2
    (fun q => chartBasisVecFiber (I := Topology.Manifold.ThreeSpaceModel) x0 (idx q) p.2)
  have hcompOn : ContinuousOn f (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    let V (i : Fin 4) := chartBasisVecFiber (I := Topology.Manifold.ThreeSpaceModel) x0 (idx i)
    have hV (i : Fin 4) := (chartBasisVec_contMDiffOn (I := Topology.Manifold.ThreeSpaceModel) x0 (idx i)).mono hKB
    have hm (i j : Fin 4) :=
      slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK (V i) (V j) (hV i) (hV j)
    have hr (i j : Fin 4) :=
      slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK (V i) (V j) (hV i) (hV j)
    have hs : ContinuousOn
        (fun q : ℝ × L.space.M => metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) (g q.1) q.2)
        (Set.Icc a b ×ˢ K) :=
      (slabComparison_scalar_continuousOn L hle hk hcomp hab hsub).mono
        (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))
    have hc := (((((hr 0 2).neg.mul (hm 1 3)).add ((hr 1 2).mul (hm 0 3))).add
      ((hr 0 3).mul (hm 1 2))).sub ((hr 1 3).mul (hm 0 2))).add
      ((hs.div_const 2).mul (((hm 0 2).mul (hm 1 3)).sub ((hm 1 2).mul (hm 0 3))))
    have hcRm : ContinuousOn f (Set.Icc a b ×ˢ K) := by
      refine hc.congr (fun q _ => ?_)
      exact (slabRm04_slots L g q.1 q.2 _).trans
        (slabRm04_formula L g q.1 q.2 (V 0 q.2) (V 1 q.2) (V 2 q.2) (V 3 q.2))
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcRm.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hcompOn.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.rm04Tensor_cont
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    tensor0SFamilyContinuousOnSet (I := Topology.Manifold.ThreeSpaceModel) 4 (Set.Icc (-delta) 0)
      (fun t x => metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_rm04Tensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
