module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarBuffer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCapCanonicalLimit
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonDistanceConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem eventually_image_depth_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {V : Set L.M} (hV : IsCompact V) {H : ℝ}
    (hdepth : ∀ y ∈ V, 2 * max H 0 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, ∀ z ∈ (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' V,
      H / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ≤
        DifferentialGeometry.Geometry.Neck.metricDistance ((S (phi i)).metric (t (phi i))) (x (phi i)) z := by
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
  have hcompare (K : Set L.M) (hK : IsCompact K) : ∀ᶠ i in atTop,
      K ⊆ (Psi i).source ∧
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (g i) (Psi i) K
          (Icc (-1 : ℝ) 0) 0 (1 / 4)) :=
    WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      hK zero_lt_one 0 (by norm_num)
  have hc : RiemannianMetricComplete (L.S.metric 0) :=
    ⟨MetricComplete.complete (L.atTime 0) hcomplete⟩
  have hdist := DifferentialGeometry.Geometry.Metric.Convergence.eventually_metricDistance_bounds_on_compact_of_comparisons
    L.S.metric g Psi (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
    hc hcompare (hV.insert L.basepoint)
  have hhalf : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (1 / 4 : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  filter_upwards [hdist] with i hdi
  rintro _ ⟨y, hy, rfl⟩
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hlo := (hdi L.basepoint (mem_insert _ _) y (mem_insert_of_mem _ hy)).1
  have hmul := mul_le_mul_of_nonneg_right hhalf
    (show 0 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y from ENNReal.toReal_nonneg)
  have hlower : H ≤ DifferentialGeometry.Geometry.Neck.metricDistance (g i 0) (Psi i L.basepoint) (Psi i y) := by
    linarith [hdepth y hy, le_max_left H 0]
  simp only [g, rescaledMetric, parabolicTime_zero, DifferentialGeometry.Geometry.Neck.metricDistance, edistOf_scale,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hlower
  rw [hbase] at hlower
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (W (phi i)).scalar_pos)).mpr (by
    simpa only [mul_comm, DifferentialGeometry.Geometry.Neck.metricDistance] using hlower)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.exists_eventually_buffered_image_of_windowed_models_of_cap_collar
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 H : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    {v : L.M} (neck : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps v 0)
    (hcentralTube : neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube)
    (hv : v ∈ cap.tube)
    (ha : 0 < alpha) (hasmall : alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance (alpha / 4))
    (hfar : ∀ y ∈ cap.tube, max 40000 (2 * max H 0) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ Ki : CanonicalWitness (S (phi i)) (D (phi i)) (2 * (alpha / 4)) (max C1 2)
          (max (sourceCurvatureBound 3 C2)
            (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
          (x (phi i)) (t (phi i)),
        Ki.domain.carrier =
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
        ∃ capi depthi, Ki.alternative = CanonicalAlternative.cap capi depthi ∧
          capi.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.tube ∧
          capi.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.core.carrier ∧
          capi.tubeMap = cap.tubeMap.trans
            (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
          ∃ ni : StrongNeck (S (phi i)) (D (phi i)) alpha
              ((W (phi i)).embedding (F.map i v)) (t (phi i)),
            ni.map = neck.map.trans
              (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
            ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
              B.tolerance = 2 * (alpha / 4) ∧ B.witness.domain.carrier = Ki.domain.carrier ∧
              B.witness.radius = Ki.radius ∧
              ∃ capB depthB, B.witness.alternative = CanonicalAlternative.cap capB depthB ∧ HEq capB capi := by
  let C0 := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC2 : 1 ≤ C2 := K.one_le_comparison_constant
  have hC0 : 1 ≤ C0 := by
    have hh : 4 * C2 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  obtain ⟨C, hC, hbuffer⟩ := exists_common_buffer_constant_of_cap_collar.{u} (max C1 2) C0 hC0
  have hqa : 0 < alpha / 4 := by positivity
  have hqsmall : 2 * (alpha / 4) < 1 / 11 := by linarith
  have hfar10000 : ∀ y ∈ cap.tube, 10000 < DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y := by
    intro y hy
    have hh := (le_max_left (40000 : ℝ) (2 * max H 0)).trans (hfar y hy)
    linarith
  have hKi := K.eventually_image_of_windowed_models_of_cap_with_strict_depth
    hS W hdelta hreg L hcomplete hphi F hcmp
    hscalar cap hcap (alpha := alpha / 4) hqa hqsmall heps hfar10000
  have hni := neck.eventually_transport_of_windowed_models hS W hdelta hreg L hcomplete hphi F hcmp
    hqa hqsmall heps
  have hdepth := eventually_image_depth_of_windowed_models hS W hdelta hreg L hcomplete hphi F hcmp
    cap.isCompact_tube (H := H) (fun y hy => (le_max_right _ _).trans (hfar y hy))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hKi, hni, hdepth] with i hKi hni hdepthi
  obtain ⟨Ki, hKiCarrier, capi, depthi, hKiAlt, htubei, hcorei, hmapi⟩ := hKi
  obtain ⟨ns, hns⟩ := hni
  let ni := ns.mono (by linarith : 2 * (alpha / 4) ≤ alpha) hasmall
  let Psi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ := Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hniMap : ni.map = neck.map.trans Psi := hns
  have hvi : (W (phi i)).embedding (F.map i v) ∈ capi.tube := by
    rw [htubei]
    exact mem_image_of_mem Psi hv
  have hcentral : ni.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ Psi '' cap.tube := by
    rw [hniMap]
    change (Psi ∘ neck.map) '' (univ ×ˢ ({0} : Set ℝ)) ⊆ _
    rw [image_comp]
    exact image_mono hcentralTube
  obtain ⟨B, hBeps, hBdomain, hBradius, capB, depthB, hBcap, hcapB⟩ :=
    hbuffer (M (phi i)) (D (phi i)) (S (phi i)) (2 * (alpha / 4)) alpha H
      (x (phi i)) ((W (phi i)).embedding (F.map i v)) (t (phi i)) Ki
      (by linarith) capi ⟨depthi, hKiAlt⟩ ni hvi (fun y hy => hdepthi y (hcentral hy))
  exact ⟨Ki, hKiCarrier, capi, depthi, hKiAlt, htubei, hcorei, hmapi, ni, hniMap,
    B, hBeps, hBdomain, hBradius, capB, depthB, hBcap, hcapB⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

private theorem cap_tube_map_eq_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps eps' : ℝ}
    {x : M} {t : ℝ} {U V : Set M} (heps : eps = eps') (hUV : U = V)
    {a : LocalCap S D eps x t U} {b : LocalCap S D eps' x t V} (h : HEq a b) :
    a.tubeMap = b.tubeMap := by
  cases heps
  cases hUV
  rw [eq_of_heq h]

theorem CanonicalWitness.exists_eventually_buffered_image_of_windowed_models_of_cap_with_neck_chart
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 H : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    {v : L.M} (neck : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps v 0) (hmap : ∀ z, cap.tubeMap z = neck.map z)
    (ha : 0 < alpha) (hasmall : alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance (alpha / 4))
    (hfar : ∀ y ∈ cap.tube, max 40000 (2 * max H 0) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ Ki : CanonicalWitness (S (phi i)) (D (phi i)) (2 * (alpha / 4)) (max C1 2)
          (max (sourceCurvatureBound 3 C2)
            (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
          (x (phi i)) (t (phi i)),
        Ki.domain.carrier =
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
        ∃ capi depthi, Ki.alternative = CanonicalAlternative.cap capi depthi ∧
          capi.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.tube ∧
          capi.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.core.carrier ∧
          capi.tubeMap = cap.tubeMap.trans
            (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
          ∃ ni : StrongNeck (S (phi i)) (D (phi i)) alpha
              ((W (phi i)).embedding (F.map i v)) (t (phi i)),
            ni.map = neck.map.trans
              (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
            ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
              B.tolerance = 2 * (alpha / 4) ∧ B.witness.domain.carrier = Ki.domain.carrier ∧
              B.witness.radius = Ki.radius ∧
              (∃ capB depthB, B.witness.alternative = CanonicalAlternative.cap capB depthB ∧ HEq capB capi) ∧
              B.witness.capTubeHasNeckChart alpha := by
  have hv : v ∈ cap.tube := by
    rw [← cap.tube_eq]
    exact ⟨(neck.center, 0), ⟨mem_univ _, by norm_num⟩,
      (hmap (neck.center, 0)).trans neck.center_eq⟩
  obtain ⟨C, hC, hevent⟩ := K.exists_eventually_buffered_image_of_windowed_models_of_cap_collar
    hS W hdelta hreg L hcomplete hphi F hcmp hscalar cap hcap neck
    (by
      rw [← cap.tube_eq]
      rintro y ⟨z, hz, rfl⟩
      refine ⟨z, ⟨hz.1, ?_⟩, hmap z⟩
      have hz0 : z.2 = 0 := hz.2
      rw [hz0]
      norm_num)
    hv ha hasmall heps hfar
  refine ⟨C, hC, hevent.mono ?_⟩
  intro i hi
  obtain ⟨Ki, hKi, capi, depthi, hKiAlt, htubei, hcorei, hmapi, ni, hni, B,
    hBeps, hBU, hBr, capB, depthB, hBAlt, hcapB⟩ := hi
  have hvalues : ∀ z, capi.tubeMap z = ni.map z := by
    intro z
    rw [hmapi, hni]
    change (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
      (W (phi i)).embedding) (cap.tubeMap z) =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
          (W (phi i)).embedding) (neck.map z)
    rw [hmap z]
  have hcapvalues : ∀ z, capB.tubeMap z = ni.map z := by
    rw [cap_tube_map_eq_of_heq hBeps hBU hcapB]
    exact hvalues
  refine ⟨Ki, hKi, capi, depthi, hKiAlt, htubei, hcorei, hmapi, ni, hni,
    B, hBeps, hBU, hBr, ⟨capB, depthB, hBAlt, hcapB⟩, ?_⟩
  intro cap' depth' hcap'
  rw [hBAlt] at hcap'
  cases hcap'
  exact ⟨_, ni, hcapvalues⟩

theorem CanonicalWitness.exists_eventually_buffered_image_of_windowed_models_of_cap
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 H : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    {v : L.M} (neck : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps v 0) (hmap : cap.tubeMap = neck.map)
    (hv : v ∈ cap.tube)
    (ha : 0 < alpha) (hasmall : alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance (alpha / 4))
    (hfar : ∀ y ∈ cap.tube, max 40000 (2 * max H 0) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ Ki : CanonicalWitness (S (phi i)) (D (phi i)) (2 * (alpha / 4)) (max C1 2)
          (max (sourceCurvatureBound 3 C2)
            (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
          (x (phi i)) (t (phi i)),
        Ki.domain.carrier =
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
        ∃ capi depthi, Ki.alternative = CanonicalAlternative.cap capi depthi ∧
          capi.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.tube ∧
          capi.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.core.carrier ∧
          capi.tubeMap = cap.tubeMap.trans
            (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
          ∃ ni : StrongNeck (S (phi i)) (D (phi i)) alpha
              ((W (phi i)).embedding (F.map i v)) (t (phi i)),
            ni.map = neck.map.trans
              (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
            ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
              B.tolerance = 2 * (alpha / 4) ∧ B.witness.domain.carrier = Ki.domain.carrier ∧
              B.witness.radius = Ki.radius ∧
              ∃ capB depthB, B.witness.alternative = CanonicalAlternative.cap capB depthB ∧ HEq capB capi := by
  apply K.exists_eventually_buffered_image_of_windowed_models_of_cap_collar
    hS W hdelta hreg L hcomplete hphi F hcmp hscalar cap hcap neck
    (by
      rw [← hmap, ← cap.tube_eq]
      apply image_mono
      intro z hz
      have hz0 : z.2 = 0 := hz.2
      exact ⟨hz.1, by rw [hz0]; norm_num⟩)
    hv ha hasmall heps hfar

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
