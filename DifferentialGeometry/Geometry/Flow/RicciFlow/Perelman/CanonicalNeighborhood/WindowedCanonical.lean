module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Data.Finset.Lattice.Fold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBoundsLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Neck.CanonicalMetricSandwich
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedPositiveBufferedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedStrongNeckTransport
public import DifferentialGeometry.Topology.Connected.OpenPartialHomeomorph

public section

section WindowedComponentImage

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent_of_isOpen
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hopenU : IsOpen K.domain.carrier) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  have hh := W.embedding.toOpenPartialHomeomorph.image_eq_connectedComponent_of_isCompact
    K.domain.compact K.domain.connected.isPreconnected hopenU
    (W.canonical_domain_subset_source K hbuffer) (interior_subset K.center_inside)
  change W.embedding '' K.domain.carrier = connectedComponent (W.embedding W.model.basepoint) at hh
  rwa [W.base_map] at hh

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hwhole : K.domain.carrier = connectedComponent W.model.basepoint) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  let : LocallyConnectedSpace W.model.M :=
    ChartedSpace.locallyConnectedSpace ThreeSpace W.model.M
  exact W.image_canonical_domain_eq_connectedComponent_of_isOpen K hbuffer
    (hwhole ▸ isOpen_connectedComponent)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end WindowedComponentImage

section WindowedNeckCanonicalLimit

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.neck_image_constant_bounds (c : ℝ) (hc : 0 < c) :
    let C := max (sourceCurvatureBound 3 c)
      (max (4 * c) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c)))
    4 * c ≤ C ∧ sourceCurvatureBound 3 c ≤ C ∧
      2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c) ≤ C ∧
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c) ≤ C ∧
      C⁻¹ ≤ (2 * c)⁻¹ ∧ C⁻¹ ≤ (4 * c)⁻¹ ∧ 2 * c ≤ C := by
  dsimp only
  let C := max (sourceCurvatureBound 3 c)
    (max (4 * c) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c)))
  have hC4 : 4 * c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 c ≤ C := le_max_left _ _
  have hCgrad : 2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 c) ≤ C := by
    linarith only [hCgrad, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 c)]
  have hCtwo : 2 * c ≤ C := by linarith only [hc, hC4]
  have hCinv2 : C⁻¹ ≤ (2 * c)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * c) hCtwo
  have hCinv4 : C⁻¹ ≤ (4 * c)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * c) hC4
  exact ⟨hC4, hCcurv, hCgrad, hCtime, hCinv2, hCinv4, hCtwo⟩

theorem CanonicalWitness.eventually_neck_image_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (data : LocalNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hneck : K.alternative = CanonicalAlternative.neck data)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
      ∃ data' : LocalNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i)) K'.domain.carrier,
        K'.alternative = CanonicalAlternative.neck data' ∧
        data'.strong.map = data.strong.map.trans
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  obtain ⟨hC4, hCcurv, hCgrad, hCtime, hCinv2, hCinv4, hCtwo⟩ :=
    _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.neck_image_constant_bounds C2 hC2
  have hv : K.alternative.requiresVolume := by rw [hneck]; trivial
  let Psi (i : ℕ) : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hsource : ∀ᶠ i in atTop, K.domain.carrier ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      K.domain.compact zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have hballs := K.eventually_image_ball_sandwich_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hscalars := K.eventually_scalar_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcurvature := K.eventually_curvature_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hvolume := K.eventually_volume_lower_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar hv
  have hderivatives := K.eventually_scalar_derivative_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hnecks := data.strong.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hsource, hballs, hscalars, hcurvature, hvolume, hderivatives, hnecks]
    with i hsrc hball hscal hrm hvol hderiv hnk
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨nk, hmap⟩ := hnk
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  have hnk : ∃ nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
      nk.map = data.strong.map.trans (Psi i) := by
    have hh : ∃ nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (Psi i L.basepoint) (t (phi i)),
        nk.map = data.strong.map.trans (Psi i) := ⟨nk, hmap⟩
    rwa [hbase] at hh
  obtain ⟨nk, hnkmap⟩ := hnk
  have hregion : U.carrier = nk.region := by
    change Psi i '' K.domain.carrier = _
    rw [data.region_eq, StrongNeck.region, hnkmap, image_image]
    rfl
  let data' : LocalNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i)) U.carrier := {
    strong := nk
    region_eq := hregion
    boundary_eq := by
      rw [hregion, nk.frontier_region_eq_union_boundary_spheres, ← image_union, ← prod_union]
      rfl }
  let K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := by positivity
    eps_lt_one := by linarith only [hsmall]
    domain := U
    center_inside := hcenter
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := by
      rintro y ⟨z, hz, rfl⟩
      have hb := hscal z hz
      exact ⟨(mul_le_mul_of_nonneg_right hCinv2 (W (phi i)).scalar_pos.le).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right hCtwo (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.neck data'
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
        (mul_nonneg (W (phi i)).scalar_pos.le (Real.sqrt_nonneg _)))).trans hvol
    gradient := by
      intro v
      exact (hderiv.1 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgrad (W (phi i)).scalar_pos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    time_derivative := (hderiv.2).trans (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _)) }
  exact ⟨K', rfl, data', rfl, hnkmap⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_image_of_windowed_models_of_neck
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (nk : LocalNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hnk : K.alternative = CanonicalAlternative.neck nk)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      ∃ nk', K'.alternative = CanonicalAlternative.neck nk' ∧
        nk'.strong.map = Geometry.Metric.partialDiffeomorphTransMixed nk.strong.map
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C := by
    linarith [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 C2)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * C2)
      (by linarith : 2 * C2 ≤ C)
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * C2) hC4
  have hv : K.alternative.requiresVolume := by
    rw [hnk]
    trivial
  let Psi (i : ℕ) : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hsource : ∀ᶠ i in atTop, K.domain.carrier ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      K.domain.compact zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have hballs := K.eventually_image_ball_sandwich_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hscalars := K.eventually_scalar_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcurvature := K.eventually_curvature_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hvolume := K.eventually_volume_lower_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar hv
  have hderivatives := K.eventually_scalar_derivative_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hnecks := nk.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hsource, hballs, hscalars, hcurvature, hvolume, hderivatives, hnecks]
    with i hsrc hball hscal hrm hvol hderiv hnk'
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨nk₀, hmap₀⟩ := hnk'
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hout : ∃ out : LocalNeck (S (phi i)) (D (phi i)) (2 * alpha) (Psi i L.basepoint)
      (t (phi i)) (Psi i '' K.domain.carrier),
      out.strong.map = Geometry.Metric.partialDiffeomorphTransMixed nk.strong.map (Psi i) :=
    ⟨nk₀, hmap₀⟩
  rw [hbase] at hout
  obtain ⟨nk', hmap⟩ := hout
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  let K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := by positivity
    eps_lt_one := by linarith
    domain := U
    center_inside := hcenter
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := by
      rintro y ⟨z, hz, rfl⟩
      have hb := hscal z hz
      exact ⟨(mul_le_mul_of_nonneg_right hCinv2 (W (phi i)).scalar_pos.le).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * C2 ≤ C) (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.neck nk'
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
        (mul_nonneg (W (phi i)).scalar_pos.le (Real.sqrt_nonneg _)))).trans hvol
    gradient := by
      intro v
      exact (hderiv.1 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgrad (W (phi i)).scalar_pos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    time_derivative := (hderiv.2).trans (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _)) }
  exact ⟨K', rfl, nk', rfl, hmap⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
end WindowedNeckCanonicalLimit

section WindowedNeckChainTransport

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem OrderedNeckChain.exists_windowed_transport_tolerance
    {P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval}
    [PreconnectedSpace P.M] {alpha : ℝ} {V : Set P.M}
    (chain : OrderedNeckChain P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (Geometry.Neck.neckModelTolerance alpha) 0 V)
    (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ delta₀ : ℝ, 0 < delta₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (delta kappa : ℝ) (x : M) (t : ℝ)
        (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta₀ →
        IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        ∀ hmodel : W.model = P,
          ∃ necks : ∀ i, StrongNeck S D (2 * alpha)
              (W.embedding (hmodel.symm ▸ chain.centers i)) t,
            ∀ i, (necks i).map = (hmodel.symm ▸ (chain.necks i).map).trans W.embedding := by
  classical
  choose d hdpos hd using fun i => (chain.necks i).exists_windowed_transport_tolerance ha hsmall
  have hn : (Finset.univ : Finset (Fin chain.count)).Nonempty :=
    ⟨⟨0, chain.count_pos⟩, Finset.mem_univ _⟩
  let delta₀ := Finset.univ.inf' hn d
  have hpos : 0 < delta₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hdpos i
  refine ⟨delta₀, hpos, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta hS hreg hmodel
  have hdi (i : Fin chain.count) : delta ≤ d i :=
    hdelta.trans (Finset.inf'_le _ (Finset.mem_univ i))
  choose necks hmap using fun i => hd i M D S delta kappa x t W (hdi i) hS hreg hmodel
  exact ⟨necks, hmap⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end WindowedNeckChainTransport
