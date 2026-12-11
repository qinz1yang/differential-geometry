module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactPositiveCanonical
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBoundsLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Neck.CanonicalMetricSandwich
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

section x_descaf_design_111_14

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_image_ball_sandwich_of_windowed_models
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
    {eps C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1) :
    ∀ᶠ i in atTop, ∃ r : ℝ,
      (Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))))⁻¹ ≤ r ∧
      r ≤ max C1 2 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∧
      riemannianBallOf ((S (phi i)).metric (t (phi i))) (x (phi i)) r ⊆
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ⊆
        riemannianBallOf ((S (phi i)).metric (t (phi i))) (x (phi i)) (2 * r) := by
  obtain ⟨a, b, margin, ha, haC, hm, hreserve, hinner, houter⟩ :=
    K.exists_normalized_radial_reserve hscalar
  let eta := min (1 / 8 : ℝ) (margin / 8)
  have heta : 0 < eta := lt_min (by norm_num) (div_pos hm (by norm_num))
  have heta8 : eta ≤ 1 / 8 := min_le_left _ _
  have hetam : eta ≤ margin / 8 := min_le_right _ _
  have ha0 : 0 < a := by linarith only [ha, hm]
  have hminus : 0 < 1 - eta := by linarith only [heta8]
  have hplus : 0 < 1 + eta := by linarith only [heta]
  have hAcomp : 1 ≤ (1 - eta) * ((1 - eta)⁻¹) ^ 2 := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hminus.ne', one_mul]
    exact (one_le_inv₀ hminus).mpr (by linarith only [heta])
  have hLcomp : 1 + eta ≤ (1 + eta) ^ 2 := by nlinarith only [heta]
  have hratio : (1 + eta) * (2 - margin) < 2 * (1 - eta) := by
    nlinarith only [heta, hm, hetam, mul_pos heta hm]
  have htrans : (1 + eta) * b < 2 * (a / (1 - eta)⁻¹) := by
    rw [div_inv_eq_mul]
    calc
      _ < (1 + eta) * ((2 - margin) * a) := mul_lt_mul_of_pos_left hreserve hplus
      _ = ((1 + eta) * (2 - margin)) * a := by ring
      _ < (2 * (1 - eta)) * a := mul_lt_mul_of_pos_right hratio ha0
      _ = _ := by ring
  have hnum : 1 ≤ a * (1 - eta) := by
    nlinarith only [heta, heta8, hetam, hm, mul_lt_mul_of_pos_right ha hminus]
  have hnumC : a * (1 - eta) ≤ max C1 2 :=
    (mul_le_of_le_one_right ha0.le (by linarith only [heta])).trans haC.le
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  have hc : RiemannianMetricComplete (L.S.metric 0) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (L.atTime 0) hcomplete⟩
  have hcompare := WindowedModelWitness.eventually_composed_comparison hS W hdelta
    (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
    (hc.closedEBall_isCompact L.basepoint b) zero_lt_one 0 heta
  filter_upwards [hcompare] with i hi
  obtain ⟨hsource, ⟨cmp⟩⟩ := hi
  have hball : riemannianBallOf (L.S.metric 0) L.basepoint b ⊆
      riemannianClosedBallOf (L.S.metric 0) L.basepoint b := by
    intro y hy
    exact (show riemannianEDistOf (L.S.metric 0) L.basepoint y <
      ENNReal.ofReal b from hy).le
  obtain ⟨_, _, _, hin, hout⟩ := cmp.map_strict_ball_sandwich
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num) K.domain L.basepoint
    ha0 (inv_pos.mpr hminus) hplus hinner houter (hball.trans hsource)
    hball htrans hAcomp hLcomp
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  change riemannianBallOf (g i 0) (Psi i L.basepoint) (a / (1 - eta)⁻¹) ⊆
    Psi i '' K.domain.carrier at hin
  change Psi i '' K.domain.carrier ⊆
    riemannianBallOf (g i 0) (Psi i L.basepoint) ((1 + eta) * b) at hout
  rw [hbase, div_inv_eq_mul] at hin
  rw [hbase] at hout
  have hout' : Psi i '' K.domain.carrier ⊆
      riemannianBallOf (g i 0) (x (phi i)) (2 * (a * (1 - eta))) :=
    hout.trans (riemannianBallOf_mono _ _ (by simpa only [div_inv_eq_mul] using htrans.le))
  have hQ := Real.sqrt_pos.mpr (W (phi i)).scalar_pos
  have hscale (r : ℝ) :
      riemannianBallOf ((S (phi i)).metric (t (phi i))) (x (phi i))
          (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) =
        riemannianBallOf (g i 0) (x (phi i)) r := by
    have heq := riemannianBallOf_scaleMetric ((S (phi i)).scalar (t (phi i)) (x (phi i)))
      (W (phi i)).scalar_pos ((S (phi i)).metric (t (phi i))) (x (phi i))
      (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))))
    have hprod : Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
        (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) = r := by
      rw [mul_comm, div_mul_cancel₀ _ hQ.ne']
    rw [hprod] at heq
    simpa only [g, rescaledMetric, parabolicTime_zero] using heq.symm
  refine ⟨a * (1 - eta) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))),
    ?_, ?_, ?_, ?_⟩
  · simpa only [one_div] using div_le_div_of_nonneg_right hnum hQ.le
  · exact div_le_div_of_nonneg_right hnumC hQ.le
  · rw [hscale]
    exact hin
  · rw [show 2 * (a * (1 - eta) /
        Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) =
        (2 * (a * (1 - eta))) /
          Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) by
      exact (mul_div_assoc 2 (a * (1 - eta))
        (Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))))).symm, hscale]
    exact hout'

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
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
theorem CanonicalWitness.eventually_positive_image_of_windowed_models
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
    {eps C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (hpositive : ∃ whole data sec, K.alternative = CanonicalAlternative.positive whole data sec) :
    ∀ᶠ i in atTop, ∀ tolerance : ℝ, 0 < tolerance → tolerance < 1 →
      ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) tolerance (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
        K'.domain.carrier =
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
        ∃ whole data sec, K'.alternative = CanonicalAlternative.positive whole data sec := by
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
    linarith only [hCgrad, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 C2)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hCdouble : 2 * C2 ≤ C :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hC2.le).trans hC4
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * C2)
      hCdouble
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * C2) hC4
  obtain ⟨whole, data, sec, hpositive⟩ := hpositive
  have hKuniv : K.domain.carrier = univ := by rw [whole, PreconnectedSpace.connectedComponent_eq_univ]
  have hv : K.alternative.requiresVolume := by rw [hpositive]; trivial
  let c := C2⁻¹
  let B := c + 360 + C2
  let eta := min (1 / 4 : ℝ) (c / (8 * B))
  have hc : 0 < c := inv_pos.mpr hC2
  have hB : 0 < B := by dsimp only [B]; positivity
  have heta : 0 < eta := lt_min (by norm_num) (div_pos hc (by positivity))
  have heta4 : eta ≤ 1 / 4 := min_le_left _ _
  have hmargin : (2 * C2)⁻¹ ≤ c - 4 * eta * (c + 360 + C2) := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * B)).mp
      (min_le_right (1 / 4 : ℝ) (c / (8 * B)))
    have heq : (2 * C2)⁻¹ = c / 2 := by dsimp only [c]; field_simp
    rw [heq]
    dsimp only [B] at hm
    change eta * (8 * (c + 360 + C2)) ≤ c at hm
    linarith only [hm]
  let Psi (i : ℕ) : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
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
  have hsectionalCompare := WindowedModelWitness.eventually_composed_comparison hS W hdelta
    (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
    K.domain.compact zero_lt_one 2 heta
  filter_upwards [hballs, hscalars, hcurvature, hvolume, hderivatives, hsectionalCompare]
    with i hball hscal hrm hvol hderiv hcomparison
  intro tolerance htol htol1
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨hsrc, ⟨cmp⟩⟩ := hcomparison
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  have hwhole : U.carrier = connectedComponent (x (phi i)) := by
    have hh := (Psi i).toOpenPartialHomeomorph.image_eq_connectedComponent_of_isCompact
      K.domain.compact K.domain.connected.isPreconnected
      (by rw [hKuniv]; exact isOpen_univ) hsrc (interior_subset K.center_inside)
    change Psi i '' K.domain.carrier = connectedComponent (Psi i L.basepoint) at hh
    rwa [hbase] at hh
  obtain ⟨data'⟩ := Geometry.Neck.positiveComponent_transport_of_partialDiffeomorph_lift data (Psi i) hsrc
  let V : TopologicalSpace.Opens L.M := ⊤
  have hVsrc : (V : Set L.M) ⊆ (Psi i).source := by rw [show (V : Set L.M) = univ from rfl, ← hKuniv]; exact hsrc
  have hVK : (V : Set L.M) ⊆ K.domain.carrier := by rw [hKuniv]; exact subset_univ _
  have hsecmodel : SecLower (L.S.metric 0) c V := by
    change SecLower (L.S.metric 0) C2⁻¹ univ
    simpa only [hscalar, mul_one, hKuniv] using sec
  have hrmmodel : ∀ y ∈ (V : Set L.M), normSq0S (L.S.metric 0) y 4
      (metricRm04At (L.S.metric 0) y) ≤ C2 ^ 2 := by
    intro y hy
    have hh := K.rm_bound y (hVK hy)
    rw [hscalar, mul_one] at hh
    exact Analysis.le_sq_of_sqrt_le (normSq0S_nonneg _ _ _ _) hh
  have hsecimage := cmp.secLower_image V hVsrc hVK
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 0) (by linarith only [heta4]) le_rfl hc.le hC2.le hsecmodel hrmmodel
  have hsecsource : SecLower ((S (phi i)).metric (t (phi i)))
      (C⁻¹ * (S (phi i)).scalar (t (phi i)) (x (phi i))) U.carrier := by
    have hh := hsecimage.mono (hCinv2.trans hmargin)
    simp only [rescaledMetric, parabolicTime_zero] at hh
    apply (secLower_scaleMetric_iff (W (phi i)).scalar_pos _ U.carrier).mp
    change SecLower (scaleMetric ((S (phi i)).scalar (t (phi i)) (x (phi i)))
      (W (phi i)).scalar_pos ((S (phi i)).metric (t (phi i)))) C⁻¹
      (Psi i '' K.domain.carrier)
    simpa only [show (V : Set L.M) = univ from rfl, hKuniv] using hh
  let K' : CanonicalWitness (S (phi i)) (D (phi i)) tolerance (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := htol
    eps_lt_one := htol1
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
        hb.2.trans (mul_le_mul_of_nonneg_right hCdouble (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.positive hwhole data' hsecsource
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
  exact ⟨K', rfl, hwhole, data', hsecsource, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_image_of_windowed_models_of_positive_component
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
    (hpositive : ∃ whole data sec, K.alternative = CanonicalAlternative.positive whole data sec)
    (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) alpha (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      ∃ whole data sec, K'.alternative = CanonicalAlternative.positive whole data sec := by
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
  obtain ⟨whole, data, sec, hpos⟩ := hpositive
  have hKuniv : K.domain.carrier = univ := by
    rw [whole, PreconnectedSpace.connectedComponent_eq_univ]
  have hv : K.alternative.requiresVolume := by
    rw [hpos]
    trivial
  let c := C2⁻¹
  have hc : 0 < c := inv_pos.mpr hC2
  let B := c + 360 + C2
  have hB : 0 < B := by dsimp only [B]; positivity
  let eta := min (1 / 2) (c / (8 * B))
  have heta : 0 < eta := lt_min (by norm_num) (div_pos hc (by positivity))
  have hetahalf : eta ≤ 1 / 2 := min_le_left _ _
  have hetabound : eta ≤ c / (8 * B) := min_le_right _ _
  let Psi (i : ℕ) : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hcomparisons := WindowedModelWitness.eventually_composed_comparison hS W hdelta
    (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
    K.domain.compact zero_lt_one 2 heta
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
  filter_upwards [hcomparisons, hballs, hscalars, hcurvature, hvolume, hderivatives]
    with i hcomparison hball hscal hrm hvol hderiv
  obtain ⟨hsrc, ⟨cmp⟩⟩ := hcomparison
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hwhole : U.carrier = connectedComponent (x (phi i)) := by
    have hh := (Psi i).toOpenPartialHomeomorph.image_eq_connectedComponent_of_isCompact
      K.domain.compact K.domain.connected.isPreconnected
      (by rw [hKuniv]; exact isOpen_univ) hsrc (interior_subset K.center_inside)
    change Psi i '' K.domain.carrier = connectedComponent (Psi i L.basepoint) at hh
    rwa [hbase] at hh
  obtain ⟨data'⟩ := Geometry.Neck.positiveComponent_transport_of_partialDiffeomorph_lift data (Psi i) hsrc
  have hsrcsec : SecLower ((S (phi i)).metric (t (phi i)))
      (C⁻¹ * (S (phi i)).scalar (t (phi i)) (x (phi i))) U.carrier := by
    let V : TopologicalSpace.Opens L.M := ⊤
    have hVsource : (V : Set L.M) ⊆ (Psi i).source := by
      rw [show (V : Set L.M) = univ from rfl, ← hKuniv]
      exact hsrc
    have hVA : (V : Set L.M) ⊆ K.domain.carrier := by
      rw [hKuniv]
      exact subset_univ _
    have hsecmodel : SecLower (L.S.metric 0) c V := by
      change SecLower (L.S.metric 0) C2⁻¹ univ
      simpa only [hscalar, mul_one, hKuniv] using sec
    have hrmmodel : ∀ y ∈ (V : Set L.M), normSq0S (L.S.metric 0) y 4
        (metricRm04At (L.S.metric 0) y) ≤ C2 ^ 2 := by
      intro y _
      have hb := K.rm_bound y (by rw [hKuniv]; exact mem_univ y)
      rw [hscalar, mul_one] at hb
      change Real.sqrt (L.rmNormSq 0 y) ≤ C2 at hb
      have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg L 0 y)
      change L.rmNormSq 0 y ≤ C2 ^ 2
      nlinarith [Real.sqrt_nonneg (L.rmNormSq 0 y)]
    have hh := cmp.secLower_image (F := Psi i) V hVsource hVA
      (by norm_num : (0 : ℝ) ∈ Icc (-1) 0) hetahalf le_rfl hc.le hC2.le hsecmodel hrmmodel
    have hbound : C⁻¹ ≤ c - 4 * eta * (c + 360 + C2) := by
      have hm := (le_div_iff₀ (by positivity : 0 < 8 * B)).mp hetabound
      have hinv : (2 * C2)⁻¹ = c / 2 := by dsimp only [c]; field_simp
      rw [hinv] at hCinv2
      dsimp only [B] at hm
      linarith
    have hscaled : SecLower
        (scaleMetric ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
          ((S (phi i)).metric (t (phi i)))) C⁻¹ U.carrier := by
      have hm := hh.mono hbound
      simp only [rescaledMetric, parabolicTime_zero] at hm
      change SecLower
        (scaleMetric ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
          ((S (phi i)).metric (t (phi i)))) C⁻¹ (Psi i '' univ) at hm
      change SecLower _ C⁻¹ (Psi i '' K.domain.carrier)
      simpa only [hKuniv] using hm
    exact (secLower_scaleMetric_iff (W (phi i)).scalar_pos
      ((S (phi i)).metric (t (phi i))) U.carrier).mp hscaled
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  let K' : CanonicalWitness (S (phi i)) (D (phi i)) alpha (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := ha
    eps_lt_one := ha1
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
    alternative := CanonicalAlternative.positive hwhole data' hsrcsec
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
  exact ⟨K', rfl, hwhole, data', hsrcsec, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
end x_descaf_design_111_14

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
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

theorem CanonicalWitness.exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_positive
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
    {eps C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (hpositive : ∃ whole data sec, K.alternative = CanonicalAlternative.positive whole data sec) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ (alpha : ℝ), 0 < alpha → ∀ (H : ℝ),
      ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let C0 := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC : 1 ≤ max (max C1 2) C0 + 1 := by
    linarith [le_max_left (max C1 2) C0, le_max_right C1 2]
  refine ⟨max (max C1 2) C0 + 1, hC, ?_⟩
  filter_upwards [K.eventually_positive_image_of_windowed_models hS W hdelta hreg L
    hcomplete hphi F hcmp hscalar hpositive] with i hi
  intro alpha ha H
  let tolerance := min (alpha / 2) (1 / 2 : ℝ)
  have htol : 0 < tolerance := lt_min (by positivity) (by norm_num)
  have htol1 : tolerance < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htola : tolerance < alpha := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨Ki, _hKi, whole, data, sec, halt⟩ := hi tolerance htol htol1
  obtain ⟨B, _hBtol, _hBdomain, _hBradius, wholeB, dataB, secB, haltB⟩ :=
    Ki.exists_bufferedCanonical_of_positive (H := H) htola ⟨whole, data, sec, halt⟩
  refine ⟨B, ?_⟩
  intro cap depth hcap
  rw [haltB] at hcap
  cases hcap

theorem CanonicalWitness.exists_eventually_buffered_of_windowed_models_of_positive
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
    {eps C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (hpositive : ∃ whole data sec, K.alternative = CanonicalAlternative.positive whole data sec) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ (alpha : ℝ), 0 < alpha → ∀ (H : ℝ),
      Nonempty (BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ :=
    K.exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_positive
      hS W hdelta hreg L hcomplete hphi F hcmp hscalar hpositive
  refine ⟨C, hC, ?_⟩
  filter_upwards [hB] with i hi
  intro alpha ha H
  obtain ⟨B, _⟩ := hi alpha ha H
  exact ⟨B⟩

theorem exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_compact_positive_limit
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L) [CompactSpace L.M]
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) (data : Geometry.Neck.PositiveComponent (univ : Set L.M)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ (alpha : ℝ), 0 < alpha → ∀ (H : ℝ),
      ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let _ : ConnectedSpace L.M := hL.connected
  obtain ⟨A, C0, _hA, _hC0, hK⟩ := exists_positive_canonicalWitness_of_compact_ancientKappa
    L hL data le_rfl L.basepoint
  obtain ⟨K, _hKuniv, hpositive⟩ := hK (1 / 2) (by norm_num) (by norm_num)
  exact K.exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_positive hS W hdelta hreg L
    (hL.complete 0 (by simp)) hphi F hcmp hscalar hpositive

theorem exists_eventually_buffered_of_windowed_models_of_compact_positive_limit
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L) [CompactSpace L.M]
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) (data : Geometry.Neck.PositiveComponent (univ : Set L.M)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ (alpha : ℝ), 0 < alpha → ∀ (H : ℝ),
      Nonempty (BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ :=
    exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_compact_positive_limit
      hS W hdelta hreg L hL hphi F hcmp hscalar data
  refine ⟨C, hC, ?_⟩
  filter_upwards [hB] with i hi
  intro alpha ha H
  obtain ⟨B, _⟩ := hi alpha ha H
  exact ⟨B⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
