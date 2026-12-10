module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBoundsLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Neck.CanonicalMetricSandwich
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedPositiveBufferedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false
noncomputable section
open Set
open scoped _root_.Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian _root_.MeasureTheory
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {x : M} {t : ℝ} {U : Set M}

theorem StrongNeck.exists_canonicalWitness_of_scalar_pos
    {eps : ℝ} (nk : StrongNeck S D eps x t)
    (hpositive : ∀ y ∈ nk.region, 0 < S.scalar t y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : CanonicalWitness S D eps 9 C x t,
      K.domain.carrier = nk.region ∧ K.radius = 9 / Real.sqrt (S.scalar t x) ∧
      ∃ data : LocalNeck S D eps x t K.domain.carrier,
        K.alternative = CanonicalAlternative.neck data ∧ data.strong = nk := by
  obtain ⟨domain, hdomain, hxDomain⟩ := nk.exists_compactDomain_region
  have hxU : x ∈ interior nk.region := hdomain ▸ hxDomain
  have hcompact : IsCompact nk.region := hdomain ▸ domain.compact
  let U := nk.region
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hx : x ∈ U := interior_subset hxU
  have hUne : U.Nonempty := ⟨x, hx⟩
  have hcont : Continuous (S.scalar t) := (metricScalar_smooth (S.metric t)).continuous
  obtain ⟨ymin, hymin, hmin⟩ := hcompact.exists_isMinOn hUne hcont.continuousOn
  obtain ⟨ymax, _, hmax⟩ := hcompact.exists_isMaxOn hUne hcont.continuousOn
  let m := S.scalar t ymin
  let B := S.scalar t ymax
  have hm : 0 < m := hpositive ymin hymin
  let Q := S.scalar t x
  have hQ : 0 < Q := hpositive x hx
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let curvature : M → ℝ := fun y => Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t y)
  have hcurvature : Continuous curvature := by
    exact Real.continuous_sqrt.comp
      (DifferentialGeometry.Geometry.Connection.MetricTrace.normSq0S_smooth
        (S.metric t) (metricRm04 (S.metric t))).continuous
  obtain ⟨zmax, _, hcurv⟩ := hcompact.exists_isMaxOn hUne hcurvature.continuousOn
  let Bcurv := curvature zmax
  let G := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
    Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S 1 t x)
  let T := |derivWithin (fun s => S.scalar s x) (Iic t) t|
  let mu := riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t)
  let : IsLocallyFiniteMeasure mu :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (S.metric t)
  let : mu.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.metric t)
  have hvol : 0 < mu U :=
    (isOpen_interior.measure_pos mu ⟨x, hxU⟩).trans_le (measure_mono interior_subset)
  have hvfin : mu U ≠ ⊤ := hcompact.measure_lt_top.ne
  let V := (mu U).toReal
  have hV : 0 < V := ENNReal.toReal_pos hvol.ne' hvfin
  obtain ⟨C, hC⟩ := exists_gt (max 1 (max (Q / m) (max (B / Q) (max (Bcurv / Q)
    (max (G / (Q * Real.sqrt Q)) (max (T / Q ^ 2) (V * (Q * Real.sqrt Q))⁻¹))))))
  have hCs : 1 < C ∧ Q / m < C ∧ B / Q < C ∧ Bcurv / Q < C ∧
      G / (Q * Real.sqrt Q) < C ∧ T / Q ^ 2 < C ∧
      (V * (Q * Real.sqrt Q))⁻¹ < C := by simpa only [max_lt_iff] using hC
  obtain ⟨hC1, hCm, hCB, hCrm, hCG, hCT, hCV⟩ := hCs
  have hCp : 0 < C := zero_lt_one.trans hC1
  have hCmin : C⁻¹ * Q ≤ m := by
    rw [← div_eq_inv_mul, div_le_iff₀ hCp]
    simpa only [mul_comm] using (div_le_iff₀ hm).mp hCm.le
  have hCvol : C⁻¹ / (Q * Real.sqrt Q) ≤ V := by
    rw [div_le_iff₀ (mul_pos hQ hroot)]
    exact (inv_le_comm₀ hCp (mul_pos hV (mul_pos hQ hroot))).mpr hCV.le
  have hbound : 9 ≤ 10 * Real.sqrt (1 - eps) := by
    have hroot : (9 / 10 : ℝ) ≤ Real.sqrt (1 - eps) := by
      apply Real.le_sqrt_of_sq_le
      exact le_sub_comm.mp (nk.eps_small.le.trans (by norm_num))
    calc
      9 = 10 * (9 / 10 : ℝ) := by norm_num
      _ ≤ 10 * Real.sqrt (1 - eps) := mul_le_mul_of_nonneg_left hroot (by norm_num)
  have hinner : riemannianBallOf (S.metric t) x (9 / Real.sqrt Q) ⊆ nk.region :=
    (riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hbound hroot.le)).trans nk.ball_subset_region
  have houter : nk.region ⊆ riemannianBallOf (S.metric t) x (2 * (9 / Real.sqrt Q)) :=
    nk.region_subset_ball.trans (riemannianBallOf_mono _ _ (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hroot.le))
  let data : LocalNeck S D eps x t domain.carrier := {
    strong := nk
    region_eq := hdomain
    boundary_eq := by
      rw [hdomain, nk.frontier_region_eq_union_boundary_spheres, ← image_union, ← prod_union]
      rfl }
  let K : CanonicalWitness S D eps 9 C x t := {
    Q_pos := hQ
    time_mem := nk.time_domain ⟨sub_le_self _ (inv_nonneg.mpr nk.Q_pos.le), le_rfl⟩
    eps_pos := nk.eps_pos
    eps_lt_one := nk.eps_small.trans (by norm_num)
    domain := domain
    center_inside := hxDomain
    radius := 9 / Real.sqrt Q
    radius_lower := by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hroot.le
    radius_upper := le_rfl
    ball_inside := by rw [hdomain]; exact hinner
    inside_ball := by rw [hdomain]; exact houter
    scalar_bounds := fun y hy => ⟨hCmin.trans (hmin (hdomain ▸ hy)),
      (hmax (hdomain ▸ hy)).trans ((div_le_iff₀ hQ).mp hCB.le)⟩
    rm_bound := fun y hy => (hcurv (hdomain ▸ hy)).trans ((div_le_iff₀ hQ).mp hCrm.le)
    alternative := CanonicalAlternative.neck data
    volume := by
      intro _
      change ENNReal.ofReal (C⁻¹ / (Q * Real.sqrt Q)) ≤ mu domain.carrier
      rw [hdomain]
      exact (ENNReal.ofReal_le_ofReal hCvol).trans (by rw [ENNReal.ofReal_toReal hvfin])
    gradient := by
      intro v
      have h := abs_scalarDifferential_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S t x v
      have hGQ : G ≤ C * Q * Real.sqrt Q := by
        simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hQ hroot)).mp hCG.le
      exact h.trans (mul_le_mul_of_nonneg_right hGQ (Real.sqrt_nonneg _))
    time_derivative := (div_le_iff₀ (sq_pos_of_pos hQ)).mp hCT.le }
  exact ⟨C, hC1.le, K, hdomain, rfl, data, rfl, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

theorem exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_trivial_cylinder_limit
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
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (htrivial : cover.TrivialModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ H : ℝ,
      ∃ B : BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let eps := Geometry.Neck.neckModelTolerance (alpha / 4) / 2
  have heps : 0 < eps := half_pos (Geometry.Neck.neckModelTolerance_pos (by positivity))
  have hepslt : eps < Geometry.Neck.neckModelTolerance (alpha / 4) := by
    dsimp only [eps]
    exact half_lt_self (Geometry.Neck.neckModelTolerance_pos (by positivity))
  have hepssmall : eps < 1 / 11 := hepslt.trans_le (Geometry.Neck.neckModelTolerance_le (alpha / 4)) |>.trans (by linarith)
  obtain ⟨_mark, _e, _hmarked, _hmetric, hnecks⟩ := KappaSolutions.exists_strongNeck_of_shrinkingCylinderCover_trivialModel L cover htrivial hscalar
  obtain ⟨nk, _hnkmap, _hnkcenter⟩ := hnecks eps heps hepssmall
  obtain ⟨C0, hC0, K, _hKregion, _hKradius, data, hKalt, _hKneck⟩ := nk.exists_canonicalWitness_of_scalar_pos
    (fun y _ => KappaSolutions.ancientKappa_scalar_pos L hL le_rfl y)
  let C1 := max (sourceCurvatureBound 3 C0)
    (max (4 * C0) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C0)))
  have hC1 : 1 ≤ max (max 9 2) C1 + 1 := by norm_num
  refine ⟨max (max 9 2) C1 + 1, hC1, ?_⟩
  filter_upwards [K.eventually_neck_image_of_windowed_models hS W hdelta hreg L hcomplete hphi F hcmp
    hscalar data hKalt (by positivity : 0 < alpha / 4) (by linarith) hepslt] with i hi
  obtain ⟨Ki, _hKiCarrier, datai, hKiAlt, _hmap⟩ := hi
  intro H
  obtain ⟨B, _hBeps, _hBDomain, _hBradius, nkB, halt, _hBneck⟩ := Ki.exists_bufferedCanonical_of_neck
    (H := H) (by linarith : 2 * (alpha / 4) < alpha) datai hKiAlt
  refine ⟨B, ?_⟩
  intro cap depth hdepth
  rw [halt] at hdepth
  cases hdepth

theorem exists_eventually_buffered_of_windowed_models_of_trivial_cylinder_limit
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
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (htrivial : cover.TrivialModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ H : ℝ,
      Nonempty (BufferedCanonical (S (phi i)) (D (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ :=
    exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_trivial_cylinder_limit
      hS W hdelta hreg L hcomplete hphi F hcmp hL hscalar cover htrivial ha hasmall
  refine ⟨C, hC, ?_⟩
  filter_upwards [hB] with i hi
  intro H
  obtain ⟨B, _⟩ := hi H
  exact ⟨B⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
