module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointNeckArmReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckDiameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBounds
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Topology.Connected.OpenPartialHomeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedGoodPointBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedRoundComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceBallSandwich
public import Mathlib.Analysis.Real.Pi.Bounds

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_windowedModelWitness_canonicalWitness_of_model_round_component
    {C1 C2 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
        ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
          {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
          {delta kappa : ℝ} {x : M} {t : ℝ}
          (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta0 →
          IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ K0 : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eta C1 C2 W.model.basepoint 0,
          (∃ whole R, K0.alternative = CanonicalAlternative.round whole R) →
          Nonempty (CanonicalWitness S D eps (2 * C1) C x t) := by
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2) ≤ C := by
    linarith only [hCgrad, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (2 * C2)]
  have hC2pos : 0 < C2 := lt_of_lt_of_le zero_lt_one hC2
  refine ⟨C, (by linarith only [hC4, hC2]), ?_⟩
  intro eps heps hepshalf
  obtain ⟨eta, heta, heta1, d, hd, hroundTransfer⟩ :=
    exists_windowedModelWitness_round_component_of_model_round_component.{u} heps hepshalf
  let E := 486 * C2 * (1 + 3 * C2)
  have hE : 0 < E := by dsimp only [E]; positivity
  let delta0 := min d (min (1 / 16) (min E⁻¹ ((4 * C1)⁻¹ ^ 2)))
  refine ⟨eta, heta, heta1, delta0, lt_min hd (lt_min (by norm_num)
    (lt_min (inv_pos.mpr hE) (sq_pos_of_pos (inv_pos.mpr (by positivity))))), ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta hS hregular K0 hround
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  obtain ⟨whole, R, _⟩ := hround
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hK0univ : K0.domain.carrier = univ := by rw [whole, PreconnectedSpace.connectedComponent_eq_univ]
  have hdd : delta ≤ d := hdelta.trans (min_le_left _ _)
  have hdrest := hdelta.trans (min_le_right _ _)
  have hd16 : delta ≤ 1 / 16 := hdrest.trans (min_le_left _ _)
  have hdrest' := hdrest.trans (min_le_right _ _)
  have hdE : delta ≤ E⁻¹ := hdrest'.trans (min_le_left _ _)
  have hdradius : delta ≤ (4 * C1)⁻¹ ^ 2 := hdrest'.trans (min_le_right _ _)
  have hd4 : delta ≤ 1 / 4 := hd16.trans (by norm_num)
  have hsmall : 486 * C2 * (1 + 3 * C2) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdE hE.le
    rwa [mul_inv_cancel₀ hE.ne'] at hh
  have hbuffer : 2 * (2 * C1) ≤ modelRadius delta := by
    calc
      2 * (2 * C1) = modelRadius ((4 * C1)⁻¹ ^ 2) := by
        rw [modelRadius, Real.sqrt_sq (by positivity), inv_inv]
        ring
      _ ≤ modelRadius delta := modelRadius_anti W.eps_pos hdradius
  let K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eta (2 * C1) C2 W.model.basepoint 0 :=
    K0.enlargeConstants (by linarith only [hC1]) le_rfl
  have hKuniv : K.domain.carrier = univ := hK0univ
  have hKouter : K.domain.carrier ⊆ riemannianBallOf (W.model.S.metric 0)
      W.model.basepoint (2 * C1) := by
    have hr : K0.radius ≤ C1 := by
      simpa only [hbase, Real.sqrt_one, div_one] using K0.radius_upper
    exact K0.inside_ball.trans (riemannianBallOf_mono _ _ (by linarith only [hr, hC1]))
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := W.exists_source_image_radius_of_reserve K
    (a := 2 * C1) (b := 2 * C1) (margin := 1 / 2)
    (hd16.trans (by norm_num)) (by norm_num; exact hd16) (by linarith only [hC1])
    (le_max_left _ _) (by linarith only [hbuffer, hC1]) (by rw [hKuniv]; exact subset_univ _)
    hKouter (by linarith only [hC1])
  rw [max_eq_left (by linarith only [hC1] : (2 : ℝ) ≤ 2 * C1)] at hrhi
  let U := W.canonicalDomainImage K hbuffer
  have hwhole : U.carrier = connectedComponent x :=
    W.image_canonical_domain_eq_connectedComponent_of_isOpen K hbuffer
      (by rw [hKuniv]; exact isOpen_univ)
  have R_univ : RoundComponent W.model.S eta W.model.basepoint 0 univ := hK0univ ▸ R
  obtain ⟨R'⟩ := hroundTransfer W hdd R_univ
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hC4, hC2])
  have hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ (2 * C2) ^ 2 := by
    intro s hs y _
    have hlim := ancientKappaThree_toKLim W.model W.model_ancient (by simp [ThreeSpace])
    have hscalar := (K0.scalar_bounds y (by rw [hK0univ]; exact mem_univ y)).2
    rw [hbase, mul_one] at hscalar
    have hh := hlim.rmNormSq_le_of_terminal_scalar_le W.model (by simp [ThreeSpace]) hs.2 y hscalar
    nlinarith only [hh, sq_nonneg C2]
  refine ⟨{
    Q_pos := W.scalar_pos
    time_mem := W.time_mem
    eps_pos := heps
    eps_lt_one := by linarith only [hepshalf]
    domain := U
    center_inside := W.mem_interior_canonicalDomainImage K hbuffer
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round hwhole (hwhole.symm ▸ R')
    volume := by intro hv; cases hv
    gradient := ?_
    time_derivative := ?_ }⟩
  · rintro y ⟨z, hz, rfl⟩
    have hb := W.scalar_bounds_on_canonical_domain K hd4 hbuffer hsmall hz
    exact ⟨(mul_le_mul_of_nonneg_right hCinv2 W.scalar_pos.le).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC4, hC2] : 2 * C2 ≤ C) W.scalar_pos.le)⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (W.curvature_bound_on_canonical_domain K hd4 hbuffer hz).trans
      (mul_le_mul_of_nonneg_right hCcurv W.scalar_pos.le)
  · intro v
    have hb := W.scalar_gradient_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel v
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCgrad W.scalar_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact (W.scalar_left_derivative_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel).trans
      (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _))

theorem exists_windowedModelWitness_canonicalWitness_of_round_model :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
        ∃ delta0 : ℝ, 0 < delta0 ∧
          ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
            {delta kappa : ℝ} {x : M} {t : ℝ}
            (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta0 →
            IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W.model →
            Nonempty (CanonicalWitness S D eps C1 C2 x t) := by
  let A := 2 * (Real.pi / Real.sqrt (1 / 6)) + 1
  have hA : 1 ≤ A := by
    have hDia : 0 ≤ Real.pi / Real.sqrt (1 / 6) := by positivity
    dsimp only [A]
    linarith
  obtain ⟨C, hC, htransfer⟩ :=
    exists_windowedModelWitness_canonicalWitness_of_model_round_component.{u} hA (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨2 * A, C, (by linarith), hC, ?_⟩
  intro eps heps hepshalf
  obtain ⟨eta, heta, heta1, delta0, hdelta0, hdelta⟩ := htransfer eps heps hepshalf
  refine ⟨delta0, hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hd hS hregular hround
  obtain ⟨K0, hK0univ⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    W.model hround W.model_scalar_base heta heta1
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow W.model hround le_rfl
    W.model.basepoint heta
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  have hwhole : K0.domain.carrier = connectedComponent W.model.basepoint := by
    rw [hK0univ, PreconnectedSpace.connectedComponent_eq_univ]
  let K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eta A 2 W.model.basepoint 0 := {
    K0 with
    alternative := CanonicalAlternative.round hwhole (hK0univ.symm ▸ R)
    volume := by intro hv; cases hv }
  exact hdelta W hd hS hregular K ⟨hwhole, hK0univ.symm ▸ R, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem capTubeHasNeckChart_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {eps eps' C1 C2 alpha : ℝ} {x : M} {t : ℝ}
    {K : CanonicalWitness S D eps C1 C2 x t} {K' : CanonicalWitness S D eps' C1 C2 x t}
    (heps : eps = eps') (hK : HEq K K') (h : K'.capTubeHasNeckChart alpha) :
    K.capTubeHasNeckChart alpha := by
  cases heps
  rw [eq_of_heq hK]
  exact h

theorem exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
        {delta kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S D x t),
        delta ≤ delta0 → IsSolutionOn S D →
        Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model →
          ∃ B : BufferedCanonical S D alpha C H x t, B.witness.capTubeHasNeckChart alpha := by
  let A := 2 * (Real.pi / Real.sqrt (1 / 6)) + 1
  have hA : 1 ≤ A := by
    have hnonneg : 0 ≤ Real.pi / Real.sqrt (1 / 6) := by positivity
    dsimp only [A]
    linarith
  obtain ⟨C, hC, htransfer⟩ := exists_windowedModelWitness_canonicalWitness_of_model_round_component.{u}
    hA (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨eta, heta, heta1, delta0, hdelta0, hdelta⟩ :=
    htransfer (alpha / 2) (half_pos ha) (by linarith)
  refine ⟨max (2 * A) C + 1, delta0, by linarith [le_max_right (2 * A) C], hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hd hS hregular hround
  obtain ⟨K0, hK0univ⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    W.model hround W.model_scalar_base heta heta1
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow W.model hround le_rfl
    W.model.basepoint heta
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  have hwhole : K0.domain.carrier = connectedComponent W.model.basepoint := by
    rw [hK0univ, PreconnectedSpace.connectedComponent_eq_univ]
  let K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eta A 2 W.model.basepoint 0 := {
    K0 with alternative := CanonicalAlternative.round hwhole (hK0univ.symm ▸ R)
            volume := by intro hv; cases hv }
  obtain ⟨K'⟩ := hdelta W hd hS hregular K ⟨hwhole, hK0univ.symm ▸ R, rfl⟩
  have hfalse (cap : LocalCap S D (alpha / 2) x t K'.domain.carrier)
      (hdepth : ∀ y ∈ cap.tube,
        10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) : False := by
    let j : Fin cap.chain.count := ⟨0, cap.chain.count_pos⟩
    let p := (cap.chain.necks j).center
    have hv : cap.tubeMap (p, 0) ∈ cap.tube := by
      rw [← cap.tube_eq]
      exact ⟨(p, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hcontra := localCap_tube_depth_lt_two_mul_comparisonConstant K' cap hdepth hv
    have hsqrt : (1 / 10 : ℝ) < Real.sqrt (1 / 6) := by
      nlinarith [Real.sqrt_nonneg (1 / 6 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hratio : Real.pi / Real.sqrt (1 / 6) < 40 := by
      apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt (1 / 6))).mpr
      nlinarith [Real.pi_lt_four]
    dsimp only [A] at hcontra
    linarith
  have hcharts : K'.capTubeHasNeckChart alpha := by
    intro cap depth _
    exact (hfalse cap depth).elim
  obtain ⟨B, htol, hwit⟩ := K'.exists_bufferedCanonical_with_witness
    (H := H) (half_lt_self ha) (fun cap ⟨depth, _⟩ => (hfalse cap depth).elim)
  refine ⟨B, ?_⟩
  have henlarged := hcharts.enlarge_constants
    (show 2 * A ≤ max (2 * A) C + 1 by linarith [le_max_left (2 * A) C])
    (show C ≤ max (2 * A) C + 1 by linarith [le_max_right (2 * A) C])
  exact capTubeHasNeckChart_of_heq htol hwit henlarged

theorem exists_windowed_bufferedCanonical_of_round_model
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
        {delta kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S D x t),
        delta ≤ delta0 → IsSolutionOn S D →
        Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model → Nonempty (BufferedCanonical S D alpha C H x t) := by
  obtain ⟨C, delta, hC, hd, hmain⟩ :=
    exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model.{u} ha hsmall H
  exact ⟨C, delta, hC, hd, fun W hdelta hS hreg hround =>
    ⟨(hmain W hdelta hS hreg hround).choose⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
