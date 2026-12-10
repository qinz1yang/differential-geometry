module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientPositive

public section

set_option autoImplicit false

noncomputable section

section CompactPositiveCanonical

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian _root_.MeasureTheory
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [CompactSpace M] [ConnectedSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {x : M} {t : ℝ}

theorem exists_positive_canonicalWitness_of_compact
    (ht : t ∈ D.carrier) (hpositive : ∀ y : M, 0 < S.scalar t y)
    (data : Geometry.Neck.PositiveComponent (univ : Set M)) {sec : ℝ} (hsec : 0 < sec)
    (hsectional : SecLower (S.metric t) sec univ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ K : CanonicalWitness S D eps A C x t, K.domain.carrier = univ ∧
        ∃ whole positive lower, K.alternative = CanonicalAlternative.positive whole positive lower := by
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcont : Continuous (S.scalar t) := (metricScalar_smooth (S.metric t)).continuous
  obtain ⟨ymin, _hymin, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set M).Nonempty) hcont.continuousOn
  obtain ⟨ymax, _hymax, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set M).Nonempty) hcont.continuousOn
  let m := S.scalar t ymin
  let B := S.scalar t ymax
  have hm : 0 < m := hpositive ymin
  let Q := S.scalar t x
  have hQ : 0 < Q := hpositive x
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let curvature : M → ℝ := fun y => Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t y)
  have hcurvature : Continuous curvature := Real.continuous_sqrt.comp
    (DifferentialGeometry.Geometry.Connection.MetricTrace.normSq0S_smooth (S.metric t) (metricRm04 (S.metric t))).continuous
  obtain ⟨zmax, _hzmax, hcurv⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set M).Nonempty) hcurvature.continuousOn
  let Bcurv := curvature zmax
  let G := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x)
  let T := |derivWithin (fun s => S.scalar s x) (Iic t) t|
  let mu := riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t)
  let _ : IsLocallyFiniteMeasure mu := riemannianVolumeMeasure_isLocallyFiniteMeasure (S.metric t)
  let _ : mu.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.metric t)
  have hvol : 0 < mu univ := isOpen_univ.measure_pos mu univ_nonempty
  have hvfin : mu univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  let V := (mu univ).toReal
  have hV : 0 < V := ENNReal.toReal_pos hvol.ne' hvfin
  have hdist : Continuous (fun y => DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (S.metric t) x y)).comp
      (continuous_riemannianEDist (S.metric t) x).continuousAt
  obtain ⟨yfar, _hyfar, hfar⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set M).Nonempty) hdist.continuousOn
  let r := max (Real.sqrt Q)⁻¹ (DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x yfar + 1)
  have hr : (Real.sqrt Q)⁻¹ ≤ r := le_max_left _ _
  have hrpos : 0 < r := (inv_pos.mpr hroot).trans_le hr
  have hAr : 1 ≤ r * Real.sqrt Q := by
    have hh := mul_le_mul_of_nonneg_right hr hroot.le
    simpa only [inv_mul_cancel₀ hroot.ne'] using hh
  have houter : (univ : Set M) ⊆ riemannianBallOf (S.metric t) x (2 * r) := by
    intro y _
    have hy : DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y < 2 * r := by
      have hh : DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x yfar := hfar (mem_univ y)
      have hh' := le_max_right (Real.sqrt Q)⁻¹ (DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x yfar + 1)
      change DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x yfar + 1 ≤ r at hh'
      linarith
    change riemannianEDistOf (S.metric t) x y < ENNReal.ofReal (2 * r)
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (S.metric t) x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * r)).mpr hy
  obtain ⟨C, hC⟩ := exists_gt (max 1 (max (Q / m) (max (B / Q) (max (Bcurv / Q)
    (max (G / (Q * Real.sqrt Q)) (max (T / Q ^ 2) (max (V * (Q * Real.sqrt Q))⁻¹ (Q / sec))))))))
  have hCs : 1 < C ∧ Q / m < C ∧ B / Q < C ∧ Bcurv / Q < C ∧
      G / (Q * Real.sqrt Q) < C ∧ T / Q ^ 2 < C ∧ (V * (Q * Real.sqrt Q))⁻¹ < C ∧ Q / sec < C := by
    simpa only [max_lt_iff] using hC
  obtain ⟨hC1, hCm, hCB, hCrm, hCG, hCT, hCV, hCsec⟩ := hCs
  have hCp : 0 < C := zero_lt_one.trans hC1
  have hCmin : C⁻¹ * Q ≤ m := by
    rw [← div_eq_inv_mul, div_le_iff₀ hCp]
    simpa only [mul_comm] using (div_le_iff₀ hm).mp hCm.le
  have hCvol : C⁻¹ / (Q * Real.sqrt Q) ≤ V := by
    rw [div_le_iff₀ (mul_pos hQ hroot)]
    exact (inv_le_comm₀ hCp (mul_pos hV (mul_pos hQ hroot))).mpr hCV.le
  have hCsec' : C⁻¹ * Q ≤ sec := by
    rw [← div_eq_inv_mul, div_le_iff₀ hCp]
    simpa only [mul_comm] using (div_le_iff₀ hsec).mp hCsec.le
  let domain : Geometry.Neck.CompactDomain M := {
    carrier := univ
    compact := isCompact_univ
    connected := isConnected_univ
    regular_closed := by simp
    boundary_chart := by simp }
  refine ⟨r * Real.sqrt Q, C, hAr, hC1.le, ?_⟩
  intro eps heps heps1
  have whole : domain.carrier = connectedComponent x := (PreconnectedSpace.connectedComponent_eq_univ (x := x)).symm
  have lower : SecLower (S.metric t) (C⁻¹ * Q) domain.carrier := hsectional.mono hCsec'
  let K : CanonicalWitness S D eps (r * Real.sqrt Q) C x t := {
    Q_pos := hQ
    time_mem := ht
    eps_pos := heps
    eps_lt_one := heps1
    domain := domain
    center_inside := by change x ∈ interior (univ : Set M); rw [interior_univ]; trivial
    radius := r
    radius_lower := hr
    radius_upper := by rw [mul_div_cancel_right₀ _ hroot.ne']
    ball_inside := subset_univ _
    inside_ball := houter
    scalar_bounds := fun y _ => ⟨hCmin.trans (hmin (mem_univ y)),
      (hmax (mem_univ y)).trans ((div_le_iff₀ hQ).mp hCB.le)⟩
    rm_bound := fun y _ => (hcurv (mem_univ y)).trans ((div_le_iff₀ hQ).mp hCrm.le)
    alternative := CanonicalAlternative.positive whole data lower
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal hCvol).trans (by rw [ENNReal.ofReal_toReal hvfin])
    gradient := by
      intro v
      have h := abs_scalarDifferential_le S t x v
      have hGQ : G ≤ C * Q * Real.sqrt Q := by
        simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hQ hroot)).mp hCG.le
      exact h.trans (mul_le_mul_of_nonneg_right hGQ (Real.sqrt_nonneg _))
    time_derivative := (div_le_iff₀ (sq_pos_of_pos hQ)).mp hCT.le }
  exact ⟨K, rfl, whole, data, lower, rfl⟩

theorem exists_bufferedCanonical_of_compact_positive
    (ht : t ∈ D.carrier) (hpositive : ∀ y : M, 0 < S.scalar t y)
    (data : Geometry.Neck.PositiveComponent (univ : Set M)) {sec : ℝ} (hsec : 0 < sec)
    (hsectional : SecLower (S.metric t) sec univ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ alpha : ℝ, 0 < alpha → ∀ H : ℝ,
      Nonempty (BufferedCanonical S D alpha C H x t) := by
  obtain ⟨A, C, hA, hC, hK⟩ := exists_positive_canonicalWitness_of_compact (x := x)
    ht hpositive data hsec hsectional
  refine ⟨max A C + 1, by linarith [le_max_right A C], ?_⟩
  intro alpha ha H
  let eps := min (alpha / 2) (1 / 2 : ℝ)
  have heps : 0 < eps := lt_min (by positivity) (by norm_num)
  have heps1 : eps < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hepsa : eps < alpha := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨K, _hKuniv, whole, positive, lower, hKalt⟩ := hK eps heps heps1
  apply K.exists_bufferedCanonical hepsa
  intro cap hc
  obtain ⟨depth, halt⟩ := hc
  rw [hKalt] at halt
  cases halt

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end CompactPositiveCanonical

section CompactAncientPositiveWitness

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_positive_canonicalWitness_of_compact_ancientKappa
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (data : Neck.PositiveComponent (univ : Set F.M)) {t : ℝ} (ht : t ≤ 0) (x : F.M) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ K : CanonicalWitness F.S Neck.ancientTimeInterval eps A C x t, K.domain.carrier = univ ∧
        ∃ whole positive lower, K.alternative = CanonicalAlternative.positive whole positive lower := by
  let _ : ConnectedSpace F.M := hF.connected
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hpos := ancientKappa_curvatureOperatorPositive_of_compact F hF hdim
  have hsec : HasPositiveSectionalCurvature (F.S.metric t) :=
    fun y v w hvw => ((curvatureOperatorPositiveAt_iff_sectional
      (F.S.metric t) y hdim).mp (hpos t ht y)) v w (by
        simpa only [Curvature.Riemann.sectionalCurvatureDenominator_def] using
          Curvature.Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent
            (F.S.metric t) y v w hvw)
  obtain ⟨c, hc, hclower⟩ := exists_pos_secLower_of_compact_positive_sectional (F.S.metric t) hsec
  exact exists_positive_canonicalWitness_of_compact ht
    (fun y => ancientKappa_scalar_pos F hF ht y) data hc hclower

theorem exists_bufferedCanonical_of_compact_ancientKappa_of_positiveComponent
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (data : Neck.PositiveComponent (univ : Set F.M)) {t : ℝ} (ht : t ≤ 0) (x : F.M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ alpha : ℝ, 0 < alpha → ∀ H : ℝ,
      Nonempty (BufferedCanonical F.S Neck.ancientTimeInterval alpha C H x t) := by
  let _ : ConnectedSpace F.M := hF.connected
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hpos := ancientKappa_curvatureOperatorPositive_of_compact F hF hdim
  have hsec : HasPositiveSectionalCurvature (F.S.metric t) :=
    fun y v w hvw => ((curvatureOperatorPositiveAt_iff_sectional
      (F.S.metric t) y hdim).mp (hpos t ht y)) v w (by
        simpa only [Curvature.Riemann.sectionalCurvatureDenominator_def] using
          Curvature.Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent
            (F.S.metric t) y v w hvw)
  obtain ⟨c, hc, hclower⟩ := exists_pos_secLower_of_compact_positive_sectional (F.S.metric t) hsec
  exact exists_bufferedCanonical_of_compact_positive ht
    (fun y => ancientKappa_scalar_pos F hF ht y) data hc hclower

theorem exists_bufferedCanonical_of_compact_ancientKappa_of_projectivePresentation
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation F.M) {t : ℝ} (ht : t ≤ 0) (x : F.M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ alpha : ℝ, 0 < alpha → ∀ H : ℝ,
      Nonempty (BufferedCanonical F.S Neck.ancientTimeInterval alpha C H x t) :=
  exists_bufferedCanonical_of_compact_ancientKappa_of_positiveComponent F hF
    (Neck.positiveComponentOfDiffeomorphProjective F.M pr (Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M ∞)) ht x

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end CompactAncientPositiveWitness

end
