module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.GaussianTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostTwoPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

@[expose] public section

noncomputable section

section AncientFractionalDensityBound

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientFractionalDensityBound.tailTopology : TopologicalSpace F.M := F.topology
local instance AncientFractionalDensityBound.tailCharted : ChartedSpace H F.M := F.charted
local instance AncientFractionalDensityBound.tailSmooth : IsManifold I ∞ F.M := F.smooth
local instance AncientFractionalDensityBound.tailT2 : T2Space F.M := F.t2
local instance AncientFractionalDensityBound.tailSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance tailMeasurable : MeasurableSpace F.M := borel F.M
private local instance tailBorel : BorelSpace F.M := ⟨rfl⟩

theorem ancient_lintegral_exp_neg_mul_redLength_le
    {kappa η B : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hη : 0 < η) (p q : F.M)
    (hq : redLength F.S 0 p q 1 ≤ B) :
      (∫⁻ x : F.M, ENNReal.ofReal
        (Real.exp (-η * redLength F.S 0 p x 1))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-1))) ≤
      ENNReal.ofReal (Real.exp (η * (1 + B))) *
        (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
          gaussianTail (Module.finrank ℝ E)
            (η / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) 0) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by norm_num : 0 < 4) (F.S.base.rm04 t x) hx⟩
  let g := F.S.base.metric (-1)
  have htime : (-1 : ℝ) ∈ ancientTimeInterval.carrier := by
    change (-1 : ℝ) ≤ 0
    norm_num
  have hcomplete : RiemannianMetricComplete (I := I) g := ⟨hF.complete (-1) htime⟩
  have hRic : RicciBoundedBelow (I := I) g 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.base.metric (-1)) x).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-1) htime x n c a b
  have hdecay : 0 < η / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2) :=
    div_pos hη (by positivity)
  have hlower : ∀ x : F.M,
      (η / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
          (riemannianEDistOf (I := I) g q x).toReal ^ 2 - η * (1 + B) ≤
        η * redLength F.S 0 p x 1 := by
    intro x
    have htwo := ancient_reducedCost_two_point_between F hF p q x (by norm_num : (0 : ℝ) < 1)
    have hbase :
        (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
            (riemannianEDistOf (I := I) (F.S.base.metric (-1)) q x).toReal ^ 2 -
          (1 + B) ≤ redLength F.S 0 p x 1 := by
      change _ - 1 - redLength F.S 0 p q 1 ≤ redLength F.S 0 p x 1 at htwo
      simp only [div_one] at htwo
      linarith
    calc
      _ = η * ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
          (riemannianEDistOf (I := I) (F.S.base.metric (-1)) q x).toReal ^ 2 -
          (1 + B)) := by dsimp only [g]; ring
      _ ≤ η * redLength F.S 0 p x 1 := mul_le_mul_of_nonneg_left hbase hη.le
  have hgauss := lintegral_exp_neg_le_gaussianTail_of_quadratic_lower_bound
    g hcomplete hRic q hdecay (by positivity : 0 ≤ (1 : ℝ)) hlower 0
  simpa only [g, neg_mul, Nat.cast_zero, ENNReal.toReal_nonneg, one_mul, Set.ofPred_true,
    Measure.restrict_univ] using hgauss

omit F in
theorem exists_uniform_ancient_lintegral_exp_neg_mul_redLength_bound
    {η B : ℝ} (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval),
        ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
        ∀ p q : F.M, redLength F.S 0 p q 1 ≤ B →
          (∫⁻ x : F.M, ENNReal.ofReal
            (Real.exp (-η * redLength F.S 0 p x 1))
            ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-1))) ≤ C := by
  let decay : ℝ := η / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)
  have hdecay : 0 < decay := by dsimp only [decay]; positivity
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (η * (1 + B))) *
    (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
      gaussianTail (Module.finrank ℝ E) decay 0)
  have hseries : gaussianTail (Module.finrank ℝ E) decay 0 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    simpa only [gaussianTail, Nat.add_zero] using
      (summable_gaussianShell (Module.finrank ℝ E) hdecay).tsum_ofReal_ne_top
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (measure_lt_top volume.toSphere univ) ENNReal.ofReal_lt_top)
      hseries)
  refine ⟨C, hC, ?_⟩
  intro F kappa hF p q hq
  let _ : TopologicalSpace F.M := F.topology
  let _ : ChartedSpace H F.M := F.charted
  let _ : IsManifold I ∞ F.M := F.smooth
  let _ : T2Space F.M := F.t2
  let _ : SigmaCompactSpace F.M := F.sigmaCompact
  let _ : MeasurableSpace F.M := borel F.M
  let _ : BorelSpace F.M := ⟨rfl⟩
  exact ancient_lintegral_exp_neg_mul_redLength_le F hF hη p q hq

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientFractionalDensityBound

section PoleEndpointFractionalDensityBound

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval}
  (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance PoleEndpointFractionalDensityBound.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointFractionalDensityBound.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointFractionalDensityBound.instIsManifoldRealSomeENatTopM : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointFractionalDensityBound.instT2SpaceM : T2Space F.M := F.t2
local instance PoleEndpointFractionalDensityBound.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

variable [I.Boundaryless]

theorem exists_poleEndpoint_lintegral_exp_neg_redLength_quarter_bound
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (p : F.M) {kappa A : ℝ} :
    let U := poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
    let Y := poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
    (∀ i, IsAncientKappaSolution kappa (U.term i)) →
    (∀ i, redLength (U.term i).S 0 p (q i) 1 ≤ A) →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ i,
      (∫⁻ x : F.M, ENNReal.ofReal (Real.exp (-redLength (U.term i).S 0 p x 1 / 4))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.base.metric 0)) ≤ C := by
  dsimp only
  intro hAncient hbase
  obtain ⟨C, hC, hbound⟩ := exists_uniform_ancient_lintegral_exp_neg_mul_redLength_bound
    (I := I) (η := 1 / 4) (B := A) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro i
  have hmetric := poleEndpointRescaledFlowSeq_metric_eq_shift
    F hcar hreg b hbmem tau q hsigma i 0
  rw [zero_sub] at hmetric
  rw [hmetric]
  have h := hbound
    ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i)
    (hAncient i) p (q i) (hbase i)
  have hexponent (z : ℝ) : -z / 4 = -(1 / 4 : ℝ) * z := by ring
  simp only [hexponent]
  with_unfolding_all exact h

omit [I.Boundaryless] in
theorem poleEndpointRescaledFlowSeq_volume_zero
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) :
    @riemannianVolumeMeasure E _ _ _ H _ I F.M
        F.topology F.charted F.smooth F.t2 F.sigmaCompact
        (((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric 0) =
      ENNReal.ofReal (Real.sqrt ((tau i + b)⁻¹)) ^ Module.finrank ℝ E •
        @riemannianVolumeMeasure E _ _ _ H _ I F.M
        F.topology F.charted F.smooth F.t2 F.sigmaCompact (F.S.base.metric (-tau i)) := by
  rw [poleEndpointRescaledFlowSeq_metric_zero]
  exact volume_scaleMetric (tau i + b)⁻¹ (inv_pos.mpr (hsigma i)) (F.S.base.metric (-tau i))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end PoleEndpointFractionalDensityBound
