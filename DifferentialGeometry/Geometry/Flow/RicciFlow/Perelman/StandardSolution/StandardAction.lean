module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.SegmentScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardParabolicConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardTerminalRay
public import DifferentialGeometry.Geometry.Metric.CurveScaling
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FixedDepthEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarGeodesic
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompleteLimit
public import DifferentialGeometry.Analysis.Integration.Integral.LogarithmicLowerBound
public import DifferentialGeometry.Geometry.Metric.CurveEnergy.IntegralComparison

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardScaledTerminalRay.E3 := EuclideanSpace ℝ (Fin 3)

private theorem exists_pointed_convergence_of_seq_eq
    (X Y : PointedRiemannianSeq (𝓡 3)) (h : X = Y)
    (L : PointedRiemannianManifold (𝓡 3)) (sigma : ℕ → ℕ)
    (F : Convergence.PointedRiemannianConvergenceMaps Y L sigma)
    (C : Convergence.PointedRiemannianConverges Y L sigma F)
    (hcanonical : ∀ n, C.metrics.domain n = CanonicalMetricCompactness.canonicalSourceData F n) :
    ∃ F' : Convergence.PointedRiemannianConvergenceMaps X L sigma,
      ∃ C' : Convergence.PointedRiemannianConverges X L sigma F',
        HEq F'.partialDiffeomorph F.partialDiffeomorph ∧
        ∀ n, C'.metrics.domain n = CanonicalMetricCompactness.canonicalSourceData F' n := by
  subst Y
  exact ⟨F, C, HEq.rfl, hcanonical⟩

theorem exists_standard_parabolic_isometric_segment_of_scalar_escape
    (B : ℝ) (hB : 0 < B)
    (S : ℕ → PartialStandardSolution) (time : ℕ → ℝ) (point y : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardScaledTerminalRay.E3)
    {rho : ℝ} (hrho : 0 < rho)
    (htime : ∀ i, time i ∈ (S i).domain ∧ 3 / 4 ≤ time i ∧ time i < 1)
    (hscalar : ∀ r : ℝ, 0 < r → r < rho → ∃ A : ℝ, ∀ᶠ i in atTop,
      ∀ z ∈ riemannianClosedBallOf ((S i).metric (time i)) (point i) r,
        metricScalarAt ((S i).metric (time i)) z ≤ A)
    (hdistance : Tendsto (fun i => (riemannianEDistOf ((S i).metric (time i))
      (point i) (y i)).toReal) atTop (𝓝 rho))
    (hblowup : Tendsto (fun i => metricScalarAt ((S i).metric (time i)) (y i)) atTop atTop) :
    let X := standardParabolicSequence B hB S time point htime
    let Z := X.atTime 0
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ L : PointedRiemannianManifold (𝓡 3), ∃ _ : PathConnectedSpace L.M,
      ∃ maps : Convergence.PointedRiemannianConvergenceMaps Z L sigma,
      ∃ C : Convergence.PointedRiemannianConverges Z L sigma maps,
        (∀ k, C.metrics.domain k = CanonicalMetricCompactness.canonicalSourceData maps k) ∧
        (∀ r : ℝ, 0 ≤ r → r < Real.sqrt B * rho →
          IsCompact (riemannianClosedBallOf L.metric L.basepoint r)) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x <
          ENNReal.ofReal (Real.sqrt B * rho)) ∧
        (∀ (x : L.M) (v w : TangentSpace (𝓡 3) x),
          0 ≤ metricRm04StandardAt L.metric x v w w v) ∧
        let _ : EMetricSpace L.M := L.emetricSpace
        let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
          (fun x z => riemannianEDistOf_ne_top L.metric x z)
        ∃ (gamma : ∀ n, ℝ → (Z.obj (sigma n)).M) (ell : ℕ → ℝ)
          (g : C(Ico 0 (Real.sqrt B * rho), L.M)),
          Tendsto ell atTop (𝓝 (Real.sqrt B * rho)) ∧
          (∀ n, 0 ≤ ell n ∧ gamma n 0 = (Z.obj (sigma n)).basepoint ∧
            gamma n (ell n) = y (sigma n) ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (gamma n) ∧
            ∀ s ∈ Icc 0 (ell n), ∀ t ∈ Icc 0 (ell n),
              riemannianEDistOf (Z.obj (sigma n)).metric (gamma n s) (gamma n t) =
                ENNReal.ofReal |s - t|) ∧
          Tendsto (fun n => metricScalarAt (Z.obj (sigma n)).metric (gamma n (ell n))) atTop atTop ∧
          Isometry g ∧ g ⟨0, le_rfl, mul_pos (Real.sqrt_pos.mpr hB) hrho⟩ = L.basepoint ∧
          (∀ t : Ico 0 (Real.sqrt B * rho), ∀ᶠ n in atTop, gamma n t ∈ maps.target n) ∧
          (∀ t : Ico 0 (Real.sqrt B * rho), Tendsto
            (fun n => (maps.partialDiffeomorph n).symm (gamma n t)) atTop (𝓝 (g t))) ∧
          (∀ t : Ico 0 (Real.sqrt B * rho), Tendsto
            (fun n => metricScalarAt (Z.obj (sigma n)).metric (gamma n t))
            atTop (𝓝 (metricScalarAt L.metric (g t)))) ∧
          Tendsto (fun t => metricScalarAt L.metric (g t))
            (comap (Subtype.val : Ico 0 (Real.sqrt B * rho) → ℝ)
              (𝓝 (Real.sqrt B * rho))) atTop ∧
          ∃ q : UniformSpace.Completion L.M,
            Tendsto (fun t => (g t : UniformSpace.Completion L.M))
              (comap (Subtype.val : Ico 0 (Real.sqrt B * rho) → ℝ)
                (𝓝 (Real.sqrt B * rho))) (𝓝 q) ∧
            (∀ t : Ico 0 (Real.sqrt B * rho),
              dist q (g t : UniformSpace.Completion L.M) = Real.sqrt B * rho - t) ∧
            q ∉ range (fun x : L.M => (x : UniformSpace.Completion L.M)) := by
  dsimp only
  let Z : PointedRiemannianSeq (𝓡 3) :=
    ⟨fun i => ((S i).pointedFlow.atTime (time i)).repoint (point i)⟩
  obtain ⟨f, hf, radius, hradius, hradiusconv, L, hL, maps, C, hcanonical,
    htargets, hradial, hmetrics, hcompact, hsec, phi, gamma, g, hphi, hg,
    hgbase, hgamma, hconv, hstay, hlimit, hscalarblow, hescape, hmissing, q, hq⟩ :=
    exists_standard_terminal_isometric_segment_of_scalar_escape S time point y
      (by norm_num : (0 : ℝ) < 3 / 4) hrho htime hscalar hdistance hblowup
  let _ : PathConnectedSpace L.M := hL
  let _ : EMetricSpace L.M := L.emetricSpace
  let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
    (fun x z => riemannianEDistOf_ne_top L.metric x z)
  let raw := (standardParabolicSequence B hB S time point htime).atTime 0
  have hraw : raw = Z.scaleMetric B hB := standardParabolicSequence_atTime_zero B hB S time point htime
  let LB := L.scaleMetric B hB
  let _ : PathConnectedSpace LB.M := hL
  let mapsB := (maps.compSubseq phi hphi).scaleMetric B hB
  let CB := (C.compSubseq phi hphi).scaleMetric B hB
  have hcanonical' (n : ℕ) : (C.metrics.compSubseq phi hphi).domain n =
      CanonicalMetricCompactness.canonicalSourceData (maps.compSubseq phi hphi) n := by
    change (C.metrics.domain (phi n)).compSubseq phi hphi n = _
    rw [hcanonical (phi n)]
    rfl
  have hcanonicalB (n : ℕ) : CB.metrics.domain n =
      CanonicalMetricCompactness.canonicalSourceData mapsB n :=
    (C.metrics.compSubseq phi hphi).scaleMetric_domain_eq_canonical hcanonical' B hB n
  obtain ⟨mapsR, CR, hmapR, hcanR⟩ := exists_pointed_convergence_of_seq_eq
    raw (Z.scaleMetric B hB) hraw LB (f ∘ phi) mapsB CB hcanonicalB
  have hmaps (n : ℕ) : mapsR.partialDiffeomorph n = mapsB.partialDiffeomorph n :=
    congrFun (eq_of_heq hmapR) n
  have hmet (n : ℕ) : (raw.obj n).metric = ((Z.scaleMetric B hB).obj n).metric := by
    change ((standardParabolicSequence B hB S time point htime).term n).S.metric 0 = _
    simp only [standardParabolicSequence_metric, zero_div, add_zero]
    rfl
  have hk := Real.sqrt_pos.mpr hB
  have hcompactB (r : ℝ) (hr : 0 ≤ r) (hrrho : r < Real.sqrt B * rho) :
      IsCompact (riemannianClosedBallOf LB.metric LB.basepoint r) := by
    have heq : r = Real.sqrt B * (r / Real.sqrt B) := (mul_div_cancel₀ r hk.ne').symm
    change IsCompact (riemannianClosedBallOf (scaleMetric B hB L.metric) L.basepoint r)
    rw [heq, riemannianClosedBallOf_scaleMetric]
    exact hcompact _ (div_nonneg hr hk.le) ((div_lt_iff₀ hk).mpr (by simpa [mul_comm] using hrrho))
  have hradialB (x : LB.M) : riemannianEDistOf LB.metric LB.basepoint x <
      ENNReal.ofReal (Real.sqrt B * rho) := by
    change L.M at x
    change riemannianEDistOf (scaleMetric B hB L.metric) L.basepoint x < _
    rw [edistOf_scale, ENNReal.ofReal_mul hk.le]
    simpa only [mul_comm] using ENNReal.mul_lt_mul_left
      (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top (hradial x)
  have hsecB (x : LB.M) (v w : TangentSpace (𝓡 3) x) :
      0 ≤ metricRm04StandardAt LB.metric x v w w v := by
    change L.M at x
    change TangentSpace (𝓡 3) x at v w
    change 0 ≤ metricRm04StandardAt (scaleMetric B hB L.metric) x v w w v
    rw [metricRmStandard_scale]
    exact mul_nonneg hB.le (hsec x v w)
  obtain ⟨gB, hgBdef, hgB, hgBbase, hblowB, qB, hqB⟩ :=
    L.exists_isometric_segment_scaleMetric hL B hB hrho g hg hgbase hscalarblow
  let gammaB : ℕ → ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardScaledTerminalRay.E3 := fun n t => gamma n (t / Real.sqrt B)
  let ell : ℕ → ℝ := fun n => (riemannianEDistOf ((S (f (phi n))).metric (time (f (phi n))))
    (point (f (phi n))) (y (f (phi n)))).toReal
  let ellB : ℕ → ℝ := fun n => Real.sqrt B * ell n
  have hell : Tendsto ell atTop (𝓝 rho) := hdistance.comp (hf.comp hphi).tendsto_atTop
  have hellB : Tendsto ellB atTop (𝓝 (Real.sqrt B * rho)) := tendsto_const_nhds.mul hell
  have hgammaB (n : ℕ) : 0 ≤ ellB n ∧ gammaB n 0 = (Z.obj ((f ∘ phi) n)).basepoint ∧
      gammaB n (ellB n) = y ((f ∘ phi) n) ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (gammaB n) ∧
      ∀ s ∈ Icc 0 (ellB n), ∀ t ∈ Icc 0 (ellB n),
        riemannianEDistOf ((Z.scaleMetric B hB).obj ((f ∘ phi) n)).metric
          (gammaB n s) (gammaB n t) = ENNReal.ofReal |s - t| := by
    obtain ⟨hsmooth, hzero, hend, hmin⟩ := Geometry.distance_parametrized_segment_scaleMetric
      ((S (f (phi n))).metric (time (f (phi n)))) B hB (gamma n)
      (hgamma n).2.2.1 (hgamma n).2.2.2
    exact ⟨mul_nonneg hk.le ENNReal.toReal_nonneg, hzero.trans (hgamma n).1,
      hend.trans (hgamma n).2.1, hsmooth, hmin⟩
  have hpointblow : Tendsto
      (fun n => metricScalarAt ((Z.scaleMetric B hB).obj ((f ∘ phi) n)).metric
        (gammaB n (ellB n))) atTop atTop := by
    have hh := (hblowup.comp (hf.comp hphi).tendsto_atTop).const_mul_atTop (inv_pos.mpr hB)
    refine hh.congr' (Filter.Eventually.of_forall fun n => ?_)
    symm
    change metricScalarAt (scaleMetric B hB ((S (f (phi n))).metric (time (f (phi n)))))
      (gammaB n (ellB n)) = B⁻¹ * metricScalarAt ((S (f (phi n))).metric (time (f (phi n))))
        (y (f (phi n)))
    rw [metricScalarAt_scaleMetric, (hgammaB n).2.2.1]
    rfl
  let d : Ico 0 (Real.sqrt B * rho) → Ico 0 rho := fun t =>
    ⟨t / Real.sqrt B, div_nonneg t.property.1 hk.le,
      (div_lt_iff₀ hk).mpr (by simpa [mul_comm] using t.property.2)⟩
  have hstayB (t : Ico 0 (Real.sqrt B * rho)) :
      ∀ᶠ n in atTop, gammaB n t ∈ mapsB.target n := hstay (d t)
  have hconvB (t : Ico 0 (Real.sqrt B * rho)) :
      Tendsto (fun n => (mapsB.partialDiffeomorph n).symm (gammaB n t)) atTop (𝓝 (gB t)) := by
    rw [hgBdef t]
    exact (hconv {d t} isCompact_singleton).tendsto_at (mem_singleton (d t))
  have hlimitB (t : Ico 0 (Real.sqrt B * rho)) : Tendsto
      (fun n => metricScalarAt ((Z.scaleMetric B hB).obj ((f ∘ phi) n)).metric (gammaB n t))
      atTop (𝓝 (metricScalarAt LB.metric (gB t))) :=
    Convergence.pointedScalar_tendsto_of_inverse_tendsto CB.metrics hcanonicalB
      (fun n => gammaB n t) (hstayB t) (hconvB t)
  have hstayR (t : Ico 0 (Real.sqrt B * rho)) :
      ∀ᶠ n in atTop, gammaB n t ∈ mapsR.target n := by
    filter_upwards [hstayB t] with n hn
    change gammaB n t ∈ (mapsR.partialDiffeomorph n).target
    rw [hmaps n]
    exact hn
  have hconvR (t : Ico 0 (Real.sqrt B * rho)) :
      Tendsto (fun n => (mapsR.partialDiffeomorph n).symm (gammaB n t)) atTop (𝓝 (gB t)) := by
    refine (hconvB t).congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [hmaps]
    rfl
  refine ⟨f ∘ phi, hf.comp hphi, LB, hL, mapsR, CR, hcanR, hcompactB, hradialB, hsecB,
    gammaB, ellB, gB, hellB, ?_, ?_, hgB, hgBbase, hstayR, hconvR, ?_,
    hblowB, qB, hqB⟩
  · intro n
    refine ⟨(hgammaB n).1, (hgammaB n).2.1, (hgammaB n).2.2.1, (hgammaB n).2.2.2.1, ?_⟩
    intro s hs t ht
    change riemannianEDistOf (raw.obj ((f ∘ phi) n)).metric (gammaB n s) (gammaB n t) = _
    rw [hmet]
    exact (hgammaB n).2.2.2.2 s hs t ht
  · refine hpointblow.congr' (Filter.Eventually.of_forall fun n => ?_)
    symm
    change metricScalarAt (raw.obj ((f ∘ phi) n)).metric _ = _
    rw [hmet]
    rfl
  · intro t
    refine (hlimitB t).congr' (Filter.Eventually.of_forall fun n => ?_)
    symm
    change metricScalarAt (raw.obj ((f ∘ phi) n)).metric _ = _
    rw [hmet]
    rfl

end DifferentialGeometry.RicciFlow

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardBoundedDistance.E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_standard_scalar_level_radius_escape_of_not_bounded
    {tau A B D : ℝ} (htau : 0 < tau) (hAB : A ≤ B) (hD : 0 ≤ D)
    (hnot : ¬ ∃ C : ℝ, ∀ (S : PartialStandardSolution) (t : ℝ),
      t ∈ S.domain → tau ≤ t → t < 1 → ∀ p y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardBoundedDistance.E3,
        metricScalarAt (S.metric t) p ≤ A →
        riemannianEDistOf (S.metric t) p y ≤ ENNReal.ofReal D →
        metricScalarAt (S.metric t) y ≤ C) :
    ∃ (S : ℕ → PartialStandardSolution) (time : ℕ → ℝ) (q y : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardBoundedDistance.E3) (rho : ℝ),
      0 < rho ∧
      (∀ i, time i ∈ (S i).domain ∧ tau ≤ time i ∧ time i < 1) ∧
      (∀ i, metricScalarAt ((S i).metric (time i)) (q i) = B) ∧
      (∀ r : ℝ, 0 < r → r < rho → ∃ C : ℝ,
        ∀ᶠ i in atTop, ∀ z ∈ riemannianClosedBallOf ((S i).metric (time i)) (q i) r,
          metricScalarAt ((S i).metric (time i)) z ≤ C) ∧
      Tendsto (fun i => (riemannianEDistOf ((S i).metric (time i)) (q i) (y i)).toReal)
        atTop (𝓝 rho) ∧
      Tendsto (fun i => metricScalarAt ((S i).metric (time i)) (y i)) atTop atTop := by
  classical
  have hchoose (i : ℕ) : ∃ (S : PartialStandardSolution) (t : ℝ) (p y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardBoundedDistance.E3),
      t ∈ S.domain ∧ tau ≤ t ∧ t < 1 ∧ metricScalarAt (S.metric t) p ≤ A ∧
        riemannianEDistOf (S.metric t) p y ≤ ENNReal.ofReal D ∧
        (i : ℝ) < metricScalarAt (S.metric t) y := by
    by_contra hn
    push Not at hn
    apply hnot
    refine ⟨i, ?_⟩
    intro S t ht htaut ht1 p y hbase hdist
    exact hn S t p y ht htaut ht1 hbase hdist
  choose S time point target htime hlate htime1 hbase hdist hhigh using hchoose
  have hblow : Tendsto (fun i => metricScalarAt ((S i).metric (time i)) (target i))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun i => (hhigh i).le)
    exact tendsto_natCast_atTop_atTop
  have hdistReal (i : ℕ) :
      (riemannianEDistOf ((S i).metric (time i)) (point i) (target i)).toReal ≤ D := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist i)
    simpa only [ENNReal.toReal_ofReal hD] using h
  obtain ⟨ind, q, y, rho, hind, hrho, hq, hinner, hdisty, hblowy⟩ :=
    exists_standard_scalar_level_radius_escape S time point target htau hAB hD
      (fun i => ⟨htime i, hlate i, htime1 i⟩) hbase hdistReal hblow
  exact ⟨S ∘ ind, time ∘ ind, q, y, rho, hrho,
    fun i => ⟨htime (ind i), hlate (ind i), htime1 (ind i)⟩,
    hq, hinner, hdisty, hblowy⟩

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_standard_scalar_bound_at_bounded_distance (A D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ (S : PartialStandardSolution) (t : ℝ),
      t ∈ S.domain → 3 / 4 ≤ t → t < 1 → ∀ p y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardBoundedDistance.E3,
        metricScalarAt (S.metric t) p ≤ A →
        riemannianEDistOf (S.metric t) p y ≤ ENNReal.ofReal D →
        metricScalarAt (S.metric t) y ≤ C := by
  classical
  let kappa := standardModelKappa
  have hkappa : 0 < kappa := standardModelKappa_pos
  obtain ⟨epsStar, hepsStar, hexclude⟩ :=
    finite_ray_exclusion_of_minimizing_segment_convergence hkappa
  let eps := min (epsStar / 2) (1 / 2)
  have heps : 0 < eps := lt_min (half_pos hepsStar) (by norm_num)
  have heps1 : eps < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hepsStar' : eps ≤ epsStar := (min_le_left _ _).trans (by linarith)
  obtain ⟨B0, hB0, hnormalize⟩ := exists_standard_parabolic_sequence_model_threshold heps heps1
  let B := max B0 A
  have hB0B : B0 ≤ B := le_max_left _ _
  have hAB : A ≤ B := le_max_right _ _
  by_contra hnot
  obtain ⟨S, time, point, y, rho, hrho, htime, hpoint, hinner, hdist, hblow⟩ :=
    exists_standard_scalar_level_radius_escape_of_not_bounded
      (by norm_num : (0 : ℝ) < 3 / 4) hAB hD hnot
  obtain ⟨hB, hcarrier, hregular, hconnected, hcomplete, hsource, _, hnc, hpinch,
    orientation, hgood⟩ := hnormalize B hB0B S time point htime hpoint
  let X := standardParabolicSequence B hB S time point htime
  obtain ⟨f, hf, L, hL, maps, C, hcanonical, hcompact, hradial, hsec, hrest⟩ :=
    exists_standard_parabolic_isometric_segment_of_scalar_escape B hB S time point y
      hrho htime hinner hdist hblow
  let _ : PathConnectedSpace L.M := hL
  let _ : EMetricSpace L.M := L.emetricSpace
  let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
    (fun x y => riemannianEDistOf_ne_top L.metric x y)
  obtain ⟨gamma, ell, g, hell, hgamma, hendpoint, hg, _, _, hconv, _, hscalar,
    q, hq, _, _⟩ := hrest
  have hdepth : 0 < B / 4 := div_pos hB (by norm_num)
  have hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction (fun _ : ℝ => 1) :=
    DifferentialGeometry.Analysis.AdmissiblePinchingFunction.const zero_lt_one
  apply hexclude eps heps hepsStar' (Real.sqrt 1250) (by positivity) (fun _ => 1)
    hPhi X (fun _ => B / 4) (fun _ => B) (B / 4) B hdepth hB
    (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ hconnected orientation hcomplete hsource
    (fun i => by
      change ParabolicallyKappaNoncollapsedBelowScale _ _
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * standardModelKappa) _
      rw [modelNoncollapseFactor_mul_standardModelKappa]
      exact parabolicallyKappaNoncollapsedBelowScale_of_spatially (hnc i))
    hpinch hgood f L maps C.metrics hcanonical hL (Real.sqrt B * rho)
    (mul_pos (Real.sqrt_pos.mpr hB) hrho) ell hell hcompact gamma
    (fun n => (hgamma n).2.1) (fun n => (hgamma n).2.2.2.2) hsec g hg hconv
    hendpoint hscalar q hq
  · intro i
    rw [hcarrier i]
    congr 2
    ring
  · intro i
    rw [hregular i]
    congr 2
    ring

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardTerminalBlowup.E3 := EuclideanSpace ℝ (Fin 3)

theorem StandardSolution.terminalRegularRegion_eq_bot (S : StandardSolution) :
    DifferentialGeometry.Geometry.Metric.terminalRegularRegion S.val.metric 0 1 = ⊥ := by
  apply bot_unique
  intro p hp
  obtain ⟨U, hpU, a, ha, K, _hK, hbound⟩ := hp
  let time : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 4)
  have htime (n : ℕ) : time n ∈ Ico (0 : ℝ) 1 := by
    have hd : 0 < (n : ℝ) + 4 := by positivity
    have hdiv : 1 / ((n : ℝ) + 4) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [time]; linarith, by dsimp [time]; exact sub_lt_self _ (div_pos zero_lt_one hd)⟩
  have hlate (n : ℕ) : 3 / 4 ≤ time n := by
    have hd : 0 < (n : ℝ) + 4 := by positivity
    have hdiv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := (div_le_iff₀ hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [time]
    linarith
  have hlim : Tendsto time atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 4)
        tendsto_natCast_atTop_atTop
    have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hdom (n : ℕ) : time n ∈ S.val.domain := by
    apply (mem_lifetimeInterval_carrier S.val.lifetime S.val.lifetime_pos _).mpr
    rw [S.lifetime_eq_one]
    exact ⟨(htime n).1, ENNReal.ofReal_lt_one.mpr (htime n).2⟩
  have hbase : ∀ᶠ n in atTop, metricScalarAt (S.val.metric (time n)) p ≤ 9 * K := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds ha.2)] with n hn
    have hrm := hbound p hpU (time n) ⟨hn.le, (htime n).2⟩
    have hsc := scalar_abs_le_rm (S.val.metric (time n)) p
    change |metricScalarAt (S.val.metric (time n)) p| ≤
      (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardTerminalBlowup.E3 : ℝ) ^ 2 * _ at hsc
    norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hsc
    exact (le_abs_self _).trans (hsc.trans (mul_le_mul_of_nonneg_left hrm (by norm_num)))
  have hballs : ∀ r : ℝ, 0 < r → ∃ A : ℝ, ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (S.val.metric (time n)) p r,
        metricScalarAt (S.val.metric (time n)) y ≤ A := by
    intro r hr
    obtain ⟨A, hb⟩ := exists_standard_scalar_bound_at_bounded_distance (9 * K) r hr.le
    refine ⟨A, hbase.mono fun n hn y hy => hb S.val (time n) (hdom n) (hlate n)
      (htime n).2 p y hn hy⟩
  obtain ⟨P, hcanonical, _hconn, _hpre, _hconnected, _hnested, A, hA⟩ :=
    exists_standard_complete_terminal_limit_of_bounded_scalar_on_balls
      (fun _ => S.val) time (fun _ => p) (by norm_num : (0 : ℝ) < 3 / 4)
      (fun n => ⟨hdom n, hlate n, (htime n).2⟩) hballs
  exact S.not_exists_complete_bounded_terminal_limit time p htime hlim ⟨P, hcanonical, A, hA⟩

theorem exists_standard_scalar_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : StandardSolution) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.StandardTerminalBlowup.E3),
      ∀ t ∈ Ico (0 : ℝ) 1, c / (1 - t) ≤ metricScalarAt (S.val.metric t) x := by
  obtain ⟨c, hc, hb⟩ := exists_standard_scalar_lower_bound_at_nonregular_point
  refine ⟨c, hc, fun S x t ht => hb S.val S.one_le_lifetime x ?_ t ht⟩
  rw [S.terminalRegularRegion_eq_bot]
  simp

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.CurveEnergy
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3 := EuclideanSpace ℝ (Fin 3)

theorem standard_unweighted_action_ge_log :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : StandardSolution) (gamma : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3),
      ∀ theta ∈ Ico (0 : ℝ) 1,
        ENNReal.ofReal (c * Real.log ((1 - theta)⁻¹)) ≤
          ∫⁻ t in Ioc (0 : ℝ) theta, ENNReal.ofReal
            (metricScalarAt (S.val.metric t) (gamma t) +
              (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) := by
  obtain ⟨c, hc, hscalar⟩ := exists_standard_scalar_lower_bound
  refine ⟨c, hc, ?_⟩
  intro S gamma theta htheta
  rw [show (1 - theta)⁻¹ = ((1 : ℝ) - 0) / (1 - theta) by simp]
  apply DifferentialGeometry.Analysis.ofReal_mul_log_le_lintegral_of_reciprocal_lower_bound
    hc.le htheta.1 htheta.2
  intro t ht
  exact (hscalar S (gamma t) t ⟨ht.1.le, ht.2.trans_lt htheta.2⟩).trans
    (le_add_of_nonneg_right (DifferentialGeometry.metric_inner_self_nonneg _ _ _))

theorem exists_standard_full_duration_action_lower_bound (Lambda : ℝ) (hLambda : 0 < Lambda) :
    ∃ theta : ℝ, theta ∈ Ioo (0 : ℝ) 1 ∧ ∀ (S : StandardSolution) (gamma : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3),
      ENNReal.ofReal Lambda <
        ∫⁻ t in Ioc (0 : ℝ) theta, ENNReal.ofReal
          (metricScalarAt (S.val.metric t) (gamma t) +
            (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) := by
  obtain ⟨c, hc, hbound⟩ := standard_unweighted_action_ge_log
  obtain ⟨theta, htheta, hlarge⟩ :=
    DifferentialGeometry.Analysis.exists_logarithmic_integral_lower_bound hc Lambda
  refine ⟨theta, htheta, fun S gamma => ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hLambda.le).mpr hlarge |>.trans_le
    (hbound S gamma theta ⟨htheta.1.le, htheta.2⟩)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_standard_action_lower_bound_of_endpoint_separation
    {theta : ℝ} (htheta : theta ∈ Ioo (0 : ℝ) 1) (Lambda : ℝ) (hLambda : 0 < Lambda) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : StandardSolution) (gamma : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3) (tau : ℝ),
      0 < tau → tau ≤ theta → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 tau) →
      ENNReal.ofReal r ≤ riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric (gamma 0) (gamma tau) →
      ENNReal.ofReal Lambda <
        ∫⁻ t in Ioc (0 : ℝ) tau, ENNReal.ofReal
          (metricScalarAt (S.val.metric t) (gamma t) +
            (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) := by
  obtain ⟨hlife, K, hK, hcurv⟩ := uniformStandardLifetime_slab theta htheta.1.le
    (by rw [uniformStandardLifetime_eq_one]; exact ENNReal.ofReal_lt_one.mpr htheta.2)
  obtain ⟨C, hC, _, _, _, _, hmetric⟩ := standard_metric_bounds_on_shorter_windows theta K htheta.1.le hK
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let r := Real.sqrt (C * (Lambda + 1))
  have hrad : 0 < C * (Lambda + 1) := mul_pos hCpos (by linarith)
  have hr : 0 < r := Real.sqrt_pos.mpr hrad
  refine ⟨r, hr, ?_⟩
  intro S gamma tau htau hle hgamma hsep
  obtain ⟨c, hc, hscalar⟩ := exists_standard_scalar_lower_bound
  have hlow := ofReal_mul_sq_div_le_lintegral_of_inner_le_of_endpoint_separation
    DifferentialGeometry.Geometry.Neck.metric htau (inv_nonneg.mpr hCpos.le) hr.le hgamma
    (fun t => metricScalarAt (S.val.metric t) (gamma t) +
      (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) ?_ hsep
  · rw [sub_zero] at hlow
    have hr2 : r ^ 2 = C * (Lambda + 1) := Real.sq_sqrt hrad.le
    have heq : C⁻¹ * r ^ 2 = Lambda + 1 := by rw [hr2]; field_simp
    rw [heq] at hlow
    have hstrict : Lambda < (Lambda + 1) / tau := by
      apply (lt_div_iff₀ htau).mpr
      have hh := mul_le_mul_of_nonneg_left (hle.trans htheta.2.le) hLambda.le
      nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hLambda.le).mpr hstrict |>.trans_le hlow
  intro t ht
  have htTheta : t ∈ Icc 0 theta := ⟨ht.1.le, ht.2.trans hle⟩
  have hmet := ((hmetric S.val theta htheta.1.le le_rfl (hlife S) (hcurv S)).1
    t htTheta).2 (gamma t) (mem_univ _) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)
  have hsc := hscalar S (gamma t) t ⟨ht.1.le, htTheta.2.trans_lt htheta.2⟩
  have hnonneg : 0 ≤ metricScalarAt (S.val.metric t) (gamma t) :=
    (div_nonneg hc.le (by linarith [htTheta.2, htheta.2])).trans hsc
  exact hmet.1.trans (le_add_of_nonneg_left hnonneg)

theorem exists_standard_unweighted_action_lower_bound
    (Lambda : ℝ) (hLambda : 0 < Lambda) :
    ∃ theta r : ℝ, theta ∈ Ioo (0 : ℝ) 1 ∧ 0 < r ∧
      ∀ (S : StandardSolution) (gamma : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3) (tau : ℝ),
        0 < tau → tau ≤ theta → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 tau) →
        (tau = theta ∨
          ENNReal.ofReal r ≤ riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric (gamma 0) (gamma tau)) →
        ENNReal.ofReal Lambda <
          ∫⁻ t in Ioc (0 : ℝ) tau, ENNReal.ofReal
            (metricScalarAt (S.val.metric t) (gamma t) +
              (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) := by
  obtain ⟨theta, htheta, hlong⟩ := exists_standard_full_duration_action_lower_bound Lambda hLambda
  obtain ⟨r, hr, hfar⟩ := exists_standard_action_lower_bound_of_endpoint_separation htheta Lambda hLambda
  refine ⟨theta, r, htheta, hr, ?_⟩
  intro S gamma tau htau hle hgamma halt
  rcases halt with rfl | hfarther
  · exact hlong S gamma
  · exact hfar S gamma tau htau hle hgamma hfarther

theorem exists_standard_unweighted_action_lower_bound_of_ball_exit
    (Lambda : ℝ) (hLambda : 0 < Lambda) :
    ∃ theta r : ℝ, theta ∈ Ioo (0 : ℝ) 1 ∧ 0 < r ∧
      ∀ (S : StandardSolution) (gamma : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction.E3) (tau : ℝ),
        0 < tau → tau ≤ theta → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 tau) →
        riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 (gamma 0) ≤ ENNReal.ofReal r →
        (tau = theta ∨
          ENNReal.ofReal (2 * r) ≤ riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 (gamma tau)) →
        ENNReal.ofReal Lambda <
          ∫⁻ t in Ioc (0 : ℝ) tau, ENNReal.ofReal
            (metricScalarAt (S.val.metric t) (gamma t) +
              (S.val.metric t).inner (gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity gamma t)) := by
  obtain ⟨theta, r, htheta, hr, hbound⟩ := exists_standard_unweighted_action_lower_bound Lambda hLambda
  refine ⟨theta, r, htheta, hr, ?_⟩
  intro S gamma tau htau hle hgamma hstart halt
  apply hbound S gamma tau htau hle hgamma
  rcases halt with hlong | hfar
  · exact Or.inl hlong
  · right
    apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    calc
      ENNReal.ofReal r + ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr.le hr.le]
        congr 1
        ring
      _ ≤ riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 (gamma tau) := hfar
      _ ≤ riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 (gamma 0) +
          riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric (gamma 0) (gamma tau) :=
        riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal r + riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric (gamma 0) (gamma tau) :=
        add_le_add hstart le_rfl

end DifferentialGeometry.RicciFlow

end
