module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMetricOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff
public import DifferentialGeometry.Geometry.Operator.Gradient.ChartPairing
public import DifferentialGeometry.Geometry.Operator.Gradient.SqrtLipschitz

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologyPoleEndpointSqrtLipschitz : TopologicalSpace F.M := F.topology
local instance instChartedPoleEndpointSqrtLipschitz : ChartedSpace H F.M := F.charted
local instance instSmoothPoleEndpointSqrtLipschitz : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.sqrt_redLength_limit_sub_le_distance
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {s : ℝ} (hs : 1 ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (x y : P.M) :
    Real.sqrt (ell y) ≤ Real.sqrt (ell x) + Real.sqrt 3 / (2 * Real.sqrt s) *
      (riemannianEDistOf (co.gInf (1 - s)) x y).toReal := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := (hancient 0).notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric t) z (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 t z) hz⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht : 1 - s ≤ 0 := sub_nonpos.mpr hs
  let Q : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I) :=
    { P with metric := co.gInf (1 - s) }
  let Psi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ((Y).atTime (1 - s)) Q (phi ∘ co.φ) :=
    (Phi.compSubseq co.φ co.strictMono).atTimeWithMetric (1 - s) (co.gInf (1 - s))
  obtain ⟨C, _hcanonical, hreference⟩ := co.exists_canonicalMetricConvergenceData Phi ht
  let d := (riemannianEDistOf Q.metric x y).toReal
  have hfinite : riemannianEDistOf Q.metric x y ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top Q.metric x y
  have hxBall : x ∈ riemannianClosedBallOf Q.metric x d := by
    change riemannianEDistOf Q.metric x x ≤ ENNReal.ofReal d
    rw [riemannianEDistOf_self]
    exact bot_le
  have hyBall : y ∈ riemannianClosedBallOf Q.metric x d := by
    change riemannianEDistOf Q.metric x y ≤ ENNReal.ofReal d
    rw [ENNReal.ofReal_toReal hfinite]
  let A := Real.sqrt 3 / (2 * Real.sqrt s)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbound (L : ℝ) (hL : 1 < L) :
      Real.sqrt (ell y) - Real.sqrt (ell x) ≤ A * d * L := by
    have hmaps := Psi.eventually_edist_map_le_on_closed_ball C hreference hcomplete x
      (ENNReal.toReal_nonneg : 0 ≤ d) hL
    apply le_of_tendsto ((hconv y).sqrt.sub (hconv x).sqrt)
    filter_upwards [hrho.eventually hmaps] with k hk
    let i := phi (co.φ (rho k))
    let _ : ConnectedSpace ((U).term i).M := (hancient i).connected
    have hlip := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
      ((U).term i) (hancient i) p (Phi.map (co.φ (rho k)) x)
      (Phi.map (co.φ (rho k)) y) hs0
      (continuous_redLength_of_ancient ((U).term i) (hancient i) p hs0)
      (fun z => exists_lRegularized_minimizer_of_ancient ((U).term i) (hancient i) p z hs0)
    have hdist := hk.2 x hxBall y hyBall
    change riemannianEDistOf (((Y).term i).S.metric (1 - s))
      (Phi.map (co.φ (rho k)) x) (Phi.map (co.φ (rho k)) y) ≤
        ENNReal.ofReal L * riemannianEDistOf Q.metric x y at hdist
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift,
      show (1 - s) - 1 = -s by ring] at hdist
    have hsourceFinite := DifferentialGeometry.riemannianEDistOf_ne_top
      (((U).term i).S.metric (-s))
      (Phi.map (co.φ (rho k)) x) (Phi.map (co.φ (rho k)) y)
    have hreal := (ENNReal.toReal_le_toReal hsourceFinite (by finiteness)).2 hdist
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_lt_one.trans hL).le] at hreal
    calc
      _ ≤ A * (riemannianEDistOf (((U).term i).S.metric (-s))
          (Phi.map (co.φ (rho k)) x) (Phi.map (co.φ (rho k)) y)).toReal := by
        exact (sub_le_iff_le_add').2 hlip
      _ ≤ A * (L * d) := mul_le_mul_of_nonneg_left hreal hA
      _ = A * d * L := by rw [mul_comm L d, ← mul_assoc]
  have hlim : Tendsto (fun L : ℝ => A * d * L) (𝓝[>] (1 : ℝ)) (𝓝 (A * d)) := by
    have hid : Tendsto (fun L : ℝ => L) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_one] using
      (tendsto_const_nhds.mul hid :
        Tendsto (fun L : ℝ => A * d * L) (𝓝[>] (1 : ℝ)) (𝓝 (A * d * 1)))
  have hLgt : ∀ᶠ L : ℝ in 𝓝[>] (1 : ℝ), 1 < L := self_mem_nhdsWithin
  have hfinal := ge_of_tendsto hlim (hLgt.mono fun L hL => hbound L hL)
  change Real.sqrt (ell y) ≤ Real.sqrt (ell x) + A * d
  exact (sub_le_iff_le_add').1 hfinal

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologicalSpacePoleEndpointGradientBound : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointGradientBound : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointGradientBound : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.redLength_limit_gradient_norm_le
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {s : ℝ} (hs : 1 ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (x : P.M) :
    Real.sqrt ((co.gInf (1 - s)).inner x
      (gradientFun (co.gInf (1 - s)) ell x) (gradientFun (co.gInf (1 - s)) ell x)) ≤
      Real.sqrt 3 / Real.sqrt s * Real.sqrt (ell x) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hnonneg (y : P.M) : 0 ≤ ell y := by
    apply ge_of_tendsto (hconv y)
    apply Eventually.of_forall
    intro k
    let i := phi (co.φ (rho k))
    obtain ⟨C, hC⟩ := (hancient i).globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg ((U).term i).S 0 hs0.le
    intro r hr z
    simpa only [zero_sub] using (hC (-r) (by
      rw [Neck.ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hr.1) z).1
  let L : ℝ≥0 := ⟨Real.sqrt 3 / (2 * Real.sqrt s), by positivity⟩
  have hlip : ∀ y z, edist (Real.sqrt (ell y)) (Real.sqrt (ell z)) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (co.gInf (1 - s)) y z := by
    intro y z
    have hyz := co.sqrt_redLength_limit_sub_le_distance F hcar hreg b hbmem tau q hsigma
      Phi kappa hancient p hs rho hrho ell hconv hcomplete y z
    have hzy := co.sqrt_redLength_limit_sub_le_distance F hcar hreg b hbmem tau q hsigma
      Phi kappa hancient p hs rho hrho ell hconv hcomplete z y
    rw [riemannianEDistOf_comm (co.gInf (1 - s)) z y] at hzy
    have hdist : |Real.sqrt (ell y) - Real.sqrt (ell z)| ≤
        (L : ℝ) * (riemannianEDistOf (co.gInf (1 - s)) y z).toReal := by
      change |Real.sqrt (ell y) - Real.sqrt (ell z)| ≤
        Real.sqrt 3 / (2 * Real.sqrt s) * _
      exact abs_le.mpr ⟨by linarith only [hyz], by linarith only [hzy]⟩
    rw [edist_dist, Real.dist_eq]
    have he := ENNReal.ofReal_le_ofReal hdist
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal (DifferentialGeometry.riemannianEDistOf_ne_top
        (co.gInf (1 - s)) y z)] at he
    exact he
  have hgrad := gradient_norm_le_of_sqrt_lipschitz (co.gInf (1 - s)) hnonneg hlip x
  have hcoef : 2 * (L : ℝ) = Real.sqrt 3 / Real.sqrt s := by
    change 2 * (Real.sqrt 3 / (2 * Real.sqrt s)) = Real.sqrt 3 / Real.sqrt s
    ring
  rwa [hcoef] at hgrad

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointRadialCutoffFlux.instTopologicalSpace : TopologicalSpace F.M := F.topology
local instance PoleEndpointRadialCutoffFlux.instChartedSpace : ChartedSpace H F.M := F.charted
local instance PoleEndpointRadialCutoffFlux.instIsManifold : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.abs_inner_redLength_limit_gradient_radialDistanceCutoff_le
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z : P.M) {r : ℝ} (hr : 0 < r) (x : P.M) :
    |(co.gInf (1 - s)).inner x
        (gradientFun (co.gInf (1 - s)) ell x)
        (gradientFun (co.gInf (1 - s))
          (radialDistanceCutoff (co.gInf (1 - a)) z r) x)| ≤
      (Real.sqrt 3 / Real.sqrt a / r) * Real.sqrt (ell x) := by
  have hg := co.redLength_limit_gradient_norm_le F hcar hreg b hbmem tau q hsigma
    Phi kappa hancient p (ha.trans has) rho hrho ell hconv hcomplete x
  have hc := gradient_radialDistanceCutoff_norm_le_of_metric_le
    (co.gInf (1 - a)) (co.gInf (1 - s))
    (co.metric_inner_le_at_reflected_times F hcar hreg b hbmem tau q hsigma
      Phi kappa hancient ha has) z hr x
  have hinner := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    (co.gInf (1 - s)) x
    (gradientFun (co.gInf (1 - s)) ell x)
    (gradientFun (co.gInf (1 - s)) (radialDistanceCutoff (co.gInf (1 - a)) z r) x)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hcoef : Real.sqrt 3 / Real.sqrt s ≤ Real.sqrt 3 / Real.sqrt a :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (Real.sqrt_pos.mpr ha0)
      (Real.sqrt_le_sqrt has)
  calc
    _ ≤ _ := hinner
    _ ≤ (Real.sqrt 3 / Real.sqrt s * Real.sqrt (ell x)) * (1 / r) :=
      mul_le_mul hg hc (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (Real.sqrt 3 / Real.sqrt a * Real.sqrt (ell x)) * (1 / r) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.abs_redDensity_limit_mul_inner_radialDistanceCutoff_le
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z : P.M) {r : ℝ} (hr : 0 < r) (x : P.M) :
    |Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
      (co.gInf (1 - s)).inner x
        (gradientFun (co.gInf (1 - s)) ell x)
        (gradientFun (co.gInf (1 - s))
          (radialDistanceCutoff (co.gInf (1 - a)) z r) x)| ≤
      (Real.sqrt 3 / Real.sqrt a / r) *
        (Real.sqrt (ell x) * Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) *
          Real.log s - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := co.abs_inner_redLength_limit_gradient_radialDistanceCutoff_le
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p ha has rho hrho ell
    hconv hcomplete z hr x
  calc
    _ ≤ Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        ((Real.sqrt 3 / Real.sqrt a / r) * Real.sqrt (ell x)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = _ := by ring

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.abs_chartGradientBilin_redLength_limit_radialDistanceCutoff_le
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z alpha : P.M) {r : ℝ} (hr : 0 < r) (x : P.M)
    (hell : MDifferentiableAt I 𝓘(ℝ, ℝ) ell x)
    (hcut : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (radialDistanceCutoff (co.gInf (1 - a)) z r) x)
    (hx : x ∈ (chartAt H alpha).source) :
    |chartGradientBilin (co.gInf (1 - s)) alpha x
        (fderiv ℝ (scalarOnE (I := I) alpha ell) (extChartAt I alpha x))
        (fderiv ℝ (scalarOnE (I := I) alpha
          (radialDistanceCutoff (co.gInf (1 - a)) z r)) (extChartAt I alpha x))| ≤
      (Real.sqrt 3 / Real.sqrt a / r) * Real.sqrt (ell x) := by
  rw [← inner_gradientFun_eq_chartGradientBilin (co.gInf (1 - s)) alpha hell hcut hx]
  exact co.abs_inner_redLength_limit_gradient_radialDistanceCutoff_le
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p ha has rho hrho ell
    hconv hcomplete z hr x

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.abs_redDensity_limit_mul_chartGradientBilin_radialDistanceCutoff_le
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop) (ell : P.M → ℝ)
    (hconv : ∀ y, Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell y)))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z alpha : P.M) {r : ℝ} (hr : 0 < r) (x : P.M)
    (hell : MDifferentiableAt I 𝓘(ℝ, ℝ) ell x)
    (hcut : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (radialDistanceCutoff (co.gInf (1 - a)) z r) x)
    (hx : x ∈ (chartAt H alpha).source) :
    |Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
      chartGradientBilin (co.gInf (1 - s)) alpha x
        (fderiv ℝ (scalarOnE (I := I) alpha ell) (extChartAt I alpha x))
        (fderiv ℝ (scalarOnE (I := I) alpha
          (radialDistanceCutoff (co.gInf (1 - a)) z r)) (extChartAt I alpha x))| ≤
      (Real.sqrt 3 / Real.sqrt a / r) *
        (Real.sqrt (ell x) * Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) *
          Real.log s - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := co.abs_chartGradientBilin_redLength_limit_radialDistanceCutoff_le
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p ha has rho hrho ell
    hconv hcomplete z alpha hr x hell hcut hx
  calc
    _ ≤ Real.exp (-ell x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        ((Real.sqrt 3 / Real.sqrt a / r) * Real.sqrt (ell x)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = _ := by ring

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end
