module

public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.PatchVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
public import DifferentialGeometry.Geometry.Metric.CurveEnergy.CompactBall
public import DifferentialGeometry.Geometry.Metric.CurveEnergy.ActionComparison

@[expose] public section

noncomputable section
open Set MeasureTheory Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Comparison
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedAction_le_reference_energy_add_scalar_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (g : SmoothRiemannianMetric I M)
    (α : ℝ → M) {a b Λ C : ℝ} (hab : a ≤ b)
    (href : IntervalIntegrable (fun t => g.inner (α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t)) volume a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hmetric : ∀ t ∈ Ioo a b,
      (S.metric (T - t ^ 2)).inner (α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t) ≤
        Λ * g.inner (α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t))
    (hscalar : ∀ t ∈ Ioo a b, S.scalar (T - t ^ 2) (α t) ≤ C) :
    lRegularizedAction S T α a b ≤ Λ / 2 * curveEnergy g α a b + (2 * C / 3) * (b ^ 3 - a ^ 3) := by
  simpa only [lRegularizedAction, lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using
    DifferentialGeometry.Geometry.Metric.CurveEnergy.intervalIntegral_energy_add_potential_le (g := g)
      (h := fun t => S.metric (T - t ^ 2))
      (V := fun t x => S.scalar (T - t ^ 2) x) (alpha := α) hab hmetric hscalar href hint

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedAction_le_of_compact_ball
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    (g : SmoothRiemannianMetric I M) (p q : M) {a b R Λ C : ℝ} (hab : a < b)
    (hR : riemannianEDistOf g p q < ENNReal.ofReal R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (htime : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ t ∈ Ioo a b, ∀ z ∈ riemannianClosedBallOf g p R, ∀ w : TangentSpace I z,
      (S.metric (T - t ^ 2)).inner z w w ≤ Λ * g.inner z w w)
    (hscalar : ∀ t ∈ Ioo a b, ∀ z ∈ riemannianClosedBallOf g p R, S.scalar (T - t ^ 2) z ≤ C) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α a = p ∧ α b = q ∧
      MapsTo α (Icc a b) (riemannianClosedBallOf g p R) ∧
      lRegularizedAction S T α a b ≤
        Λ * (riemannianEDistOf g p q).toReal ^ 2 / (2 * (b - a)) +
          (2 * C / 3) * (b ^ 3 - a ^ 3) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨α, hα, hstart, hend, hstay, henergy⟩ :=
    DifferentialGeometry.Geometry.Metric.CurveEnergy.exists_contMDiff_curve_energy_eq_of_isCompact_riemannianClosedBall (I := I) (M := M) g p q hab hR hcompact
  have hα1 : ContMDiff 𝓘(ℝ, ℝ) I 1 α := hα.of_le (by norm_num)
  have hint : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b := by
    have hc := lRegularizedLagrangian_continuousOn_carrier (I := I) (M := M) S hS α hα1
    have hh : ContinuousOn (lRegularizedLagrangian S T α) (Icc a b) :=
      hc.comp (f := fun t : ℝ => (T, t))
        (continuous_const.prodMk continuous_id).continuousOn htime
    exact hh.intervalIntegrable_of_Icc hab.le
  have href : IntervalIntegrable (fun t => g.inner (α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t)) volume a b := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact integrableOn_inner_mfderiv_self_of_contMDiffOn (I := I) (a := a) (b := b) g hα1.contMDiffOn
  have hle := lRegularizedAction_le_reference_energy_add_scalar_bound S T g α hab.le href hint
    (fun t ht => hmetric t ht (α t) (hstay (Ioo_subset_Icc_self ht)) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t))
    (fun t ht => hscalar t ht (α t) (hstay (Ioo_subset_Icc_self ht)))
  rw [henergy] at hle
  refine ⟨α, hα, hstart, hend, hstay, ?_⟩
  have heq : Λ / 2 * ((riemannianEDistOf g p q).toReal ^ 2 / (b - a)) =
      Λ * (riemannianEDistOf g p q).toReal ^ 2 / (2 * (b - a)) := by
    field_simp
  simpa only [heq] using hle

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lRegularizedAction_le_of_curvature_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {u s K : ℝ} (hK : 0 ≤ K) (hus : u ≤ s)
    (hcarrier : Icc u s ⊆ D.carrier) (hregular : Ioo u s ⊆ D.regular)
    (hRm : ∀ t ∈ Icc u s, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2)
    (p q : M) {R T a b : ℝ} (hab : a < b)
    (hdist : riemannianEDistOf (S.metric s) p q < ENNReal.ofReal R)
    (hcompact : IsCompact (riemannianClosedBallOf (S.metric s) p R))
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ Icc u s) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α a = p ∧ α b = q ∧
      MapsTo α (Icc a b) (riemannianClosedBallOf (S.metric s) p R) ∧
      lRegularizedAction S T α a b ≤
        Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * K * (s-u)) *
          (riemannianEDistOf (S.metric s) p q).toReal ^ 2 / (2 * (b-a)) +
            (2 * ((Module.finrank ℝ E : ℝ)^2 * K) / 3) * (b^3-a^3) := by
  apply exists_lRegularizedAction_le_of_compact_ball S hS T (S.metric s) p q hab hdist hcompact
    (fun t ht => hcarrier (hclock t ht))
  · intro t ht x _ v
    have htime := hclock t (Ioo_subset_Icc_self ht)
    have hh := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular x
      (fun t ht => hRm t ht x) htime (show s ∈ Icc u s from ⟨hus,le_rfl⟩) v).2
    rw [Real.sqrt_sq hK, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htime.2)] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left htime.1 s) (by positivity)
  · intro t ht x _
    have htime := hclock t (Ioo_subset_Icc_self ht)
    have hh := scalar_abs_le_rm (S.metric (T-t^2)) x
    have hn : Real.sqrt (normSq0S (S.metric (T-t^2)) x 4 (S.rm04 (T-t^2) x)) ≤ K :=
      (Real.sqrt_le_iff).mpr ⟨hK,hRm _ htime x⟩
    change S.scalar (T-t^2) x ≤ (Module.finrank ℝ E : ℝ)^2 * K
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))

theorem exists_lRegularizedAction_le_of_backward_ball
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {u s K : ℝ} (hK : 0 ≤ K) (hus : u ≤ s)
    (hcarrier : Icc u s ⊆ D.carrier) (hregular : Ioo u s ⊆ D.regular)
    (hRm : ∀ t ∈ Icc u s, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2)
    (p q : M) {r T Emax : ℝ} (hr : 0 < r)
    (hdist : riemannianEDistOf (S.metric s) p q < ENNReal.ofReal r)
    (hcompact : IsCompact (riemannianClosedBallOf (S.metric s) p r))
    (hroom : u ≤ s - r ^ 2) (hsT : s ≤ T) (hE : T - s + r ^ 2 ≤ Emax) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧
      α (Real.sqrt (T-s)) = p ∧ α (Real.sqrt (T-s+r^2)) = q ∧
      MapsTo α (Icc (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)))
        (riemannianClosedBallOf (S.metric s) p r) ∧
      lRegularizedAction S T α (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)) ≤
        (Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * K * (s-u)) +
          2 * (Module.finrank ℝ E : ℝ)^2 * K * r^2) * Real.sqrt Emax := by
  let a := Real.sqrt (T-s)
  let b := Real.sqrt (T-s+r^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = T-s := Real.sq_sqrt (sub_nonneg.mpr hsT)
  have hb2 : b^2 = T-s+r^2 := Real.sq_sqrt (by positivity)
  have hab : a < b := Real.sqrt_lt_sqrt (sub_nonneg.mpr hsT)
    (by linarith only [sq_pos_of_pos hr])
  have hbE : b ≤ Real.sqrt Emax := Real.sqrt_le_sqrt hE
  have htime : ∀ t ∈ Icc a b, T-t^2 ∈ Icc u s := by
    intro t ht
    have hta := pow_le_pow_left₀ ha ht.1 2
    have htb := pow_le_pow_left₀ (ha.trans ht.1) ht.2 2
    exact ⟨by linarith only [hb2, htb, hroom], by linarith only [ha2, hta]⟩
  obtain ⟨α,hα,hap,hbq,hstay,hact⟩ := exists_lRegularizedAction_le_of_curvature_bound
    S hS hK hus hcarrier hregular hRm p q hab hdist hcompact htime
  refine ⟨α,hα,hap,hbq,hstay,le_trans hact ?_⟩
  have hd : 0 ≤ (riemannianEDistOf (S.metric s) p q).toReal := ENNReal.toReal_nonneg
  have hdr : (riemannianEDistOf (S.metric s) p q).toReal ≤ r :=
    (ENNReal.toReal_le_of_le_ofReal hr.le hdist.le)
  have hd2 : (riemannianEDistOf (S.metric s) p q).toReal^2 ≤ r^2 :=
    pow_le_pow_left₀ hd hdr 2
  let Λ := Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * K * (s-u))
  let C := (Module.finrank ℝ E : ℝ)^2 * K
  have hΛ : 0 < Λ := Real.exp_pos _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkin : Λ * (riemannianEDistOf (S.metric s) p q).toReal^2 / (2*(b-a)) ≤ Λ*b := by
    apply (div_le_iff₀ (by linarith only [hab] : 0 < 2*(b-a))).mpr
    have hgap : r^2 ≤ 2*(b-a)*b := by
      nlinarith only [ha2, hb2, sq_nonneg (b-a)]
    calc
      Λ * (riemannianEDistOf (S.metric s) p q).toReal^2 ≤ Λ*r^2 :=
        mul_le_mul_of_nonneg_left hd2 hΛ.le
      _ ≤ Λ*(2*(b-a)*b) := mul_le_mul_of_nonneg_left hgap hΛ.le
      _ = Λ*b*(2*(b-a)) := by ring
  have hsc : (2*C/3)*(b^3-a^3) ≤ 2*C*r^2*b := by
    have hpoly : b^3-a^3 ≤ 3*b*(b^2-a^2) := by
      have h1 : 0 ≤ (b-a)^2*(2*b+a) := mul_nonneg (sq_nonneg _) (by positivity)
      have h2 : 0 ≤ a*b*(b-a) :=
        mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hab.le)
      nlinarith only [h1, h2]
    have hh := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 2*C/3)
    have heq : b^2-a^2 = r^2 := by linarith only [ha2, hb2]
    rw [heq] at hh
    calc
      (2*C/3)*(b^3-a^3) ≤ (2*C/3)*(3*b*r^2) := hh
      _ = 2*C*r^2*b := by ring
  have hcoef : 2 * (Module.finrank ℝ E : ℝ)^2 * K = 2*C := by dsimp [C]; ring
  change Λ * _ / (2*(b-a)) + (2*C/3)*(b^3-a^3) ≤ _
  conv_rhs => rw [hcoef]
  have hexp : Real.exp (2*C*(s-u)) = Λ := by dsimp [Λ,C]; congr 1; ring
  rw [hexp]
  calc
    Λ * _ / (2*(b-a)) + (2*C/3)*(b^3-a^3) ≤ Λ*b + 2*C*r^2*b := add_le_add hkin hsc
    _ = (Λ+2*C*r^2)*b := by ring
    _ ≤ (Λ+2*C*r^2)*Real.sqrt Emax :=
      mul_le_mul_of_nonneg_left hbE (by positivity)

end DifferentialGeometry.RicciFlow.Perelman

section BackwardPatch

noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem volume_and_connector_action_bound_of_backward_ball
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {u s K : ℝ} (hK : 0 ≤ K) (hus : u ≤ s)
    (hcarrier : Icc u s ⊆ D.carrier) (hregular : Ioo u s ⊆ D.regular)
    (hRm : ∀ t ∈ Icc u s, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2)
    (p : M) {r κ : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (riemannianClosedBallOf (S.metric s) p r))
    (hroom : u ≤ s - r ^ 2)
    (hvolume : ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (S.metric s) (riemannianBallOf (S.metric s) p r)) :
    let V := riemannianBallOf (S.metric s) p r;
    IsOpen V ∧
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ)^3 * K * r^2)) * κ) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolumeMeasure I M (S.metric (s-r^2)) V ∧
      ∀ T Emax : ℝ, s ≤ T → T-s+r^2 ≤ Emax → ∀ q ∈ V,
        ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧
          α (Real.sqrt (T-s)) = p ∧ α (Real.sqrt (T-s+r^2)) = q ∧
          MapsTo α (Icc (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)))
            (riemannianClosedBallOf (S.metric s) p r) ∧
          lRegularizedAction S T α (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)) ≤
            (Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * K * (s-u)) +
              2 * (Module.finrank ℝ E : ℝ)^2 * K * r^2) * Real.sqrt Emax := by
  intro V
  have hV : IsOpen V := isOpen_lt
    (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric s) p) continuous_const
  have hmetric (x : M) (v w : TangentSpace I x) :
      (S.metric s).inner x v w =
        (S.metric s).inner (id x) (mfderiv I I (@id M) x v) (mfderiv I I (@id M) x w) := by
    rw [mfderiv_id]
    rfl
  have hvol := DifferentialGeometry.RicciFlow.riemannianVolumeMeasure_preimage_ge_of_curvature_bound
    S hS (S.metric s) id (Diffeomorph.refl I M ∞).isLocalDiffeomorph Function.injective_id
    hK hcarrier hregular hRm hmetric V hV.measurableSet (by simp)
    (show s-r^2 ∈ Icc u s from ⟨hroom, sub_le_self _ (sq_nonneg r)⟩)
  simp only [preimage_id_eq, sub_sub_cancel] at hvol
  refine ⟨hV, ?_, ?_⟩
  · calc
      _ = ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ)^3 * K * r^2))) *
          (ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ E) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ)^3 * K * r^2))) *
          riemannianVolumeMeasure I M (S.metric s) V := mul_le_mul' le_rfl hvolume
      _ ≤ _ := hvol
  · intro T Emax hsT hE q hq
    exact exists_lRegularizedAction_le_of_backward_ball S hS hK hus hcarrier hregular hRm p q hr
      hq hcompact hroom hsT hE

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section
open Set Function Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman

universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_volume_and_connector_action_bound_of_terminal_map
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (g : SmoothRiemannianMetric I N) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Injective f)
    {u s K : ℝ} (hK : 0 ≤ K) (hus : u ≤ s)
    (hcarrier : Icc u s ⊆ D.carrier) (hregular : Ioo u s ⊆ D.regular)
    (hRm : ∀ t ∈ Icc u s, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2)
    (hterminal : S.metric s = localPullMetric g f hf)
    (x : N) {R r κ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcompact : IsCompact (riemannianClosedBallOf g x R))
    (hinside : riemannianBallOf g x R ⊆ range f)
    (hroom : u ≤ s-r^2)
    (hvolume : ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I N g (riemannianBallOf g x r)) :
    ∃ p : M, f p = x ∧
      let V := riemannianBallOf (S.metric s) p r;
      IsOpen V ∧ f '' V = riemannianBallOf g x r ∧
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ)^3 * K * r^2)) * κ) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolumeMeasure I M (S.metric (s-r^2)) V ∧
      ∀ T Emax : ℝ, s ≤ T → T-s+r^2 ≤ Emax → ∀ q ∈ V,
        ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧
          α (Real.sqrt (T-s)) = p ∧ α (Real.sqrt (T-s+r^2)) = q ∧
          MapsTo α (Icc (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)))
            (riemannianClosedBallOf (S.metric s) p r) ∧
          lRegularizedAction S T α (Real.sqrt (T-s)) (Real.sqrt (T-s+r^2)) ≤
            (Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * K * (s-u)) +
              2 * (Module.finrank ℝ E : ℝ)^2 * K * r^2) * Real.sqrt Emax := by
  obtain ⟨p, hp, hcompactp⟩ := exists_lift_isCompact_riemannianClosedBallOf_localPullMetric
    g f hf hinj x (hr.trans hrR) hcompact hinside
  have hsourcecompact : IsCompact (riemannianClosedBallOf (S.metric s) p r) := by
    rw [hterminal]
    exact hcompactp r hrR
  have hmid : r < (r+R)/2 := by linarith
  have hmidR : (r+R)/2 < R := by linarith
  have heq := Geometry.Measure.riemannianVolumeMeasure_ball_eq_of_localPullMetric
    g f hf hinj p hr hmid (hcompactp _ hmidR)
  have himage := image_riemannianBallOf_localPullMetric g f hf hinj p hr hmid (hcompactp _ hmidR)
  rw [hp, ← hterminal] at heq himage
  have hvolS := hvolume.trans_eq heq.symm
  obtain ⟨hV,hvol,hconnect⟩ := volume_and_connector_action_bound_of_backward_ball
    S hS hK hus hcarrier hregular hRm p hr hsourcecompact hroom hvolS
  exact ⟨p,hp,hV,himage,hvol,hconnect⟩

end DifferentialGeometry.RicciFlow.Perelman

end

end BackwardPatch
