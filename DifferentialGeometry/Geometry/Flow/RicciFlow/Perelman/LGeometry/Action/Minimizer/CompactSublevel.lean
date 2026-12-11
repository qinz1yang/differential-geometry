module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.CarrierLowerSemicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1Regularity
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveCompactness
public import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
public import DifferentialGeometry.Topology.Order.FirstExitFrontier
public import DifferentialGeometry.Topology.Manifold.CurveIntervalExtension

public section

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Metric.Comparison
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRegularizedAction_ge_of_scalar_lower_on_interior
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (α : ℝ → M)
    {a b v B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hB : 0 ≤ B)
    (hscalar : ∀ s ∈ Ioo a b, -B ≤ S.scalar (T - s ^ 2) (α s))
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b) :
    -(2 * B * v ^ 2) * (b - a) ≤ lRegularizedAction S T α a b := by
  let C := -(2 * B * v ^ 2)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const (c := C)) hLag (fun s hs => ?_)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, lRegularizedAction, C] using hh
  have hs2 : s ^ 2 ≤ v ^ 2 :=
    (sq_le_sq₀ (ha.trans hs.1.le) (ha.trans (hab.trans hbv))).mpr (hs.2.le.trans hbv)
  have hsc := mul_le_mul_of_nonneg_left (hscalar s hs) (by positivity : 0 ≤ 2 * s ^ 2)
  have hsq := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * B)
  have hkin := metric_inner_self_nonneg (S.metric (T - s ^ 2)) (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α s)
  dsimp only [C, lRegularizedLagrangian]
  nlinarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedAction_ge_of_subinterval_separation
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (α : ℝ → M)
    {a b c d v μ B r : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (hbv : b ≤ v) (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (g : SmoothRiemannianMetric I M)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc a b))
    (hmetric : ∀ s ∈ Ioo c d,
      μ * g.inner (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) ≤
        (S.metric (T - s ^ 2)).inner (α s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s))
    (hscalar : ∀ s ∈ Ioo a b, -B ≤ S.scalar (T - s ^ 2) (α s))
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hseparation : ENNReal.ofReal r ≤ riemannianEDistOf g (α c) (α d)) :
    μ * r ^ 2 / (2 * (b - a)) - 2 * B * v ^ 2 * (b - a) ≤
      lRegularizedAction S T α a b := by
  have hab : a < b := lt_of_le_of_lt hac (hcd.trans_le hdb)
  have hcb : c ≤ b := hcd.le.trans hdb
  have had : a ≤ d := hac.trans hcd.le
  have hi (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
      IntervalIntegrable (lRegularizedLagrangian S T α) volume s t :=
    hLag.mono_set (by simpa only [uIcc_of_le hst, uIcc_of_le hab.le] using Icc_subset_Icc has htb)
  have hleft := lRegularizedAction_ge_of_scalar_lower_on_interior S T α ha hac
    (hcb.trans hbv) hB (fun s hs => hscalar s ⟨hs.1, hs.2.trans_le hcb⟩)
    (hi a c le_rfl hac hcb)
  have hmiddle := lRegularizedAction_ge_of_endpoint_separation_of_interior_bounds S T α
    (ha.trans hac) hcd (hdb.trans hbv) hμ hB hr g (hα.mono (Icc_subset_Icc hac hdb))
    hmetric (fun s hs => hscalar s ⟨lt_of_le_of_lt hac hs.1, hs.2.trans_le hdb⟩)
    (hi c d hac hcd.le hdb) hseparation
  have hright := lRegularizedAction_ge_of_scalar_lower_on_interior S T α (ha.trans had)
    hdb hbv hB (fun s hs => hscalar s ⟨lt_of_le_of_lt had hs.1, hs.2⟩)
    (hi d b had hdb le_rfl)
  have hadd₁ := lRegularizedAction_add S T α a c d
    (hi a c le_rfl hac hcb) (hi c d hac hcd.le hdb)
  have hadd₂ := lRegularizedAction_add S T α a d b
    (hi a d le_rfl had hdb) (hi d b had hdb le_rfl)
  have hratio : μ * r ^ 2 / (2 * (b - a)) ≤ μ * r ^ 2 / (2 * (d - c)) :=
    div_le_div_of_nonneg_left (mul_nonneg hμ (sq_nonneg r))
      (by linarith) (by linarith)
  nlinarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedAction_ge_of_leaves_closed_set
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (α : ℝ → M)
    {a b v μ B r : ℝ} (ha : 0 ≤ a) (hbv : b ≤ v)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsClosed K)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc a b))
    (hstart : α a ∈ interior K)
    (hmetric : ∀ s ∈ Ioo a b, α s ∈ K →
      μ * g.inner (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) ≤
        (S.metric (T - s ^ 2)).inner (α s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s))
    (hscalar : ∀ s ∈ Ioo a b, -B ≤ S.scalar (T - s ^ 2) (α s))
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hfront : ∀ y ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g (α a) y)
    (hexit : ¬ MapsTo α (Icc a b) K) :
    μ * r ^ 2 / (2 * (b - a)) - 2 * B * v ^ 2 * (b - a) ≤
      lRegularizedAction S T α a b := by
  obtain ⟨t, ht, hstay, htfront⟩ :=
    exists_first_exit_frontier_Icc_of_not_mapsTo hK hα.continuousOn hstart hexit
  apply lRegularizedAction_ge_of_subinterval_separation S T α ha le_rfl ht.1 ht.2.le
    hbv hμ hB hr g hα ?_ hscalar hLag (hfront _ htfront)
  intro s hs
  exact hmetric s ⟨hs.1, hs.2.trans_le ht.2.le⟩ (hstay ⟨hs.1.le, hs.2.le⟩)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedAction_ge_of_enters_closed_set
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (α : ℝ → M)
    {a b v μ B r : ℝ} (ha : 0 ≤ a) (hbv : b ≤ v)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsClosed K)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc a b))
    (hend : α b ∈ interior K)
    (hmetric : ∀ s ∈ Ioo a b, α s ∈ K →
      μ * g.inner (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) ≤
        (S.metric (T - s ^ 2)).inner (α s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) α s))
    (hscalar : ∀ s ∈ Ioo a b, -B ≤ S.scalar (T - s ^ 2) (α s))
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hfront : ∀ y ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g y (α b))
    (hexit : ¬ MapsTo α (Icc a b) K) :
    μ * r ^ 2 / (2 * (b - a)) - 2 * B * v ^ 2 * (b - a) ≤
      lRegularizedAction S T α a b := by
  obtain ⟨t, ht, hstay, htfront⟩ :=
    exists_last_entry_frontier_Icc_of_not_mapsTo hK hα.continuousOn hend hexit
  apply lRegularizedAction_ge_of_subinterval_separation S T α ha ht.1.le ht.2 le_rfl
    hbv hμ hB hr g hα ?_ hscalar hLag (hfront _ htfront)
  intro s hs
  exact hmetric s ⟨lt_of_le_of_lt ht.1.le hs.1, hs.2⟩ (hstay ⟨hs.1.le, hs.2.le⟩)

theorem lRegularizedAction_prefix_le_of_action_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (α : ℝ → M)
    {a d b v A B : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) (hbv : b ≤ v)
    (hB : 0 ≤ B)
    (hscalar : ∀ t ∈ Ioo d b, -B ≤ S.scalar (T - t ^ 2) (α t))
    (hint : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b)
    (hact : lRegularizedAction S T α a b ≤ A) :
    lRegularizedAction S T α a d ≤ A + 2 * B * v ^ 2 * (b - d) := by
  have hab := had.trans hdb
  have hleft := hint.mono_set (by
    rw [uIcc_of_le had, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hdb)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hdb, uIcc_of_le hab]
    exact Icc_subset_Icc had le_rfl)
  have htail := lRegularizedAction_ge_of_scalar_lower_on_interior S T α
    (ha.trans had) hdb hbv hB hscalar hright
  have hadd := lRegularizedAction_add S T α a d b hleft hright
  linarith

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Metric.Comparison
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] [T2Space M] in
private theorem action_lower_on_compact_range
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a b C : ℝ) (hab : a ≤ b)
    (Q : Set M) (hpot : ∀ r ∈ Icc a b, ∀ z ∈ Q, C ≤ 2 * r ^ 2 * S.scalar (T - r ^ 2) z)
    (γ : ℝ → M) (hQ : MapsTo γ (Icc a b) Q)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b) :
    C * (b - a) ≤ lRegularizedAction S T γ a b := by
  have hh := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := C)) hint
    (fun r hr => (hpot r hr (γ r) (hQ hr)).trans (by
      change _ ≤ (1 / 2 : ℝ) * _ + _
      have hkin := metric_inner_self_nonneg (S.metric (T - r ^ 2)) (γ r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity γ r)
      linarith))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, lRegularizedAction] using hh

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_to_closed_set_of_compact_action_sublevel_of_spatial_derivatives [TopologicalSpace.MetrizableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b : ℝ} (hab : a < b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (x : M) (A : Set M) (hA : IsClosed A) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x) (hend : α₀ b ∈ A)
    (Q : Set M) (hQ : IsCompact Q)
    (hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α →
      α a = x → α b ∈ A → lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b →
      MapsTo α (Icc a b) Q) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧ η b ∈ A ∧
      MapsTo η (Icc a b) Q ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b ∈ A →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hcarrier (r : ℝ) (hr : r ∈ Icc a b) : T - r ^ 2 ∈ D.carrier := hU (htime r hr)
  have hint (α : ℝ → M) (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) :
      IntervalIntegrable (lRegularizedLagrangian S T α) volume a b :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier S hS.smoothMetric
      ⟨hS.scalarCont⟩ T a b hab.le α hα.contMDiffOn hcarrier
  obtain ⟨C, hC⟩ := lScalar_lower_compact S ⟨hS.scalarCont⟩ T a b
    (fun r hr => hcarrier r (by simpa only [uIcc_of_le hab.le] using hr)) Q hQ
  have hpot : ∀ r ∈ Icc a b, ∀ z ∈ Q, C ≤ 2 * r ^ 2 * S.scalar (T - r ^ 2) z := by
    simpa only [uIcc_of_le hab.le] using hC
  let A₀ := lRegularizedAction S T α₀ a b
  let costs : Set ℝ := {r | ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α a = x ∧ α b ∈ A ∧
    lRegularizedAction S T α a b = r ∧ r ≤ A₀}
  have hseed : A₀ ∈ costs := ⟨α₀, hα₀, hstart, hend, rfl, le_rfl⟩
  have hcosts : costs.Nonempty := ⟨A₀, hseed⟩
  have hbdd : BddBelow costs := by
    refine ⟨C * (b - a), ?_⟩
    rintro r ⟨α, hα, ha, hb, rfl, hact⟩
    exact action_lower_on_compact_range S T a b C hab.le Q hpot α (hconf α hα ha hb hact) (hint α hα)
  have hbelow (α : ℝ → M) (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) (ha : α a = x) (hb : α b ∈ A) :
      sInf costs ≤ lRegularizedAction S T α a b := by
    by_cases hcost : lRegularizedAction S T α a b ≤ A₀
    · exact csInf_le hbdd ⟨α, hα, ha, hb, rfl, hcost⟩
    · exact (csInf_le hbdd hseed).trans (le_of_not_ge hcost)
  obtain ⟨values, _, hlim, hvalues⟩ := exists_seq_tendsto_sInf hcosts hbdd
  choose α hα hαa hαb hval hact using hvalues
  have hαQ (n : ℕ) : MapsTo (α n) (Icc a b) Q :=
    hconf (α n) (hα n) (hαa n) (hαb n) (by rw [hval n]; exact hact n)
  let J : Set ℝ := (fun r : ℝ => T - r ^ 2) '' Icc a b
  have hJ : IsCompact J := isCompact_Icc.image (continuous_const.sub (continuous_id.pow 2))
  have hJD : J ⊆ D.carrier := by rintro _ ⟨r, hr, rfl⟩; exact hcarrier r hr
  let gRef := S.metric (T - a ^ 2)
  obtain ⟨c, hc, hmetric⟩ := hS.smoothMetric.metric_lower_on_compact_time hJ hJD hQ gRef
  let B := 2 * (A₀ - C * (b - a)) / c
  have henergy (n : ℕ) : curveEnergy gRef (α n) a b ≤ B := by
    have hE := integrableOn_inner_mfderiv_self_of_contMDiffOn gRef (hα n).contMDiffOn (a := a) (b := b)
    have href : IntervalIntegrable (fun r => gRef.inner (α n r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (α n) r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (α n) r)) volume a b := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le hab.le, DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using hE
    have hh := lRegularizedAction_ge_reference_energy_add_constant S T (α n) gRef a b c C hab.le
      (fun r hr => hmetric (T - r ^ 2) ⟨r, hr, rfl⟩ (α n r) (hαQ n hr) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (α n) r))
      (fun r hr => hpot r hr (α n r) (hαQ n hr)) href (hint (α n) (hα n))
    rw [intervalIntegral.integral_const_mul] at hh
    change c / 2 * curveEnergy gRef (α n) a b + C * (b - a) ≤ _ at hh
    apply (le_div_iff₀ hc).mpr
    have hactn : lRegularizedAction S T (α n) a b ≤ A₀ := by rw [hval n]; exact hact n
    nlinarith
  obtain ⟨φ, g, hφ, hconv⟩ := exists_strictMono_tendstoUniformly_of_curveEnergy_le
    gRef a b B α (fun n => (hα n).contMDiffOn) henergy Q hQ
      (fun n r => hαQ n r.property)
  have hga : g ⟨a, le_rfl, hab.le⟩ = x := by
    have hlim := hconv.tendsto_at (⟨a, le_rfl, hab.le⟩ : Icc a b)
    have hlim' : Tendsto (fun _ : ℕ => x) atTop (𝓝 (g ⟨a, le_rfl, hab.le⟩)) := by
      simpa only [hαa] using hlim
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hgb : g ⟨b, hab.le, le_rfl⟩ ∈ A := by
    apply hA.mem_of_tendsto (hconv.tendsto_at (⟨b, hab.le, le_rfl⟩ : Icc a b))
    exact Eventually.of_forall fun n => hαb (φ n)
  let γ : ℝ → M := IccExtend hab.le g
  have hγ : Continuous γ := (continuous_IccExtend_iff (h := hab.le)).mpr g.continuous
  have hγval (r : Icc a b) : γ r.val = g r := IccExtend_of_mem hab.le g r.property
  have hγa : γ a = x := (hγval ⟨a, le_rfl, hab.le⟩).trans hga
  have hγb : γ b ∈ A := (hγval ⟨b, hab.le, le_rfl⟩).symm ▸ hgb
  have hconvγ : TendstoUniformly (fun n (r : Icc a b) => α (φ n) r.val) (fun r => γ r.val) atTop := by
    simpa only [hγval] using hconv
  obtain ⟨m, t, p, u, htmono, ht0, htlast, hsrc, hrep, _, χ, hχ, hlsc⟩ :=
    exists_chartH1_representation_of_tendstoUniformly_of_lRegularizedAction_le_on_carrier
      S hS.smoothMetric ⟨hS.scalarCont⟩ T a b A₀ hab.le (fun n => α (φ n))
      (fun n => (hα (φ n)).contMDiffOn) Q hQ (fun n r hr => hαQ (φ n) hr)
      (fun n => by rw [hval]; exact hact _) γ hconvγ hcarrier
  have hlim' : Tendsto (fun n => lRegularizedAction S T (α (φ (χ n))) a b) atTop (𝓝 (sInf costs)) := by
    have hh := hlim.comp (hφ.comp hχ).tendsto_atTop
    have heq : (fun n => lRegularizedAction S T (α (φ (χ n))) a b) = values ∘ φ ∘ χ := by
      funext n
      exact hval (φ (χ n))
    rw [heq]
    exact hh
  have hupper : lRegularizedAction S T γ a b ≤ sInf costs := by
    simpa only [hlim'.liminf_eq] using hlsc
  have hmin : ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = γ a → δ b = γ b →
      lRegularizedAction S T γ a b ≤ lRegularizedAction S T δ a b := by
    intro δ hδ hδa hδb
    exact hupper.trans (hbelow δ hδ (hδa.trans hγa) (hδb.symm ▸ hγb))
  have hc1 := lMinCurve_c1_of_spatial_derivatives S hS T a b hab t htmono ht0 htlast p γ hγ u hsrc hrep
    U hU htime hreg hGramFd hScalFd hmin
  obtain ⟨η, hη, heq⟩ := DifferentialGeometry.Topology.exists_contMDiff_extension_Icc hc1
  have hηa : η a = x := (heq ⟨le_rfl, hab.le⟩).trans hγa
  have hηb : η b ∈ A := (heq ⟨hab.le, le_rfl⟩).symm ▸ hγb
  have hηact : lRegularizedAction S T η a b = lRegularizedAction S T γ a b :=
    lRegularizedAction_congr S T η γ a b (fun r hr => heq (by
      rw [uIoo_of_le hab.le] at hr; exact Ioo_subset_Icc_self hr))
  have hηmin : ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b ∈ A →
      lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
    intro δ hδ hδa hδb
    rw [hηact]
    exact hupper.trans (hbelow δ hδ hδa hδb)
  exact ⟨η, hη, hηa, hηb, hconf η hη hηa hηb (hηmin α₀ hα₀ hstart hend), hηmin⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_free_endpoint_of_compact_action_sublevel_of_spatial_derivatives [TopologicalSpace.MetrizableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b : ℝ} (hab : a < b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (x : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x)
    (Q : Set M) (hQ : IsCompact Q)
    (hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α →
      α a = x → lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b →
      MapsTo α (Icc a b) Q) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧
      MapsTo η (Icc a b) Q ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
  obtain ⟨η, hη, hηa, _, hηQ, hmin⟩ :=
    exists_lRegularizedMinC1_to_closed_set_of_compact_action_sublevel_of_spatial_derivatives
      S hS T hab U hU htime hreg hGramFd hScalFd x Set.univ isClosed_univ α₀ hα₀ hstart
      (Set.mem_univ _) Q hQ (fun α hα ha _ hact => hconf α hα ha hact)
  exact ⟨η, hη, hηa, hηQ, fun δ hδ hδa => hmin δ hδ hδa (Set.mem_univ _)⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_of_compact_action_sublevel_of_spatial_derivatives [TopologicalSpace.MetrizableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b : ℝ} (hab : a < b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x) (hend : α₀ b = y)
    (Q : Set M) (hQ : IsCompact Q)
    (hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α →
      α a = x → α b = y → lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b →
      MapsTo α (Icc a b) Q) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧ η b = y ∧
      MapsTo η (Icc a b) Q ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b = y →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
  obtain ⟨η, hη, hηa, hηb, hηQ, hmin⟩ :=
    exists_lRegularizedMinC1_to_closed_set_of_compact_action_sublevel_of_spatial_derivatives
      S hS T hab U hU htime hreg hGramFd hScalFd x {y} isClosed_singleton α₀ hα₀ hstart
      (Set.mem_singleton_iff.mpr hend) Q hQ
      (fun α hα ha hb hact => hconf α hα ha (Set.mem_singleton_iff.mp hb) hact)
  exact ⟨η, hη, hηa, Set.mem_singleton_iff.mp hηb, hηQ,
    fun δ hδ hδa hδb => hmin δ hδ hδa (Set.mem_singleton_iff.mpr hδb)⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_free_endpoint_of_compact_action_sublevel [TopologicalSpace.MetrizableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (x : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x)
    (Q : Set M) (hQ : IsCompact Q)
    (hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α →
      α a = x → lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b →
      MapsTo α (Icc a b) Q) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧
      MapsTo η (Icc a b) Q ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
  apply exists_lRegularizedMinC1_free_endpoint_of_compact_action_sublevel_of_spatial_derivatives S hS T hab
    D.regular D.regular_subset hreg (fun r hr => hreg r (Ioo_subset_Icc_self hr))
    ?_ ?_ x α₀ hα₀ hstart Q hQ hconf
  · intro p
    exact ((DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth hS.smoothMetric p (K := interior (extChartAt I p).target) Subset.rfl).fderiv_snd
      (G := fun t y => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (t, y)) isOpen_interior (m := 0) (by simp)).continuousOn
  · intro p
    exact ((chartScalFun_smooth S hS p).fderiv_snd
      (G := fun t y => DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar t) y)
      isOpen_interior (m := 0) (by simp)).continuousOn

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_of_compact_action_sublevel [TopologicalSpace.MetrizableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x) (hend : α₀ b = y)
    (Q : Set M) (hQ : IsCompact Q)
    (hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α →
      α a = x → α b = y → lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b →
      MapsTo α (Icc a b) Q) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧ η b = y ∧
      MapsTo η (Icc a b) Q ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b = y →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b := by
  apply exists_lRegularizedMinC1_of_compact_action_sublevel_of_spatial_derivatives S hS T hab
    D.regular D.regular_subset hreg (fun r hr => hreg r (Ioo_subset_Icc_self hr))
    ?_ ?_ x y α₀ hα₀ hstart hend Q hQ hconf
  · intro p
    exact ((DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth hS.smoothMetric p (K := interior (extChartAt I p).target) Subset.rfl).fderiv_snd
      (G := fun t y => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (t, y)) isOpen_interior (m := 0) (by simp)).continuousOn
  · intro p
    exact ((chartScalFun_smooth S hS p).fderiv_snd
      (G := fun t y => DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar t) y)
      isOpen_interior (m := 0) (by simp)).continuousOn

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_of_action_lt_frontier_barrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b v μ B r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbv : b ≤ v)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hreg : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (hstart : α₀ a = x) (hend : α₀ b = y)
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    (hxK : x ∈ interior K)
    (hmetric : ∀ t ∈ Ioo a b, ∀ z ∈ K, ∀ w : TangentSpace I z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ t ∈ Ioo a b, ∀ z : M, -B ≤ S.scalar (T - t ^ 2) z)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (hseed : lRegularizedAction S T α₀ a b < μ * r ^ 2 / (2 * (b - a)) - 2 * B * v ^ 2 * (b - a)) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧ η b = y ∧
      MapsTo η (Icc a b) K ∧
      ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b = y →
        lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b  := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hconf : ∀ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α → α a = x → α b = y →
      lRegularizedAction S T α a b ≤ lRegularizedAction S T α₀ a b → MapsTo α (Icc a b) K := by
    intro α hα hαa _ hact
    by_contra hnot
    have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
      S hS.smoothMetric ⟨hS.scalarCont⟩ T a b hab.le α hα.contMDiffOn
      (fun t ht => D.regular_subset (hreg t ht))
    have hgap := lRegularizedAction_ge_of_leaves_closed_set S T α ha hbv hμ hB hr g hK.isClosed
      hα.contMDiffOn (hαa.symm ▸ hxK)
      (fun t ht hz => hmetric t ht (α t) hz (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α t))
      (fun t ht => hscalar t ht (α t)) hint (by simpa only [hαa] using hfront) hnot
    exact (not_lt_of_ge hgap) (hact.trans_lt hseed)
  exact exists_lRegularizedMinC1_of_compact_action_sublevel (I := I) (M := M)
    S hS T hab hreg x y α₀ hα₀ hstart hend K hK hconf

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_compact_ball_lRegularizedMinC1_of_action_lt
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbv : b ≤ v)
    (hreg : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.regular)
    (x : M) (g : SmoothRiemannianMetric I M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧ IsCompact (riemannianClosedBallOf g x r) ∧
      riemannianClosedBallOf g x r ⊆ U ∧ ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo a b, ∀ z : M, -B ≤ S.scalar (T - t ^ 2) z) →
      ∀ (y : M) (α₀ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I 1 α₀ → α₀ a = x → α₀ b = y →
      lRegularizedAction S T α₀ a b < μ * r ^ 2 / (2 * (b - a)) - 2 * B * v ^ 2 * (b - a) →
      ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η a = x ∧ η b = y ∧
        MapsTo η (Icc a b) (riemannianClosedBallOf g x r) ∧
        ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ a = x → δ b = y →
          lRegularizedAction S T η a b ≤ lRegularizedAction S T δ a b  := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨r, hr, hK, hKU⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g x hU
  let J := (fun t : ℝ => T - t ^ 2) '' Icc a b
  have hJ : IsCompact J := isCompact_Icc.image (continuous_const.sub (continuous_id.pow 2))
  have hJD : J ⊆ D.carrier := by rintro _ ⟨t, ht, rfl⟩; exact D.regular_subset (hreg t ht)
  obtain ⟨μ, hμ, hmetric⟩ := hS.smoothMetric.metric_lower_on_compact_time hJ hJD hK g
  refine ⟨r, μ, hr, hμ, hK, hKU, ?_⟩
  intro B hB hscalar y α₀ hα₀ hstart hend hseed
  apply exists_lRegularizedMinC1_of_action_lt_frontier_barrier S hS T ha hab hbv hμ.le hB hr.le
    hreg x y α₀ hα₀ hstart hend g hK (mem_interior_riemannianClosedBallOf g x hr)
    (fun t ht z hz w => hmetric (T - t ^ 2) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ z hz w)
    hscalar ?_ hseed
  intro z hz
  rw [riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf g x hz]

end DifferentialGeometry.RicciFlow.Perelman
