module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Compactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.ActionDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Coercivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Integrability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveCompactness
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open scoped ENNReal _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] in
theorem lAction_subseq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real) (gRef : SmoothRiemannianMetric I M)
    (a b A : Real) (hab : a ≤ b)
    (htime : Set.Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ Set.Icc t0 t1)
    (alpha : Nat → Real → M)
    (halpha : ∀ n, ContMDiffOn 𝓘(Real, Real) I 1 (alpha n) (Set.Icc a b))
    (hE : ∀ n, IntegrableOn
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) (Set.Icc a b))
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A) :
    ∃ (phi : Nat → Nat) (g : C(Set.Icc a b, M)),
      StrictMono phi ∧
        TendstoUniformly
          (fun n (s : Set.Icc a b) ↦ alpha (phi n) s.1) g atTop := by
  classical
  obtain ⟨c, C, hc, hbudget⟩ :=
    exists_curveEnergy_le_of_lRegularizedAction_le (I := I) S hS T t0 t1 gRef a b A hab htime hback
  let B : Real := (2 / c) * (A - C * (b - a))
  have href (n : Nat) : IntervalIntegrable
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hab] using hE n
  have henergy (n : Nat) :
      curveEnergy (I := I) gRef (alpha n) a b ≤ B := by
    exact hbudget (alpha n) (href n) (hLag n) (hact n)
  exact exists_strictMono_tendstoUniformly_of_curveEnergy_le (I := I)
    gRef a b B alpha halpha henergy Set.univ isCompact_univ (fun _ _ ↦ Set.mem_univ _)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] in
theorem lAction_subseq_fix
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real) (gRef : SmoothRiemannianMetric I M)
    (a b A : Real) (hab : a ≤ b)
    (htime : Set.Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ Set.Icc t0 t1)
    (alpha : Nat → Real → M)
    (halpha : ∀ n, ContMDiffOn 𝓘(Real, Real) I 1 (alpha n) (Set.Icc a b))
    (hE : ∀ n, IntegrableOn
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) (Set.Icc a b))
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (x y : M) (hfixa : ∀ n, alpha n a = x)
    (hfixb : ∀ n, alpha n b = y) :
    ∃ (phi : Nat → Nat) (g : C(Set.Icc a b, M)),
      StrictMono phi ∧
        TendstoUniformly
          (fun n (s : Set.Icc a b) ↦ alpha (phi n) s.1) g atTop ∧
        g ⟨a, le_rfl, hab⟩ = x ∧ g ⟨b, hab, le_rfl⟩ = y := by
  obtain ⟨phi, g, hphi, hconv⟩ :=
    lAction_subseq (I := I) S hS T t0 t1 gRef a b A hab htime hback
      alpha halpha hE hLag hact
  refine ⟨phi, g, hphi, hconv, ?_, ?_⟩
  · have hlim := hconv.tendsto_at (⟨a, le_rfl, hab⟩ : Set.Icc a b)
    have hlim' : Tendsto (fun _ : Nat ↦ x) atTop
        (𝓝 (g ⟨a, le_rfl, hab⟩)) := by
      simpa only [hfixa] using hlim
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  · have hlim := hconv.tendsto_at (⟨b, hab, le_rfl⟩ : Set.Icc a b)
    have hlim' : Tendsto (fun _ : Nat ↦ y) atTop
        (𝓝 (g ⟨b, hab, le_rfl⟩)) := by
      simpa only [hfixb] using hlim
    exact tendsto_nhds_unique hlim' tendsto_const_nhds

variable {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
  [FiniteDimensional Real F]
variable {HF : Type uH} [TopologicalSpace HF]
variable {J : ModelWithCorners Real F HF} [J.Boundaryless]
variable {N : Type u} [UniformSpace N] [ChartedSpace HF N]
  [IsManifold J ∞ N] [CompactSpace N]
variable {D' : Analysis.TimeInterval.RealTimeInterval}

private theorem lChartKin_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := J) (M := N) D' (S.family D').metric)
    (hSc : ScalarContinuousOn (I := J) (M := N) S D')
    (T a b : Real) (hab : a ≤ b)
    (p : N) (alpha : Nat → Real → N)
    (u : Nat → timeH1 F (b - a))
    (hsrc : ∀ n, MapsTo (alpha n) (Icc a b) (chartAt HF p).source)
    (hrep : ∀ n, EqOn (u n).toFun
      (fun r ↦ extChartAt J p (alpha n (a + r))) (Icc (0 : Real) (b - a)))
    {A : Real} (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D'.regular) :
    ∃ B : Real, ∀ n,
      (∫ r in (0 : Real)..b - a, (1 / 2 : Real) * inner Real
        (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := J) (S.family D') p
          (T - (a + r) ^ 2, (u n).toFun r) ((u n).deriv r))
        ((u n).deriv r)) ≤ B := by
  let kin : Nat → Real := fun n ↦ ∫ s in a..b, (1 / 2 : Real) *
    (S.metric (T - s ^ 2)).inner (alpha n s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (alpha n) s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (alpha n) s)
  let pot : Nat → Real := fun n ↦
    ∫ s in a..b, 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha n s)
  have hcont (n : Nat) : ContinuousOn (alpha n) (Icc a b) :=
    curve_cont_local J p (alpha n) (u n) hab (hsrc n) (hrep n)
  have hcarrier : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D'.carrier :=
    fun s hs ↦ D'.regular_subset (hreg s hs)
  have hkinInt (n : Nat) : IntervalIntegrable
      (fun s ↦ (1 / 2 : Real) *
        (S.metric (T - s ^ 2)).inner (alpha n s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (alpha n) s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (alpha n) s)) volume a b :=
    intervalIntegrable_lKinetic_of_chartH1 S hMet T (alpha n) p a b hab (u n)
      (hsrc n) (hrep n) hreg
  have hpotInt (n : Nat) : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha n s)) volume a b :=
    lScalar_int (I := J) S hSc T a b (alpha n) (by
      simpa only [uIcc_of_le hab] using hcarrier) (by
      simpa only [uIcc_of_le hab] using hcont n)
  have hsplit (n : Nat) :
      lRegularizedAction S T (alpha n) a b = kin n + pot n := by
    simpa only [lRegularizedAction, lRegularizedLagrangian, kin, pot] using
      intervalIntegral.integral_add (hkinInt n) (hpotInt n)
  obtain ⟨C, hC⟩ := exists_uniform_lower_bound_lRegularizedPotential (I := J) S hSc T a b (by
    simpa only [uIcc_of_le hab] using hcarrier)
  have hpotLower (n : Nat) : C * (b - a) ≤ pot n := by
    have hmono := intervalIntegral.integral_mono_on hab
      intervalIntegrable_const (hpotInt n) (fun s hs ↦
        hC s (by simpa only [uIcc_of_le hab] using hs) (alpha n s))
    rw [intervalIntegral.integral_const] at hmono
    simpa only [pot, smul_eq_mul, mul_comm] using hmono
  refine ⟨A - C * (b - a), fun n ↦ ?_⟩
  have hkinBound : kin n ≤ A - C * (b - a) := by
    have ha := hact n
    rw [hsplit n] at ha
    linarith [ha, hpotLower n]
  have heq :
      (∫ r in (0 : Real)..b - a, (1 / 2 : Real) * inner Real
        (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := J) (S.family D') p
          (T - (a + r) ^ 2, (u n).toFun r) ((u n).deriv r))
        ((u n).deriv r)) = kin n := by
    simpa only [kin, smul_apply, real_inner_smul_left] using
      (lKinetic_eq_chart_integral S T (alpha n) p a b hab (u n)
        (hsrc n) (hrep n)).symm
  rw [heq]
  exact hkinBound

theorem lChartH1_subseq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := J) (M := N) D' (S.family D').metric)
    (hSc : ScalarContinuousOn (I := J) (M := N) S D')
    (T a b : Real) (hab : a ≤ b)
    (p : N) (alpha : Nat → Real → N)
    (u : Nat → timeH1 F (b - a))
    (hsrc : ∀ n, MapsTo (alpha n) (Icc a b) (chartAt HF p).source)
    (hrep : ∀ n, EqOn (u n).toFun
      (fun r ↦ extChartAt J p (alpha n (a + r))) (Icc (0 : Real) (b - a)))
    {K : Set F} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt J p).target)
    (huK : ∀ n (r : Icc (0 : Real) (b - a)), (u n).toFun r.1 ∈ K)
    {A : Real} (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D'.regular) :
    ∃ (phi : Nat → Nat) (uLim : timeH1 F (b - a)),
      StrictMono phi ∧
        (∀ z : timeL2 F (b - a),
          Tendsto (fun n ↦ inner Real (u (phi n)).deriv z) atTop
            (nhds (inner Real uLim.deriv z))) ∧
        TendstoUniformly
          (fun n (r : Icc (0 : Real) (b - a)) ↦ (u (phi n)).toFun r.1)
          (fun r ↦ uLim.toFun r.1) atTop := by
  obtain ⟨B, hchart⟩ := lChartKin_bound (J := J) S hMet hSc T a b hab
    p alpha u hsrc hrep hact hreg
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hτc : ContinuousOn (fun r : Real ↦ T - (a + r) ^ 2)
      (Icc (0 : Real) (b - a)) :=
    (continuous_const.sub ((continuous_const.add continuous_id).pow 2)).continuousOn
  have hτregularity : MapsTo (fun r : Real ↦ T - (a + r) ^ 2)
      (Icc (0 : Real) (b - a)) D'.regular := by
    intro r hr
    exact hreg (a + r) ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  exact DifferentialGeometry.Geometry.Operator.Family.Gram.chartH1_subseq (I := J) hMet p hba
    (fun r : Real ↦ T - (a + r) ^ 2) hτc hτregularity hKc hKchart u huK hchart

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
theorem lAction_chart_lsc
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real) (gRef : SmoothRiemannianMetric I M)
    (a b A : Real) (hab : a ≤ b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (alpha : Nat → Real → M)
    (halpha : ∀ n, ContMDiffOn 𝓘(Real, Real) I 1 (alpha n) (Icc a b))
    (hE : ∀ n, IntegrableOn
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) (Icc a b))
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (x y : M) (hfixa : ∀ n, alpha n a = x)
    (hfixb : ∀ n, alpha n b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ (m : Nat) (t : Fin (m + 1) → Real) (p : Fin m → M)
      (chi : Nat → Nat) (gamma : Real → M)
      (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      StrictMono chi ∧ Continuous gamma ∧ gamma a = x ∧ gamma b = y ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha (chi n) s.1)
        (fun s ↦ gamma s.1) atTop ∧
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      (∀ i, EqOn (uLim i).toFun
        (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∑ i : Fin m, (
        (∫ r in (0 : Real)..partitionIntervalLength t i, (1 / 2 : Real) * inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) (p i)
            (T - (t i.castSucc + r) ^ 2, (uLim i).toFun r)
            ((uLim i).deriv r)) ((uLim i).deriv r)) +
        (∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s)))) ≤
        liminf (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) atTop := by
  have hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric :=
    hS.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := M) S D :=
    ⟨hS.scalarCont⟩
  obtain ⟨phi0, g, hphi0, hconv0, hga, hgb⟩ :=
    lAction_subseq_fix (I := I) S hS T t0 t1 gRef a b A hab htime hback
      alpha halpha hE hLag hact x y hfixa hfixb
  let gamma : Real → M := Set.IccExtend hab g
  have hgamma : Continuous gamma := by
    dsimp only [gamma, Set.IccExtend, Function.comp_apply]
    exact g.continuous.comp continuous_projIcc
  have hgamma_eq (s : Icc a b) : gamma s.1 = g s := by
    exact Set.IccExtend_of_mem hab g s.2
  have hga' : gamma a = x := by
    rw [hgamma_eq ⟨a, le_rfl, hab⟩]
    exact hga
  have hgb' : gamma b = y := by
    rw [hgamma_eq ⟨b, hab, le_rfl⟩]
    exact hgb
  have hconvG : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha (phi0 n) s.1)
      (fun s ↦ gamma s.1) atTop := by
    convert hconv0 using 1
    funext s
    exact hgamma_eq s
  obtain ⟨q, hq0, hqmono, ⟨m, hqm⟩, hpieces⟩ :=
    DifferentialGeometry.Topology.Manifold.CurveChart.exists_compact_chart_subdivision (H := H) hab
      hgamma.continuousOn
  let t : Fin (m + 1) → Real := fun i ↦ (q i).1
  have htmono : Monotone t := fun i j hij ↦
    hqmono hij
  have ht0 : t 0 = a := by
    exact congrArg Subtype.val hq0
  have htlast : t (Fin.last m) = b := by
    exact congrArg Subtype.val (hqm m le_rfl)
  choose p Kman hKc hKsrc hgammaK using fun i : Fin m ↦ hpieces i
  obtain ⟨N, K, u, hKc', hKchart, hsrc, hrep, huK⟩ :=
    exists_chartH1_coordinates_with_compact_range_of_tendstoUniformly (I := I) a b t htmono ht0 htlast p Kman hKc hKsrc
      gamma hgamma.continuousOn (fun i ↦ hgammaK i)
      (fun n ↦ alpha (phi0 n)) (fun n ↦ halpha (phi0 n)) hconvG
  let beta : Nat → Real → M := fun n ↦ alpha (phi0 (n + N))
  have hLagBeta : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (beta n)) volume a b :=
    fun n ↦ hLag _
  have hactBeta : ∀ n, lRegularizedAction S T (beta n) a b ≤ A :=
    fun n ↦ hact _
  obtain ⟨psi, uLim, hpsi, hdu, hu⟩ :=
    exists_chartH1_weakly_convergent_subsequence_of_lRegularizedAction_le S hMet hSc T a b t htmono ht0 htlast p beta hLagBeta
      u (fun i n ↦ by simpa only [beta, Nat.add_comm] using hsrc i n)
      (fun i n ↦ by simpa only [beta, Nat.add_comm] using hrep i n)
      K hKc' hKchart (fun i n r ↦ by
        simpa only [beta, Nat.add_comm] using huK i n r)
      hactBeta hreg
  let chi : Nat → Nat := fun n ↦ phi0 (psi n + N)
  have hpsiN : StrictMono (fun n ↦ psi n + N) := fun i j hij ↦
    by simpa only [Nat.add_comm] using add_lt_add_right (hpsi hij) N
  have hchi : StrictMono chi := hphi0.comp hpsiN
  have hconv : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha (chi n) s.1)
      (fun s ↦ gamma s.1) atTop := by
    intro V hV
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hconvG V hV)
    filter_upwards [hpsi.tendsto_atTop.eventually (eventually_ge_atTop k)]
      with n hn
    exact hk (psi n + N) (hn.trans (Nat.le_add_right _ _))
  have hsrc' (i : Fin m) (n : Nat) : MapsTo (alpha (chi n))
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    simpa only [chi, beta, Nat.add_comm] using hsrc i (psi n)
  have hrep' (i : Fin m) (n : Nat) : EqOn (u i (psi n)).toFun
      (fun r ↦ extChartAt I (p i) (alpha (chi n) (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    simpa only [chi, beta, Nat.add_comm] using hrep i (psi n)
  have huK' (i : Fin m) (n : Nat) (r : Icc (0 : Real) (partitionIntervalLength t i)) :
      (u i (psi n)).toFun r.1 ∈ K i := by
    simpa only [beta, Nat.add_comm] using huK i (psi n) r
  have hgammaSource (i : Fin m) : MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source :=
    (hgammaK i).mono_right (interior_subset.trans (hKsrc i))
  have hlimRep (i : Fin m) : EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    intro r hr
    have hseg : t i.castSucc ≤ t i.succ :=
      htmono Fin.castSucc_lt_succ.le
    have hpoint : Tendsto (fun n ↦ alpha (chi n) (t i.castSucc + r)) atTop
        (nhds (gamma (t i.castSucc + r))) := by
      have hsub : t i.castSucc + r ∈ Icc a b := by
        have hleft : a ≤ t i.castSucc := by
          rw [← ht0]
          exact htmono (Fin.zero_le _)
        have hright : t i.succ ≤ b := by
          rw [← htlast]
          exact htmono (Fin.le_last _)
        change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
        exact ⟨by linarith [hleft, hr.1], by linarith [hr.2, hright]⟩
      exact hconv.tendsto_at ⟨t i.castSucc + r, hsub⟩
    have hrpiece : t i.castSucc + r ∈ Icc (t i.castSucc) (t i.succ) := by
      change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let rsub : Icc (0 : Real) (partitionIntervalLength t i) := ⟨r, hr⟩
    have hExtSource : gamma (t i.castSucc + r) ∈ (extChartAt I (p i)).source := by
      rw [extChartAt_source]
      exact hgammaSource i hrpiece
    have hchart : Tendsto (fun n ↦
        extChartAt I (p i) (alpha (chi n) (t i.castSucc + r))) atTop
        (nhds (extChartAt I (p i) (gamma (t i.castSucc + r)))) := by
      apply (continuousAt_extChartAt' (I := I) hExtSource).tendsto.comp hpoint
    have huPoint := (hu i).tendsto_at rsub
    have huChart : Tendsto (fun n ↦
        extChartAt I (p i) (alpha (chi n) (t i.castSucc + r))) atTop
        (nhds ((uLim i).toFun r)) := by
      apply huPoint.congr'
      filter_upwards with n
      exact hrep' i n rsub.2
    exact tendsto_nhds_unique huChart hchart
  have hactBound : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ hact (chi n))
  have hlsc := lRegularizedAction_fin_lsc S hMet hSc T a b t htmono ht0 htlast p
    (fun n ↦ alpha (chi n)) gamma (fun i n ↦ u i (psi n))
    hsrc' hrep' K hKc' hKchart huK' uLim
    (fun i ↦ by
      intro V hV
      exact (hu i V hV))
    (fun i z ↦ by simpa only using hdu i z)
    hconv hactBound hreg
  exact ⟨m, t, p, chi, gamma, uLim, hchi, hgamma, hga', hgb', hconv,
    htmono, ht0, htlast, hgammaSource, hlimRep, hlsc⟩

omit [NeZero (Module.finrank Real E)] in
theorem lAction_liminf
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real) (gRef : SmoothRiemannianMetric I M)
    (a b A : Real) (hab : a ≤ b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (alpha : Nat → Real → M)
    (halpha : ∀ n, ContMDiffOn 𝓘(Real, Real) I 1 (alpha n) (Icc a b))
    (hE : ∀ n, IntegrableOn
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) (Icc a b))
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (x y : M) (hfixa : ∀ n, alpha n a = x)
    (hfixb : ∀ n, alpha n b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ (chi : Nat → Nat) (gamma : Real → M),
      StrictMono chi ∧ Continuous gamma ∧ gamma a = x ∧ gamma b = y ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha (chi n) s.1)
        (fun s ↦ gamma s.1) atTop ∧
      lRegularizedAction S T gamma a b ≤
        liminf (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) atTop := by
  obtain ⟨m, t, p, chi, gamma, uLim, hchi, hgamma, hga, hgb, hconv,
      htmono, ht0, htlast, hsrc, hrep, hchart⟩ :=
    lAction_chart_lsc (I := I) S hS T t0 t1 gRef a b A hab htime hback
      alpha halpha hE hLag hact x y hfixa hfixb hreg
  have hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric :=
    hS.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := M) S D :=
    ⟨hS.scalarCont⟩
  refine ⟨chi, gamma, hchi, hgamma, hga, hgb, hconv, ?_⟩
  rw [lRegularizedAction_chart S hMet hSc T a b t htmono ht0 htlast p gamma uLim
    hsrc hrep hreg]
  exact hchart

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
theorem exists_lRegularizedMinC1
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real)
    (a b : Real) (hab : a ≤ b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h0a : alpha0 a = x) (h0b : alpha0 b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ (gamma : Real → M) (m : Nat) (t : Fin (m + 1) → Real)
      (p : Fin m → M) (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
      (beta : Nat → Real → M)
      (u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i)),
      Continuous gamma ∧ gamma a = x ∧ gamma b = y ∧
        lRegularizedAction S T gamma a b = lRegularizedCostC1 S T a b x y ∧
        (∀ delta : Real → M,
          ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
          delta a = x → delta b = y →
          lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) ∧
        Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
        (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
          (chartAt H (p i)).source) ∧
        (∀ i, EqOn (uLim i).toFun
        (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
          (Icc (0 : Real) (partitionIntervalLength t i))) ∧
        (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (beta n)) ∧
        (∀ n, beta n a = x) ∧ (∀ n, beta n b = y) ∧
        (∀ i n, MapsTo (beta n) (Icc (t i.castSucc) (t i.succ))
          (chartAt H (p i)).source) ∧
        (∀ i n, EqOn (u i n).toFun
          (fun r ↦ extChartAt I (p i) (beta n (t i.castSucc + r)))
          (Icc (0 : Real) (partitionIntervalLength t i))) ∧
        (∀ i, Tendsto (u i) atTop (nhds (uLim i))) ∧
        TendstoUniformly
          (fun n (s : Icc a b) ↦ beta n s.1)
          (fun s ↦ gamma s.1) atTop ∧
        Tendsto (fun n ↦ lRegularizedAction S T (beta n) a b) atTop
          (nhds (lRegularizedAction S T gamma a b)) := by
  classical
  let costs : Set Real := {r : Real | ∃ alpha : Real → M,
    ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
      alpha a = x ∧ alpha b = y ∧ lRegularizedAction S T alpha a b = r}
  have hcosts : costs.Nonempty := by
    refine ⟨lRegularizedAction S T alpha0 a b, alpha0, halpha0, h0a, h0b, rfl⟩
  have hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric :=
    hS.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  let gRef : SmoothRiemannianMetric I M := S.metric t0
  obtain ⟨c, C, hc, hcoerc⟩ :=
    exists_lRegularizedAction_coercivity_constants (I := I) S hS T t0 t1 gRef a b hab htime hback
  have hcosts_bdd : BddBelow costs := by
    refine ⟨C * (b - a), ?_⟩
    intro r hr
    obtain ⟨alpha, halpha, _ha, _hb, rfl⟩ := hr
    have hE := by
      simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using
        DifferentialGeometry.Geometry.Metric.Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn
          (g := gRef) (gamma := alpha) (a := a) (b := b)
          (hgamma := halpha.contMDiffOn)
    have href : IntervalIntegrable
        (fun s ↦ gRef.inner (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) volume a b := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le hab, DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using hE
    have hLag := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a b hab alpha
      halpha.contMDiffOn hreg
    have hkin : 0 ≤ ∫ s in a..b, (c / 2) *
        gRef.inner (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
      apply intervalIntegral.integral_nonneg hab
      intro s _hs
      apply mul_nonneg (div_nonneg hc.le (by norm_num))
      let velocity := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
      rcases eq_or_ne velocity 0 with hvel | hvel
      · simp only [velocity, hvel, map_zero]
        exact le_rfl
      · exact (gRef.pos (alpha s) velocity hvel).le
    linarith [hcoerc alpha href hLag]
  obtain ⟨v, _hvanti, hvlim, hv⟩ :=
    exists_seq_tendsto_sInf hcosts hcosts_bdd
  choose alpha halpha hfixa hfixb hval using fun n ↦ hv n
  have hE (n : Nat) : IntegrableOn
      (fun s ↦ gRef.inner (alpha n s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)) (Icc a b) :=
    DifferentialGeometry.Geometry.Metric.Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn
      (I := I) (g := gRef) (gamma := alpha n) (a := a) (b := b)
      (hgamma := (halpha n).contMDiffOn)
  have hLag (n : Nat) : IntervalIntegrable
      (lRegularizedLagrangian S T (alpha n)) volume a b :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a b hab (alpha n)
      (halpha n).contMDiffOn hreg
  have hact (n : Nat) : lRegularizedAction S T (alpha n) a b ≤ v 0 := by
    rw [hval n]
    exact _hvanti (Nat.zero_le n)
  obtain ⟨m, t, p, chi, gamma, uLim, hchi, hgamma, hga, hgb, _hconv,
      htmono, ht0, htlast, hsrc, hrep, hlsc⟩ :=
    lAction_chart_lsc (I := I) S hS T t0 t1 gRef a b (v 0) hab htime
      hback alpha (fun n ↦ (halpha n).contMDiffOn) hE hLag hact
      x y hfixa hfixb hreg
  have hsubseq : Tendsto
      (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) atTop
      (nhds (sInf costs)) := by
    have h := hvlim.comp hchi.tendsto_atTop
    exact h.congr' (Eventually.of_forall fun n ↦ (hval (chi n)).symm)
  have hupper : lRegularizedAction S T gamma a b ≤ sInf costs := by
    have hraw : lRegularizedAction S T gamma a b ≤
        liminf (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) atTop := by
      rw [lRegularizedAction_chart S hMet hSc T a b t htmono ht0 htlast p gamma
        uLim hsrc hrep hreg]
      exact hlsc
    simpa only [hsubseq.liminf_eq] using hraw
  obtain ⟨beta, u, hbeta, hbetaa, hbetab, hsrcBeta, hrepBeta, hu,
      huniformBeta, hbetaAct⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p gamma
      uLim hsrc hrep hreg
  have hlower : sInf costs ≤ lRegularizedAction S T gamma a b := by
    apply ge_of_tendsto hbetaAct
    exact Eventually.of_forall fun n ↦ csInf_le hcosts_bdd
      ⟨beta n, hbeta n, (hbetaa n).trans hga, (hbetab n).trans hgb, rfl⟩
  have heq : lRegularizedAction S T gamma a b = lRegularizedCostC1 S T a b x y := by
    change lRegularizedAction S T gamma a b = sInf costs
    exact le_antisymm hupper hlower
  refine ⟨gamma, m, t, p, uLim, beta, u, hgamma, hga, hgb, heq, ?_, htmono,
    ht0, htlast, hsrc, hrep, hbeta, ?_, ?_, hsrcBeta, hrepBeta, hu,
    huniformBeta, hbetaAct⟩
  · intro delta hdelta hda hdb
    rw [heq]
    change sInf costs ≤ lRegularizedAction S T delta a b
    exact csInf_le hcosts_bdd ⟨delta, hdelta, hda, hdb, rfl⟩
  · intro n
    simpa only [hga] using hbetaa n
  · intro n
    simpa only [hgb] using hbetab n

omit [NeZero (Module.finrank Real E)] in
theorem lRegularizedCostC1_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real) (a b : Real) (hab : a ≤ b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha : Real → M)
    (halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha)
    (hxa : alpha a = x) (hyb : alpha b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    lRegularizedCostC1 S T a b x y ≤ lRegularizedAction S T alpha a b := by
  obtain ⟨gamma, _, _, _, _, _, _, _, _, _, heq, hmin, _⟩ :=
    exists_lRegularizedMinC1 (I := I) S hS T t0 t1 a b hab htime hback x y alpha
      halpha hxa hyb hreg
  rw [← heq]
  exact hmin alpha halpha hxa hyb

end DifferentialGeometry.RicciFlow.Perelman
