import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.BallEstimate.EndpointControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.BallEstimate.SourceTailControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exp_quarter_le {x : Real} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    Real.exp x ≤ 4 / 3 := by
  calc
    Real.exp x ≤ 1 / (1 - x) :=
      Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    _ ≤ 4 / 3 := by
      apply (div_le_iff₀ (by linarith)).2
      nlinarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lRedLen_scale
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : RealTimeInterval}
    (S : SolutionOn (I := J) (M := N) D') (hS : IsSolutionOn (I := J) S)
    (time : RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          ∀ Z : TangentSpace J B.center,
            Real.sqrt ((S.base.metric (time : Real)).inner B.center Z Z) ≤
                1 / (8 * Real.sqrt eps) →
              Z ∈ lInjDomain S (time : Real) B.center (eps * B.radius ^ 2) →
                -((Module.finrank Real F : Real) ^ 2 * eps) ≤
                  redLength S (time : Real) B.center
                    (lExp S (time : Real) B.center Z (eps * B.radius ^ 2))
                    (eps * B.radius ^ 2) := by
  obtain ⟨epsR, hepsR, hrange⟩ :=
    lRegularizedRange_scale (J := J) S hS time hrho hreg
  let eps₀ : Real := min epsR 1
  have heps₀ : 0 < eps₀ := lt_min hepsR zero_lt_one
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB Z hZ hZinj
  have hepsR' : eps ≤ epsR := heps₀.trans (min_le_left epsR 1)
  have heps1 : eps ≤ 1 := heps₀.trans (min_le_right epsR 1)
  have h := redLength_lExp_ge_of_range_subset_flowMetricBall
    S hS time heps heps1 B hB Z hZinj
    (fun s hs => (hrange eps heps hepsR' B hBrho hB Z hZ s hs).2)
  have hn : 0 ≤ (Module.finrank Real F : Real) ^ 2 * eps :=
    mul_nonneg (sq_nonneg _) heps.le
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lRedDen_scale
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : RealTimeInterval}
    (S : SolutionOn (I := J) (M := N) D') (hS : IsSolutionOn (I := J) S)
    (time : RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          ∀ Z : TangentSpace J B.center,
            Real.sqrt ((S.base.metric (time : Real)).inner B.center Z Z) ≤
                1 / (8 * Real.sqrt eps) →
              Z ∈ lInjDomain S (time : Real) B.center (eps * B.radius ^ 2) →
                redDensity S (time : Real) B.center
                    (lExp S (time : Real) B.center Z (eps * B.radius ^ 2))
                    (eps * B.radius ^ 2) ≤
                  Real.exp
                    ((Module.finrank Real F : Real) ^ 2 * eps -
                      ((Module.finrank Real F : Real) / 2) *
                        Real.log (eps * B.radius ^ 2) -
                      ((Module.finrank Real F : Real) / 2) *
                        Real.log (4 * Real.pi)) := by
  obtain ⟨eps₀, heps₀, hlen⟩ :=
    lRedLen_scale (J := J) S hS time hrho hreg
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB Z hZ hZinj
  exact redDensity_le_of_redLength_ge S (time : Real) B.center
    (lExp S (time : Real) B.center Z (eps * B.radius ^ 2)) (eps * B.radius ^ 2)
    ((Module.finrank Real F : Real) ^ 2 * eps)
    (hlen eps heps heps₀ B hBrho hB Z hZ hZinj)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem source_norm_sublevel_measurable
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (R : Real) :
    MeasurableSet
      {Z : E | Real.sqrt ((S.base.metric T).inner x Z Z) ≤ R} := by
  apply measurableSet_le
  · fun_prop
  · fun_prop

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem source_norm_superlevel_measurable
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (R : Real) :
    MeasurableSet
      {Z : E | R < Real.sqrt ((S.base.metric T).inner x Z Z)} := by
  apply measurableSet_lt measurable_const
  fun_prop

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lReducedJacobian_ball_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (time : RealTimeInterval.FlowTime D) {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          let tau := eps * B.radius ^ 2
          let c := Real.exp
            ((Module.finrank Real E : Real) ^ 2 * eps -
              ((Module.finrank Real E : Real) / 2) * Real.log tau -
              ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
          (∫⁻ Z : E in
              lInjDomain S (time : Real) B.center tau ∩
                {Z | Real.sqrt
                  ((S.base.metric (time : Real)).inner B.center Z Z) ≤
                    1 / (8 * Real.sqrt eps)},
              ENNReal.ofReal
                (lReducedJacobian S (time : Real) B.center Z tau *
                  lSourceDensity S (time : Real) B.center)
                ∂(modelHaar (E := E))) ≤
            ENNReal.ofReal c *
              riemannianVolumeMeasure (I := I) (M := M)
                (S.base.metric ((time : Real) - tau)) B.set := by
  obtain ⟨epsD, hepsD, hden⟩ :=
    lRedDen_scale (J := I) S hS time hrho hreg
  obtain ⟨epsE, hepsE, hend⟩ :=
    lExp_scale_ball (J := I) S hS time hrho hreg
  let eps₀ : Real := min epsD epsE
  have heps₀ : 0 < eps₀ := lt_min hepsD hepsE
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB
  dsimp only
  let tau : Real := eps * B.radius ^ 2
  let c : Real := Real.exp
    ((Module.finrank Real E : Real) ^ 2 * eps -
      ((Module.finrank Real E : Real) / 2) * Real.log tau -
      ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
  let U : Set E := lInjDomain S (time : Real) B.center tau
  let A : Set E := U ∩
    {Z | Real.sqrt ((S.base.metric (time : Real)).inner B.center Z Z) ≤
      1 / (8 * Real.sqrt eps)}
  have hepsD' : eps ≤ epsD := heps₀.trans (min_le_left epsD epsE)
  have hepsE' : eps ≤ epsE := heps₀.trans (min_le_right epsD epsE)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact mul_pos heps (sq_pos_of_pos B.radius_pos)
  have hnormMeas : MeasurableSet
      {Z : E | Real.sqrt
        ((S.base.metric (time : Real)).inner B.center Z Z) ≤
          1 / (8 * Real.sqrt eps)} := by
    exact source_norm_sublevel_measurable S (time : Real) B.center
      (1 / (8 * Real.sqrt eps))
  have hAmeas : MeasurableSet A := by
    exact (lInj_isOpen S hS (time : Real) B.center tau).measurableSet.inter hnormMeas
  apply lintegral_lReducedJacobian_mul_source_le
    S hS (time : Real) B.center htau A B.set hAmeas inter_subset_left c
  · intro Z hZA
    simpa only [tau] using hend eps heps hepsE' B hBrho hB Z hZA.2
  · intro Z hZA
    simpa only [c, tau] using hden eps heps hepsD' B hBrho hB Z hZA.2 hZA.1

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem ballVol_move_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (time : RealTimeInterval.FlowTime D) {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho →
          riemannianVolumeMeasure (I := I) (M := M)
              (S.base.metric ((time : Real) - eps * B.radius ^ 2)) B.set ≤
            ENNReal.ofReal
                (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
              B.volume := by
  obtain ⟨A, hA, hmetric⟩ :=
    lMetric_scale (I := I) S hS (time : Real) hrho hreg
  let eps₀ : Real := min 1 (1 / (8 * (A * rho ^ 2 + 1)))
  have hden : 0 < A * rho ^ 2 + 1 := by
    nlinarith [mul_nonneg hA (sq_nonneg rho)]
  have heps₀ : 0 < eps₀ :=
    lt_min zero_lt_one (one_div_pos.mpr (mul_pos (by norm_num) hden))
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho
  have heps1 : eps ≤ 1 := heps₀.trans (min_le_left 1 _)
  have hepsM : eps ≤ 1 / (8 * (A * rho ^ 2 + 1)) :=
    heps₀.trans (min_le_right 1 _)
  let Q : Real := Real.exp (2 * A * eps * B.radius ^ 2)
  have hQpos : 0 < Q := Real.exp_pos _
  have harg0 : 0 ≤ 2 * A * eps * B.radius ^ 2 := by positivity
  have harg : 2 * A * eps * B.radius ^ 2 ≤ 1 / 4 := by
    have hrad : B.radius ^ 2 ≤ rho ^ 2 :=
      (sq_le_sq₀ B.radius_pos.le hrho.le).2 hBrho
    have hscale : eps * (A * rho ^ 2 + 1) ≤ 1 / 8 := by
      apply (le_div_iff₀ (by norm_num : 0 < (8 : Real))).2
      calc
        eps * (A * rho ^ 2 + 1) * 8 = eps * (8 * (A * rho ^ 2 + 1)) := by ring
        _ ≤ (1 / (8 * (A * rho ^ 2 + 1))) *
            (8 * (A * rho ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_right hepsM (by positivity)
        _ = 1 := by field_simp [hden.ne']
    have hAr : A * B.radius ^ 2 ≤ A * rho ^ 2 :=
      mul_le_mul_of_nonneg_left hrad hA
    calc
      2 * A * eps * B.radius ^ 2 = 2 * eps * (A * B.radius ^ 2) := by ring
      _ ≤ 2 * eps * (A * rho ^ 2) := by
        exact mul_le_mul_of_nonneg_left hAr (mul_nonneg (by norm_num) heps.le)
      _ ≤ 2 * (eps * (A * rho ^ 2 + 1)) := by
        have hAρ : A * rho ^ 2 ≤ A * rho ^ 2 + 1 := by linarith
        calc
          2 * eps * (A * rho ^ 2) ≤ 2 * eps * (A * rho ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hAρ (mul_nonneg (by norm_num) heps.le)
          _ = 2 * (eps * (A * rho ^ 2 + 1)) := by ring
      _ ≤ 1 / 4 := by linarith
  have hQle : Q ≤ 4 / 3 := by
    exact exp_quarter_le harg0 harg
  have ht : (time : Real) - eps * B.radius ^ 2 ∈
      Icc ((time : Real) - eps * B.radius ^ 2) (time : Real) :=
    ⟨le_rfl, sub_le_self _ (mul_nonneg heps.le (sq_nonneg B.radius))⟩
  have hcomp : ∀ x : M, ∀ v : TangentSpace I x,
      (S.base.metric ((time : Real) - eps * B.radius ^ 2)).inner x v v ≤
        Q * (S.base.metric (time : Real)).inner x v v := by
    intro x v
    simpa only [Q] using
      (hmetric eps heps.le heps1 B.radius B.radius_pos hBrho
        ((time : Real) - eps * B.radius ^ 2) ht x v).2
  have hmeasure := volumeMeasure_le (I := I) (M := M)
    (S.base.metric (time : Real))
    (S.base.metric ((time : Real) - eps * B.radius ^ 2)) hQpos hcomp
  have hfactor : ENNReal.ofReal
      (Real.sqrt (Q ^ Module.finrank Real E)) ≤
        ENNReal.ofReal
          (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    exact pow_le_pow_left₀ hQpos.le hQle _
  calc
    riemannianVolumeMeasure (I := I) (M := M)
        (S.base.metric ((time : Real) - eps * B.radius ^ 2)) B.set ≤
      (ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) •
        riemannianVolumeMeasure (I := I) (M := M)
          (S.base.metric (time : Real))) B.set := hmeasure B.set
    _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) *
        riemannianVolumeMeasure (I := I) (M := M)
          (S.base.metric (time : Real)) B.set := by simp
    _ ≤ ENNReal.ofReal
          (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
        riemannianVolumeMeasure (I := I) (M := M)
          (S.base.metric (time : Real)) B.set := by
      simpa only [mul_comm] using
        mul_le_mul_right hfactor
          (riemannianVolumeMeasure (I := I) (M := M)
            (S.base.metric (time : Real)) B.set)
    _ = ENNReal.ofReal
          (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) * B.volume := by
      rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem redVolume_ball_eta [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (time : RealTimeInterval.FlowTime D) {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D.regular)
    (eta : ENNReal) (heta : 0 < eta) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          let tau := eps * B.radius ^ 2
          let c := Real.exp
            ((Module.finrank Real E : Real) ^ 2 * eps -
              ((Module.finrank Real E : Real) / 2) * Real.log tau -
              ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
          redVolume S (time : Real) B.center tau ≤
            ENNReal.ofReal c *
                (ENNReal.ofReal
                    (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
                  B.volume) +
              eta := by
  obtain ⟨epsJ, hepsJ, hsmall⟩ :=
    lReducedJacobian_ball_le (I := I) S hS time hrho hreg
  obtain ⟨epsV, hepsV, hmove⟩ :=
    ballVol_move_le (I := I) S hS time hrho hreg
  obtain ⟨R, hR, htail⟩ :=
    lSourceGaussian_uniform_tail (E := E) (I := I) (M := M)
      eta heta
  let d : Real := 1 / (8 * (R + 1))
  have hRone : 0 < R + 1 := by linarith only [hR]
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) hRone)
  let eps₀ : Real := min epsJ (min epsV (min 1 (d ^ 2)))
  have heps₀ : 0 < eps₀ :=
    lt_min hepsJ (lt_min hepsV (lt_min zero_lt_one (sq_pos_of_pos hd)))
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB
  let tau : Real := eps * B.radius ^ 2
  let c : Real := Real.exp
    ((Module.finrank Real E : Real) ^ 2 * eps -
      ((Module.finrank Real E : Real) / 2) * Real.log tau -
      ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
  change redVolume S (time : Real) B.center tau ≤
    ENNReal.ofReal c *
      (ENNReal.ofReal
        (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) * B.volume) + eta
  have hepsJ' : eps ≤ epsJ :=
    heps₀.trans (min_le_left epsJ (min epsV (min 1 (d ^ 2))))
  have hepsV' : eps ≤ epsV :=
    heps₀.trans ((min_le_right epsJ (min epsV (min 1 (d ^ 2)))).trans
      (min_le_left epsV (min 1 (d ^ 2))))
  have heps1 : eps ≤ 1 :=
    heps₀.trans ((min_le_right epsJ (min epsV (min 1 (d ^ 2)))).trans
      ((min_le_right epsV (min 1 (d ^ 2))).trans (min_le_left 1 (d ^ 2))))
  have hepsd : eps ≤ d ^ 2 :=
    heps₀.trans ((min_le_right epsJ (min epsV (min 1 (d ^ 2)))).trans
      ((min_le_right epsV (min 1 (d ^ 2))).trans (min_le_right 1 (d ^ 2))))
  have hsqrteps : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hsqrtd : Real.sqrt eps ≤ d := Real.sqrt_le_iff.2 ⟨hd.le, hepsd⟩
  have hcut : R ≤ 1 / (8 * Real.sqrt eps) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hsqrteps)).2
    calc
      R * (8 * Real.sqrt eps) ≤ (R + 1) * (8 * Real.sqrt eps) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg (by norm_num) hsqrteps.le)
      _ ≤ (R + 1) * (8 * d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrtd (by norm_num)) hRone.le
      _ = 1 := by
        dsimp only [d]
        rw [← mul_assoc, mul_one_div, mul_comm (R + 1) 8]
        exact div_self (mul_ne_zero (by norm_num) hRone.ne')
  let q : E → Real := fun Z ↦
    Real.sqrt ((S.base.metric (time : Real)).inner B.center Z Z)
  let U : Set E := lInjDomain S (time : Real) B.center tau
  let A : Set E := U ∩ {Z | q Z ≤ 1 / (8 * Real.sqrt eps)}
  let C : Set E := U ∩ {Z | 1 / (8 * Real.sqrt eps) < q Z}
  let f : E → ENNReal := fun Z ↦
    ENNReal.ofReal
      (lReducedJacobian S (time : Real) B.center Z tau *
        lSourceDensity S (time : Real) B.center)
  have htau : 0 < tau := mul_pos heps (sq_pos_of_pos B.radius_pos)
  have hCmeas : MeasurableSet C :=
    (lInj_isOpen S hS (time : Real) B.center tau).measurableSet.inter
      (source_norm_superlevel_measurable S (time : Real) B.center
        (1 / (8 * Real.sqrt eps)))
  have hunion : A ∪ C = U := by
    apply Set.Subset.antisymm
    · exact Set.union_subset inter_subset_left inter_subset_left
    · intro Z hZ
      exact (le_or_gt (q Z) (1 / (8 * Real.sqrt eps))).elim
        (fun h ↦ Or.inl ⟨hZ, h⟩) (fun h ↦ Or.inr ⟨hZ, h⟩)
  have hdisj : Disjoint A C := Set.disjoint_left.2 (by
    intro Z hZA hZC
    exact (not_lt_of_ge
      (show q Z ≤ 1 / (8 * Real.sqrt eps) from hZA.2))
      (show 1 / (8 * Real.sqrt eps) < q Z from hZC.2))
  have hsmall' : (∫⁻ Z in A, f Z ∂(modelHaar (E := E))) ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal
            (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
          B.volume) := by
    calc
      (∫⁻ Z in A, f Z ∂(modelHaar (E := E))) ≤
          ENNReal.ofReal c *
            riemannianVolumeMeasure (I := I) (M := M)
              (S.base.metric ((time : Real) - tau)) B.set := by
        exact hsmall eps heps hepsJ' B hBrho hB
      _ ≤ ENNReal.ofReal c *
          (ENNReal.ofReal
              (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
            B.volume) := by
        simpa only [mul_comm] using
          mul_le_mul_right (hmove eps heps hepsV' B hBrho) (ENNReal.ofReal c)
  have htail' : (∫⁻ Z in C, f Z ∂(modelHaar (E := E))) ≤ eta := by
    calc
      (∫⁻ Z in C, f Z ∂(modelHaar (E := E))) ≤
          ∫⁻ Z : E in
            {Z | 1 / (8 * Real.sqrt eps) < q Z},
            ENNReal.ofReal (lSourceGaussian S (time : Real) B.center Z)
              ∂(modelHaar (E := E)) := by
        exact lReducedJacobian_tail_le S hS (time : Real) B.center tau
          (1 / (8 * Real.sqrt eps)) htau
      _ ≤ ∫⁻ Z : E in {Z | R < q Z},
          ENNReal.ofReal (lSourceGaussian S (time : Real) B.center Z)
            ∂(modelHaar (E := E)) := by
        apply MeasureTheory.lintegral_mono_set
        intro Z hZ
        exact lt_of_le_of_lt hcut hZ
      _ ≤ eta := by
        exact htail S (time : Real) B.center
  have hregtau : Icc ((time : Real) - tau) (time : Real) ⊆ D.regular := by
    intro t ht
    apply hreg
    have hrSq : B.radius ^ 2 ≤ rho ^ 2 :=
      (sq_le_sq₀ B.radius_pos.le hrho.le).2 hBrho
    have htauR : tau ≤ rho ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg B.radius) heps1).trans hrSq
    exact ⟨(sub_le_sub_left htauR (time : Real)).trans ht.1, ht.2⟩
  calc
    redVolume S (time : Real) B.center tau =
        (∫⁻ Z in U, f Z ∂(modelHaar (E := E))) :=
      redVolume_lint S hS (time : Real) B.center tau htau hregtau
    _ =
        (∫⁻ Z in A, f Z ∂(modelHaar (E := E))) +
          ∫⁻ Z in C, f Z ∂(modelHaar (E := E)) :=
      (congrArg (fun V : Set E ↦ ∫⁻ Z in V, f Z ∂(modelHaar (E := E)))
        hunion.symm).trans (MeasureTheory.lintegral_union hCmeas hdisj)
    _ ≤ ENNReal.ofReal c *
          (ENNReal.ofReal
              (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
            B.volume) +
        eta := add_le_add hsmall' htail'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem redVolume_ball_le [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (time : RealTimeInterval.FlowTime D) {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          let tau := eps * B.radius ^ 2
          let c := Real.exp
            ((Module.finrank Real E : Real) ^ 2 * eps -
              ((Module.finrank Real E : Real) / 2) * Real.log tau -
              ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
          redVolume S (time : Real) B.center tau ≤
            ENNReal.ofReal c *
                (ENNReal.ofReal
                    (Real.sqrt ((4 / 3 : Real) ^ Module.finrank Real E)) *
                  B.volume) +
              (1 / 4 : ENNReal) := by
  exact redVolume_ball_eta (I := I) S hS time hrho hreg
    (1 / 4 : ENNReal) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
