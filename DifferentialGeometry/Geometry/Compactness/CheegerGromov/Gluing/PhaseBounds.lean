module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Endpoint
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Gluing

open _root_.Bundle Set Filter _root_.Topology
open scoped _root_.Manifold ContDiff ENNReal NNReal _root_.Topology _root_.Bundle


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

theorem exists_quarterBall_bound_not_uniform :
    ∃ F : Nat → Real → Real →L[Real] Real →L[Real] Real,
      (∀ j : Nat, ∃ C : Real, 0 ≤ C ∧
        ∀ z ∈ Metric.ball (0 : Real) (1 / 4), ‖F j z‖ ≤ C) ∧
      ¬ ∃ C : Real, ∀ j : Nat, ∀ z ∈ Metric.ball (0 : Real) (1 / 4),
        ‖F j z‖ ≤ C := by
  classical
  obtain ⟨F, hFball, -⟩ :=
    DifferentialGeometry.Analysis.exists_boundedOn_ball_not_boundedOn_ball
  let L : Real →L[Real] Real →L[Real] Real := ContinuousLinearMap.mul Real Real
  have hL : L ≠ 0 := by
    intro hzero
    have hval : L 1 1 = 1 := by simp [L]
    rw [hzero] at hval
    simp at hval
  let c : Real := if F 0 + L = 0 then 2 else 1
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    split_ifs <;> norm_num
  have hc_ne : F 0 + c • L ≠ 0 := by
    by_cases h : F 0 + L = 0
    · have hc : c = 2 := by simp [c, h]
      have hF0 : F 0 = -L := eq_neg_of_add_eq_zero_left h
      rw [hc, hF0]
      simpa [two_smul] using hL
    · have hc : c = 1 := by simp [c, h]
      rw [hc]
      simpa using h
  obtain ⟨C0, hC0, hB⟩ := hFball
  refine ⟨fun n z => (n : Real) • (F z + c • L), ?_, ?_⟩
  · intro n
    refine ⟨(n : Real) * (C0 + |c| * ‖L‖), by positivity, ?_⟩
    intro z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    have hz' : ‖F z + c • L‖ ≤ C0 + |c| * ‖L‖ := by
      calc
        ‖F z + c • L‖ ≤ ‖F z‖ + ‖c • L‖ := norm_add_le _ _
        _ ≤ C0 + |c| * ‖L‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (hB z hz) le_rfl
    exact mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg n)
  · rintro ⟨C, hC⟩
    have hzero : (0 : Real) ∈ Metric.ball (0 : Real) (1 / 4) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      norm_num
    have hvpos : 0 < ‖F 0 + c • L‖ := norm_pos_iff.mpr hc_ne
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖F 0 + c • L‖)
    have hnC : C < (n : Real) * ‖F 0 + c • L‖ := by
      have h := (div_lt_iff₀ hvpos).mp hn
      simpa [mul_comm] using h
    have hbound := hC n 0 hzero
    have hnorm : ‖(fun n z => (n : Real) • (F z + c • L)) n 0‖ =
        (n : Real) * ‖F 0 + c • L‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hnorm] at hbound
    linarith

namespace SeqBallNormalChartData

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.chartPhaseK_metricBoundsTwoPiece_val
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (hreal : hd.RealizesDistance)
    {n j : Nat} {x : (X.obj j).M}
    (hn : hd.dist j x (X.obj j).basepoint <= n) (R : NNReal) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric (d.metricBoundsTwoPiece hreal x hn) R : Real)) =
      (6 * (d.twoPieceC (n := n) (j := j) x 1) ^ 2 +
          3 * d.twoPieceC (n := n) (j := j) x 2) * (R : Real) ^ 2 +
        6 * d.twoPieceC (n := n) (j := j) x 1 * (R : Real) := by
  rfl

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.chartPhaseK_metricBounds_val_of_shell
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (hreal : hd.RealizesDistance)
    {n j : Nat} {x : (X.obj j).M}
    (hn : hd.dist j x (X.obj j).basepoint <= n) (hnj : n + 2 <= j) (R : NNReal) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric (d.metricBounds hreal x hn) R : Real)) =
      (6 * (d.metricC n 1) ^ 2 + 3 * d.metricC n 2) * (R : Real) ^ 2 +
        6 * d.metricC n 1 * (R : Real) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  have h1 : (d.metricBounds hreal x hn).C 1 = d.metricC n 1 :=
    d.metricBounds_C_eq (I := I) hreal x hn (by omega)
  have h2 : (d.metricBounds hreal x hn).C 2 = d.metricC n 2 :=
    d.metricBounds_C_eq (I := I) hreal x hn hnj
  change (6 * (d.metricBounds hreal x hn).C 1 ^ 2 +
      3 * (d.metricBounds hreal x hn).C 2) * (R : Real) ^ 2 +
      6 * (d.metricBounds hreal x hn).C 1 * (R : Real) =
    (6 * (d.metricC n 1) ^ 2 + 3 * d.metricC n 2) * (R : Real) ^ 2 +
      6 * d.metricC n 1 * (R : Real)
  rw [h1, h2]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.chartPhaseK_metricBounds_eq_metricBoundsTwoPiece
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (hreal : hd.RealizesDistance)
    {n j : Nat} {x : (X.obj j).M}
    (hn : hd.dist j x (X.obj j).basepoint <= n) (hnj : n + 2 <= j) (R : NNReal) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     NormalCoordinates.Phase.chartPhaseK (X.obj j).metric (d.metricBounds hreal x hn) R) =
      (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
       letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
       letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
       letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
       NormalCoordinates.Phase.chartPhaseK (X.obj j).metric (d.metricBoundsTwoPiece hreal x hn) R) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  apply NNReal.eq
  rw [BoundedGeometry.NormalChart.SeqBallNormalChartData.chartPhaseK_metricBounds_val_of_shell (I := I) d hreal hn hnj R]
  rw [BoundedGeometry.NormalChart.SeqBallNormalChartData.chartPhaseK_metricBoundsTwoPiece_val (I := I) d hreal hn R]
  rw [d.twoPieceC_eq_of_shell (n := n) (j := j) x (show n + 1 <= j by omega),
    d.twoPieceC_eq_of_shell (n := n) (j := j) x hnj]

private theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseScale_real_bounds (ratio μ₀ eps C aq μ : Real)
    (hratio : 0 < ratio) (hμ₀ : 0 < μ₀) (hC : 0 ≤ C) (haq : 0 < aq)
    (hμ : 0 < μ) (hμle : μ ≤ μ₀) (haqRatio : aq ≤ ratio / 48)
    (haqEps : aq ≤ eps / (2 * μ₀))
    (haqAccel : aq ≤ (1 / (36 * (C + 1))) / μ₀) :
    aq * μ ≤ eps / 2 ∧ 6 * aq < ratio / 4 ∧
      3 * C * (2 * (aq * μ)) ^ 2 ≤ (2 / 3 : Real) * (aq * μ) := by
  have hqReal : 0 < aq * μ := mul_pos haq hμ
  have hden : 0 < 36 * (C + 1) := mul_pos (by norm_num) (by linarith only [hC])
  have hqEps : aq * μ ≤ eps / 2 := by
    calc
      aq * μ ≤ aq * μ₀ := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ (eps / (2 * μ₀)) * μ₀ :=
        mul_le_mul_of_nonneg_right haqEps hμ₀.le
      _ = eps / 2 := by field_simp [ne_of_gt hμ₀]
  have hqAccel : aq * μ ≤ 1 / (36 * (C + 1)) := by
    calc
      aq * μ ≤ aq * μ₀ := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ ((1 / (36 * (C + 1))) / μ₀) * μ₀ :=
        mul_le_mul_of_nonneg_right haqAccel hμ₀.le
      _ = 1 / (36 * (C + 1)) := by field_simp [ne_of_gt hμ₀]
  have hqProd : (aq * μ) * (36 * (C + 1)) ≤ 1 := by
    calc
      (aq * μ) * (36 * (C + 1)) ≤
          (1 / (36 * (C + 1))) * (36 * (C + 1)) :=
        mul_le_mul_of_nonneg_right hqAccel hden.le
      _ = 1 := by field_simp [ne_of_gt hden]
  have hlinear : 18 * C * (aq * μ) ≤ 1 := by
    nlinarith only [hqProd, hqReal.le, mul_nonneg hC hqReal.le]
  have hmul : 0 ≤ (aq * μ) * (1 - 18 * C * (aq * μ)) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  refine ⟨hqEps, ?_, ?_⟩
  · nlinarith only [haqRatio, hratio]
  · nlinarith only [hmul]

private theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseScale_error_bounds (N T c : NNReal) (hT : 0 < T)
    (hc : c < T / (48 * (N + 1))) :
    c < T ∧ N * (T - c)⁻¹ * c < 1 / 24 ∧
      (T : Real) / 2 ≤ ((T - c : NNReal) : Real) := by
  have hN1 : (1 : NNReal) ≤ N + 1 := le_add_of_nonneg_left N.2
  have hden_ge : (2 : NNReal) ≤ 48 * (N + 1) := by
    calc
      (2 : NNReal) = 2 * 1 := by norm_num
      _ ≤ 2 * (N + 1) := mul_le_mul_of_nonneg_left hN1 (by norm_num)
      _ ≤ 48 * (N + 1) :=
        mul_le_mul_of_nonneg_right (by norm_num) (N + 1).2
  have hcHalf : c < T / 2 := hc.trans_le
    (div_le_div_of_nonneg_left T.2 (by norm_num) hden_ge)
  have hcT : c < T := hcHalf.trans (by
    have hTReal : (0 : Real) < T := by exact_mod_cast hT
    exact_mod_cast (half_lt_self hTReal))
  refine ⟨hcT, ?_, ?_⟩
  · have hdenInv : 0 < 48 * (N + 1) :=
      mul_pos (by norm_num) (by positivity)
    have hsmall : c * (48 * (N + 1)) < T := (lt_div_iff₀ hdenInv).mp hc
    have hfac : 24 * N + 1 ≤ 48 * (N + 1) := by
      nlinarith only [N.2]
    have hcFac : c * (24 * N + 1) < T :=
      (mul_le_mul_of_nonneg_left hfac c.2).trans_lt hsmall
    have hdiff : 0 < T - c := tsub_pos_iff_lt.mpr hcT
    have hnum : 24 * (N * c) < T - c := by
      rw [lt_tsub_iff_right]
      calc
        24 * (N * c) + c = c * (24 * N + 1) := by ring
        _ < T := hcFac
    rw [show N * (T - c)⁻¹ * c = (N * c) / (T - c) by
      rw [div_eq_mul_inv]
      ring]
    rw [div_lt_iff₀ hdiff]
    rw [show (1 / 24 : NNReal) * (T - c) = (T - c) / 24 by ring]
    exact (lt_div_iff₀ (by norm_num : (0 : NNReal) < 24)).2 <| by
      simpa only [mul_comm] using hnum
  · have hcReal : (c : Real) < (T : Real) / 2 := by exact_mod_cast hcHalf
    rw [NNReal.coe_sub hcT.le]
    linarith only [hcReal]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_phase_scale_of_chartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) {j : Nat} {x : (X.obj j).M}
    (b : letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
         letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
         letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
         letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
         (d.chart j x).MetricBounds (X.obj j).metric)
    (C1 : Real) (hC1 : 0 <= C1) :
    letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
    letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
    letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
    letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ : Real,
      0 < aq ∧ 0 < aδ ∧
      ∀ R, 0 ≤ R →
        ∃ q : NNReal,
          (q : Real) = aq * hd.mu R ∧
          6 * (q : Real) < d.phaseRadius R ∧
          3 * C1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b (2 * q)) < 1 / 24 ∧
          aδ * hd.mu R ≤
            ((T - PhaseFlow.phaseErr
                (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b (2 * q)) : NNReal) : Real) *
              ((q : Real) / 2) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : SigmaCompactSpace (X.obj j).M := (X.obj j).sigmaCompact
  let : T2Space (X.obj j).M := (X.obj j).t2
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  let err : NNReal → NNReal := fun q =>
    PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b (2 * q))
  have hT : 0 < T := PhaseFlow.freeDiagInv_pos (E := E)
  have hTReal : (0 : Real) < T := by exact_mod_cast hT
  let epsInv : NNReal := T / (48 * (N + 1))
  have hepsInv : 0 < epsInv := by
    dsimp only [epsInv]
    exact div_pos hT (mul_pos (by norm_num) (by positivity))
  have htwo : Filter.Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Filter.Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      err q < epsInv :=
    htwo (NormalCoordinates.Phase.chartPhaseErr_lt_ev (I := I) (X.obj j).metric b hepsInv)
  obtain ⟨eps, heps, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := C1
  have hC : 0 ≤ C := hC1
  have hμ0 : 0 < hd.mu 0 := hd.mu_pos 0
  let accelBound : Real := 1 / (36 * (C + 1))
  have hden : 0 < 36 * (C + 1) := mul_pos (by norm_num) (by linarith only [hC])
  have haccel : 0 < accelBound := one_div_pos.mpr hden
  let aq : Real := min (d.ratio / 48)
    (min (eps / (2 * hd.mu 0)) (accelBound / hd.mu 0))
  have haq : 0 < aq := by
    dsimp only [aq]
    exact lt_min (div_pos d.ratio_pos (by norm_num))
      (lt_min (div_pos heps (mul_pos (by norm_num) hμ0))
        (div_pos haccel hμ0))
  let aδ : Real := (T : Real) * aq / 4
  have haδ : 0 < aδ := by
    dsimp only [aδ]
    exact div_pos (mul_pos hTReal haq) (by norm_num)
  refine ⟨aq, aδ, haq, haδ, ?_⟩
  intro R hR
  have hμR : 0 < hd.mu R := hd.mu_pos R
  have hμle : hd.mu R ≤ hd.mu 0 := hd.mu_antitone hR
  let qReal : Real := aq * hd.mu R
  have hqReal : 0 < qReal := mul_pos haq hμR
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have haqRatio : aq ≤ d.ratio / 48 := min_le_left _ _
  have haqEps : aq ≤ eps / (2 * hd.mu 0) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have haqAccel : aq ≤ accelBound / hd.mu 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hqEps, haRatio, hqAcc⟩ :=
    BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseScale_real_bounds d.ratio (hd.mu 0) eps C aq (hd.mu R)
      d.ratio_pos hμ0 hC haq hμR hμle haqRatio haqEps haqAccel
  have hqBall : q ∈ Metric.ball (0 : NNReal) eps := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < eps
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (half_lt_self heps)
  have herrQ : err q < epsInv :=
    herr q hqBall
  obtain ⟨herrOut, hinvErr, hmargin⟩ := BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseScale_error_bounds N T (err q) hT herrQ
  have hqRadius : 6 * (q : Real) < d.phaseRadius R := by
    calc
      6 * (q : Real) = (6 * aq) * hd.mu R := by
        change 6 * qReal = _
        dsimp only [qReal]
        ring
      _ < (d.ratio / 4) * hd.mu R :=
        mul_lt_mul_of_pos_right haRatio hμR
      _ = d.phaseRadius R := by
        dsimp only [BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseRadius]
        ring
  have hδlower : aδ * hd.mu R ≤
      ((T - err q : NNReal) : Real) *
        ((q : Real) / 2) := by
    calc
      aδ * hd.mu R = ((T : Real) / 2) * (qReal / 2) := by
        dsimp only [aδ, qReal]
        ring
      _ ≤ ((T - err q : NNReal) : Real) *
          (qReal / 2) :=
        mul_le_mul_of_nonneg_right hmargin (div_nonneg hqReal.le (by norm_num))
      _ = ((T - err q : NNReal) : Real) *
          ((q : Real) / 2) := rfl
  exact ⟨q, rfl, hqRadius, hqAcc, herrOut, hinvErr, hδlower⟩

omit [CompleteSpace E] in
def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.HasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real) : Prop :=
  (∀ q : Nat, 0 ≤ C q) ∧
    ∀ (j : Nat) (x : (X.obj j).M),
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
      letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
      letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
      ∃ b : (d.chart j x).MetricBounds (X.obj j).metric,
        (d.chart j x).radius / 4 ≤ b.radius ∧ b.C 1 ≤ C 1 ∧ b.C 2 ≤ C 2

omit [CompleteSpace E] in
def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.HasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real) : Prop :=
  (∀ q : Nat, 0 ≤ C q) ∧
    ∀ (j : Nat) (x : (X.obj j).M),
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
      letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
      letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
      (d.chart j x).MetricDerivBound (X.obj j).metric
          (Metric.ball (0 : E) ((d.chart j x).radius / 4)) 1 (C 1) ∧
        (d.chart j x).MetricDerivBound (X.obj j).metric
          (Metric.ball (0 : E) ((d.chart j x).radius / 4)) 2 (C 2)

omit [CompleteSpace E] in
def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.HasQuarterRadiusChartBoundsOnBall
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (R : Real) (C : Nat → Real) : Prop :=
  (∀ q : Nat, 0 ≤ C q) ∧
    ∀ (j : Nat) (x : (X.obj j).M),
      hd.dist j x (X.obj j).basepoint ≤ R →
        letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
        letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
        letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
        letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
        (d.chart j x).MetricDerivBound (X.obj j).metric
            (Metric.ball (0 : E) ((d.chart j x).radius / 4)) 1 (C 1) ∧
          (d.chart j x).MetricDerivBound (X.obj j).metric
            (Metric.ball (0 : E) ((d.chart j x).radius / 4)) 2 (C 2)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.hasQuarterRadiusChartBounds_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real)
    (h : d.HasFullRadiusChartBounds C) : d.HasQuarterRadiusChartBounds C := by
  refine ⟨h.1, ?_⟩
  intro j x
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  obtain ⟨b, hrad, hb1, hb2⟩ := h.2 j x
  have hsub : Metric.ball (0 : E) ((d.chart j x).radius / 4) ⊆
      Metric.ball (0 : E) b.radius := _root_.Metric.ball_subset_ball hrad
  exact ⟨fun z hz => (b.deriv 1 z (hsub hz)).trans hb1,
    fun z hz => (b.deriv 2 z (hsub hz)).trans hb2⟩

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real)
    (h : d.HasQuarterRadiusChartBounds C) : d.HasFullRadiusChartBounds C := by
  refine ⟨h.1, ?_⟩
  intro j x
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  have hsub : Metric.ball (0 : E) ((d.chart j x).radius / 4) ⊆
      Metric.ball (0 : E) (d.chart j x).radius :=
    _root_.Metric.ball_subset_ball (by linarith [(d.chart j x).radius_pos])
  refine ⟨
    { C := fun q => if q = 1 then C 1 else if q = 2 then C 2 else
        max 0 (Classical.choose
          (BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_metricDerivBound_quarter (I := I) d j x q))
      C_nonneg := ?_
      radius := (d.chart j x).radius / 4
      radius_pos := by linarith [(d.chart j x).radius_pos]
      equiv := fun z hz v => d.metric_equiv j x z (hsub hz) v
      deriv := ?_ }, ?_, ?_, ?_⟩
  · intro q
    split_ifs with h1 h2
    · exact h.1 1
    · exact h.1 2
    · exact le_max_left 0 _
  · intro q
    split_ifs with h1 h2
    · subst h1
      exact (h.2 j x).1
    · subst h2
      exact (h.2 j x).2
    · exact fun z hz => ((Classical.choose_spec
          (BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_metricDerivBound_quarter (I := I) d j x q)).2 z hz).trans
        (le_max_right 0 _)
  · simp
  · simp
  · simp

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.hasQuarterRadiusChartBoundsOnBall_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real)
    (h : d.HasQuarterRadiusChartBounds C) (R : Real) :
    d.HasQuarterRadiusChartBoundsOnBall R C :=
  ⟨h.1, fun j x _ => h.2 j x⟩

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.hasFullRadiusChartBounds_iff_forall_hasQuarterRadiusChartBoundsOnBall
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd) (C : Nat → Real) :
    d.HasFullRadiusChartBounds C ↔
      ∀ R : Real, 0 ≤ R → d.HasQuarterRadiusChartBoundsOnBall R C := by
  constructor
  · intro h R _
    exact d.hasQuarterRadiusChartBoundsOnBall_of_hasQuarterRadiusChartBounds C
      (d.hasQuarterRadiusChartBounds_of_hasFullRadiusChartBounds C h) R
  · intro h
    refine d.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds C ⟨?_, ?_⟩
    · exact (h 0 le_rfl).1
    · intro j x
      exact (h (max 0 (hd.dist j x (X.obj j).basepoint))
        (le_max_left 0 _)).2 j x (le_max_right 0 _)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.of_boundedGeometryNormalChartData_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X hd) :
    (BoundedGeometry.NormalChart.SeqBallNormalChartData.ofBoundedGeometryNormalChartData (I := I) d).HasFullRadiusChartBounds
      (fun q => d.metricC q) := by
  refine ⟨fun q => d.metricC_nonneg q, ?_⟩
  intro j x
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  refine ⟨d.metricBounds j x, ?_, le_rfl, le_rfl⟩
  exact div_le_self (le_of_lt (d.chart j x).radius_pos) (by norm_num)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.of_boundedGeometryNormalChartData_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X hd) :
    (BoundedGeometry.NormalChart.SeqBallNormalChartData.ofBoundedGeometryNormalChartData (I := I) d).HasQuarterRadiusChartBounds
      (fun q => d.metricC q) := by
  refine ⟨fun q => d.metricC_nonneg q, ?_⟩
  intro j x
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  have hsub : Metric.ball (0 : E) ((d.chart j x).radius / 4) ⊆
      Metric.ball (0 : E) (d.chart j x).radius :=
    _root_.Metric.ball_subset_ball (by linarith [(d.chart j x).radius_pos])
  exact ⟨fun z hz => d.metric_deriv j 1 x z (hsub hz),
    fun z hz => d.metric_deriv j 2 x z (hsub hz)⟩

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.of_boundedGeometryNormalChartData_hasQuarterRadiusChartBoundsOnBall
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X hd) (R : Real) :
    (BoundedGeometry.NormalChart.SeqBallNormalChartData.ofBoundedGeometryNormalChartData (I := I) d).HasQuarterRadiusChartBoundsOnBall
      R (fun q => d.metricC q) :=
  BoundedGeometry.NormalChart.SeqBallNormalChartData.hasQuarterRadiusChartBoundsOnBall_of_hasQuarterRadiusChartBounds
    (BoundedGeometry.NormalChart.SeqBallNormalChartData.ofBoundedGeometryNormalChartData (I := I) d) (fun q => d.metricC q)
    (BoundedGeometry.NormalChart.SeqBallNormalChartData.of_boundedGeometryNormalChartData_hasQuarterRadiusChartBounds (I := I) d) R

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_metricBounds_C_eq_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    {d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd} {C : Nat → Real}
    (h : d.HasFullRadiusChartBounds C) {j : Nat} {x : (X.obj j).M} :
    letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
    letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
    letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
    letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
    ∃ b : (d.chart j x).MetricBounds (X.obj j).metric,
      (d.chart j x).radius / 4 ≤ b.radius ∧ b.C 1 = C 1 ∧ b.C 2 = C 2 := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  obtain ⟨hb, hrad, hb1, hb2⟩ := h.2 j x
  refine ⟨{ hb with
      C := fun q => if q = 1 then C q else if q = 2 then C q else max (hb.C q) (C q)
      C_nonneg := ?_
      deriv := ?_ }, hrad, ?_, ?_⟩
  · intro q
    by_cases h1 : q = 1
    · subst h1
      simpa using h.1 1
    · by_cases h2 : q = 2
      · subst h2
        simpa using h.1 2
      · simpa [h1, h2] using le_trans (hb.C_nonneg q) (le_max_left (hb.C q) (C q))
  · intro q z hz
    by_cases h1 : q = 1
    · subst h1
      simpa using (hb.deriv 1 z hz).trans hb1
    · by_cases h2 : q = 2
      · subst h2
        simpa using (hb.deriv 2 z hz).trans hb2
      · simpa [h1, h2] using (hb.deriv q z hz).trans (le_max_left (hb.C q) (C q))
  · simp
  · simp

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_metricBounds_C_eq_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    {d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd} {C : Nat → Real}
    (h : d.HasQuarterRadiusChartBounds C) {j : Nat} {x : (X.obj j).M} :
    letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
    letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
    letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
    letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
    ∃ b : (d.chart j x).MetricBounds (X.obj j).metric,
      (d.chart j x).radius / 4 ≤ b.radius ∧ b.C 1 = C 1 ∧ b.C 2 = C 2 :=
  d.exists_metricBounds_C_eq_of_hasFullRadiusChartBounds
    (d.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds C h)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_metricBounds_phaseRadius_le_chartPhaseK_val_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    {d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd} {C : Nat → Real}
    (h : d.HasFullRadiusChartBounds C) {j : Nat} {x : (X.obj j).M} {R : Real}
    (hR : hd.dist j x (X.obj j).basepoint ≤ R) (q : NNReal) :
    letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
    letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
    letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
    letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
    ∃ b : (d.chart j x).MetricBounds (X.obj j).metric,
      Metric.ball (0 : E) (d.phaseRadius R) ⊆ Metric.ball (0 : E) b.radius ∧
      (NormalCoordinates.Phase.chartPhaseK (X.obj j).metric b q : Real) =
        (6 * (C 1) ^ 2 + 3 * C 2) * (q : Real) ^ 2 + 6 * C 1 * (q : Real) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  obtain ⟨b, hrad, hb1, hb2⟩ :=
    d.exists_metricBounds_C_eq_of_hasFullRadiusChartBounds h (j := j) (x := x)
  refine ⟨b, ?_, ?_⟩
  · apply _root_.Metric.ball_subset_ball
    have hquarter : d.phaseRadius R ≤ (d.chart j x).radius / 4 := by
      rw [d.radius_eq]
      dsimp only [BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseRadius]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd.mu_antitone hR) d.ratio_pos.le) (by norm_num)
    linarith
  · change (6 * (b.C 1) ^ 2 + 3 * b.C 2) * (q : Real) ^ 2 +
        6 * b.C 1 * (q : Real) =
      (6 * (C 1) ^ 2 + 3 * C 2) * (q : Real) ^ 2 + 6 * C 1 * (q : Real)
    rw [hb1, hb2]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_min_scale_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasFullRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ aMin : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aMin ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < d.phaseRadius R ∧
          3 * C 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr
              (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < 1 / 24 ∧
          2 * (aMin * hd.mu R) < (q : Real) ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
            letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
            letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
            letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
            letI : T2Space (X.obj k).M := (X.obj k).t2
            letI : T2Space (TangentBundle I (X.obj k).M) :=
              (X.obj k).t2TangentBundle
            ∃ e : OpenPartialHomeomorph (E × E) (E × E),
              NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
                  x q δ e (c := d.chart k x) ∧
                NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e
                  (c := d.chart k x) ∧
                ApproximatesLinearOn
                  (e.symm : E × E → E × E)
                  ((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))
                  e.target
                  (N * (T - PhaseFlow.phaseErr
                      (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
                    PhaseFlow.phaseErr
                      (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q))) ∧
                aMin * hd.mu R ≤ (d.chart k x).radius := by
  let : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
  let : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
  let : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
  let : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
  let : T2Space (X.obj j₀).M := (X.obj j₀).t2
  let : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  intro hb₀1 hb₀2
  obtain ⟨aq, aδ, haq, haδ, hscale⟩ :=
    d.exists_phase_scale_of_chartBounds (j := j₀) (x := x₀) b₀ (C 1) (hC.1 1)
  let aMin : Real := min (aq / 4) d.ratio
  have haMin : 0 < aMin := by
    dsimp only [aMin]
    exact lt_min (div_pos haq (by norm_num)) d.ratio_pos
  have haMinq : aMin ≤ aq / 4 := by
    dsimp only [aMin]
    exact min_le_left _ _
  have haMinRatio : aMin ≤ d.ratio := by
    dsimp only [aMin]
    exact min_le_right _ _
  refine ⟨aq, aδ, aMin, haq, haδ, haMin, ?_⟩
  intro R hR
  obtain ⟨q, hqeq, hqWide, hqAcc, herr, hinvErr, hδlower⟩ := hscale R hR
  have hqReal : (0 : Real) < q := by
    rw [hqeq]
    exact mul_pos haq (hd.mu_pos R)
  have hq : 0 < q := by exact_mod_cast hqReal
  let δ : Real :=
    ((T - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) : NNReal) : Real) *
      ((q : Real) / 2)
  have hδ : 0 < δ :=
    (mul_pos haδ (hd.mu_pos R)).trans_le (by simpa only [δ] using hδlower)
  have hMinq : 2 * (aMin * hd.mu R) < (q : Real) := by
    calc
      2 * (aMin * hd.mu R) ≤ 2 * ((aq / 4) * hd.mu R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right haMinq (hd.mu_nonneg R)) (by norm_num)
      _ = (q : Real) / 2 := by rw [hqeq]; ring
      _ < (q : Real) := half_lt_self hqReal
  refine ⟨q, δ, hq, hδ, hqeq, ?_, hqWide, hqAcc, herr, hinvErr, hMinq, ?_⟩
  · simpa only [δ] using hδlower
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
  let c := d.chart k x
  obtain ⟨b, hrad, hb1, hb2⟩ :=
    d.exists_metricBounds_C_eq_of_hasFullRadiusChartBounds hC (j := k) (x := x)
  have hrMetric : Metric.ball (0 : E) (d.phaseRadius R) ⊆ Metric.ball (0 : E) b.radius := by
    apply _root_.Metric.ball_subset_ball
    have hquarter : d.phaseRadius R ≤ (d.chart k x).radius / 4 := by
      rw [d.radius_eq]
      dsimp only [BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseRadius]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le) (by norm_num)
    linarith
  have hrQuarter : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (c.radius / 4) := by
    simpa only [c] using d.phaseRadius_chart (I := I) (j := k) (x := x) hx
  have hb1' : (NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q) : Real) =
      (6 * (C 1) ^ 2 + 3 * C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * C 1 * ((2 * q : NNReal) : Real) := by
    change (6 * (b.C 1) ^ 2 + 3 * b.C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * b.C 1 * ((2 * q : NNReal) : Real) = _
    rw [hb1, hb2]
  have hb₀1' : (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q) : Real) =
      (6 * (C 1) ^ 2 + 3 * C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * C 1 * ((2 * q : NNReal) : Real) := by
    change (6 * (b₀.C 1) ^ 2 + 3 * b₀.C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * b₀.C 1 * ((2 * q : NNReal) : Real) = _
    rw [hb₀1, hb₀2]
  have hphase : NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q) =
      NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q) :=
    NNReal.eq (hb1'.trans hb₀1'.symm)
  have hqAccel : 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤ (2 / 3 : Real) * (q : Real) := by
    rw [hb1]
    exact hqAcc
  have herr' : PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    rw [hphase]
    simpa only [T, N] using herr
  obtain ⟨δ', e, _hδ', hδ'eq, hdiag, hfence, hinvApprox⟩ :=
    NormalCoordinates.Phase.exists_chart_diag_of (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x c b hrMetric hrQuarter q hq hqWide hqAccel herr'
  have hδ'e : δ' = δ := by
    rw [hphase] at hδ'eq
    simpa only [δ, T, N] using hδ'eq
  refine ⟨e, ?_, hfence, ?_, ?_⟩
  · simpa only [hδ'e] using hdiag
  · simpa only [hphase] using hinvApprox
  · calc
      aMin * hd.mu R ≤ d.ratio * hd.mu R :=
        mul_le_mul_of_nonneg_right haMinRatio (hd.mu_nonneg R)
      _ ≤ d.ratio * hd.mu (hd.dist k x (X.obj k).basepoint) :=
        mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le
      _ = (d.chart k x).radius := by rw [d.radius_eq]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_diag_inv_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasFullRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric)
    (R : Real) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((N⁻¹ - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) :
          NNReal) : Real) * ((q : Real) / 2) ∧
      N * (N⁻¹ - PhaseFlow.phaseErr
          (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < 1 / 24 ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
              x q δ e (c := d.chart k x) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e
              (c := d.chart k x) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (N * (N⁻¹ - PhaseFlow.phaseErr
                  (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
                PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q))) := by
  let : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
  let : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
  let : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
  let : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
  let : T2Space (X.obj j₀).M := (X.obj j₀).t2
  let : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
  intro hb₀1 hb₀2
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  obtain ⟨q, hq, hqWide, hqAcc₀, herr₀, hinvErr₀⟩ :=
    NormalCoordinates.Phase.exists_chart_biq_inv (I := I) (X.obj j₀).metric b₀ (d.phaseRadius_pos R)
  let δ : Real :=
    ((N⁻¹ - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) : NNReal) :
      Real) * ((q : Real) / 2)
  have hmargin : 0 < N⁻¹ - PhaseFlow.phaseErr
      (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) :=
    tsub_pos_iff_lt.mpr (by simpa only [N] using herr₀)
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by exact_mod_cast hmargin) (div_pos hqReal (by norm_num))
  refine ⟨q, δ, hq, by nlinarith [hqWide], hδ, rfl, ?_, ?_⟩
  · simpa only [N] using hinvErr₀
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
  let c := d.chart k x
  obtain ⟨b, hrad, hb1, hb2⟩ :=
    d.exists_metricBounds_C_eq_of_hasFullRadiusChartBounds hC (j := k) (x := x)
  have hrMetric : Metric.ball (0 : E) (d.phaseRadius R) ⊆ Metric.ball (0 : E) b.radius := by
    apply _root_.Metric.ball_subset_ball
    have hquarter : d.phaseRadius R ≤ (d.chart k x).radius / 4 := by
      rw [d.radius_eq]
      dsimp only [BoundedGeometry.NormalChart.SeqBallNormalChartData.phaseRadius]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le) (by norm_num)
    linarith
  have hrQuarter : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (c.radius / 4) := by
    simpa only [c] using d.phaseRadius_chart (I := I) (j := k) (x := x) hx
  have hb1' : (NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q) : Real) =
      (6 * (C 1) ^ 2 + 3 * C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * C 1 * ((2 * q : NNReal) : Real) := by
    change (6 * (b.C 1) ^ 2 + 3 * b.C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * b.C 1 * ((2 * q : NNReal) : Real) = _
    rw [hb1, hb2]
  have hb₀1' : (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q) : Real) =
      (6 * (C 1) ^ 2 + 3 * C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * C 1 * ((2 * q : NNReal) : Real) := by
    change (6 * (b₀.C 1) ^ 2 + 3 * b₀.C 2) * ((2 * q : NNReal) : Real) ^ 2 +
        6 * b₀.C 1 * ((2 * q : NNReal) : Real) = _
    rw [hb₀1, hb₀2]
  have hphase : NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q) =
      NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q) :=
    NNReal.eq (hb1'.trans hb₀1'.symm)
  have hqAccel : 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤ (2 / 3 : Real) * (q : Real) := by
    rw [hb₀1] at hqAcc₀
    rw [hb1]
    exact hqAcc₀
  have herr : PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj k).metric b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    rw [hphase]
    simpa only [N] using herr₀
  obtain ⟨δ', e, _hδ', hδ'eq, hdiag, hfence, hinvApprox⟩ :=
    NormalCoordinates.Phase.exists_chart_diag_of (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x c b hrMetric hrQuarter q hq (by nlinarith [hqWide]) hqAccel herr
  have hδ'e : δ' = δ := by
    rw [hphase] at hδ'eq
    simpa only [δ, N] using hδ'eq
  refine ⟨e, ?_, hfence, ?_⟩
  · simpa only [hδ'e] using hdiag
  · simpa only [hphase] using hinvApprox

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_uniform_diag_of_hasFullRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasFullRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric)
    (R : Real) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((N⁻¹ - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) :
          NNReal) : Real) * ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
              x q δ e (c := d.chart k x) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e (c := d.chart k x) := by
  intro hb₀1 hb₀2
  obtain ⟨q, δ, hq, hqRadius, hδ, hδeq, _hinvErr, hall⟩ :=
    d.exists_diag_inv_of_hasFullRadiusChartBounds hcomplete hconn C hC b₀ R hb₀1 hb₀2
  exact ⟨q, δ, hq, hqRadius, hδ, hδeq, fun k x hx => by
    obtain ⟨e, he, hfence, _⟩ := hall k x hx
    exact ⟨e, he, hfence⟩⟩

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_min_scale_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasQuarterRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ aMin : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aMin ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < d.phaseRadius R ∧
          3 * C 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr
              (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < 1 / 24 ∧
          2 * (aMin * hd.mu R) < (q : Real) ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
            letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
            letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
            letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
            letI : T2Space (X.obj k).M := (X.obj k).t2
            letI : T2Space (TangentBundle I (X.obj k).M) :=
              (X.obj k).t2TangentBundle
            ∃ e : OpenPartialHomeomorph (E × E) (E × E),
              NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
                  x q δ e (c := d.chart k x) ∧
                NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e
                  (c := d.chart k x) ∧
                ApproximatesLinearOn
                  (e.symm : E × E → E × E)
                  ((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))
                  e.target
                  (N * (T - PhaseFlow.phaseErr
                      (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
                    PhaseFlow.phaseErr
                      (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q))) ∧
                aMin * hd.mu R ≤ (d.chart k x).radius := by
  exact
    d.exists_min_scale_of_hasFullRadiusChartBounds hcomplete hconn C
      (d.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds C hC) b₀

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_diag_inv_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasQuarterRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric)
    (R : Real) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((N⁻¹ - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) :
          NNReal) : Real) * ((q : Real) / 2) ∧
      N * (N⁻¹ - PhaseFlow.phaseErr
          (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) < 1 / 24 ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
              x q δ e (c := d.chart k x) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e
              (c := d.chart k x) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (N * (N⁻¹ - PhaseFlow.phaseErr
                  (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)))⁻¹ *
                PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q))) := by
  exact
    d.exists_diag_inv_of_hasFullRadiusChartBounds hcomplete hconn C
      (d.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds C hC) b₀ R

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.SeqBallNormalChartData.exists_uniform_diag_of_hasQuarterRadiusChartBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometry.NormalChart.SeqBallNormalChartData (I := I) X hd)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (C : Nat → Real) (hC : d.HasQuarterRadiusChartBounds C)
    {j₀ : Nat} {x₀ : (X.obj j₀).M}
    (b₀ : letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
          letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
          letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
          letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
          (d.chart j₀ x₀).MetricBounds (X.obj j₀).metric)
    (R : Real) :
    letI : TopologicalSpace (X.obj j₀).M := (X.obj j₀).topology
    letI : ChartedSpace H (X.obj j₀).M := (X.obj j₀).charted
    letI : IsManifold I ∞ (X.obj j₀).M := (X.obj j₀).smooth
    letI : SigmaCompactSpace (X.obj j₀).M := (X.obj j₀).sigmaCompact
    letI : T2Space (X.obj j₀).M := (X.obj j₀).t2
    letI : T2Space (TangentBundle I (X.obj j₀).M) := (X.obj j₀).t2TangentBundle
    b₀.C 1 = C 1 →
    b₀.C 2 = C 2 →
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((N⁻¹ - PhaseFlow.phaseErr (NormalCoordinates.Phase.chartPhaseK (X.obj j₀).metric b₀ (2 * q)) :
          NNReal) : Real) * ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
              x q δ e (c := d.chart k x) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e (c := d.chart k x) := by
  exact
    d.exists_uniform_diag_of_hasFullRadiusChartBounds hcomplete hconn C
      (d.hasFullRadiusChartBounds_of_hasQuarterRadiusChartBounds C hC) b₀ R

end SeqBallNormalChartData

end Gluing
end DifferentialGeometry.Geometry.Compactness.CheegerGromov
