module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.VolumeLowerBound
public import DifferentialGeometry.Geometry.Comparison.Jacobi.FrameBounds

@[expose] public section

set_option autoImplicit false


namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius

open _root_.Bundle Set _root_.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicFrame_curvatureNorm_le_of_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {ρ K : ℝ}
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    {z : E} (hz : ‖z‖ < ρ) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
      (intrinsicFramedExp (I := I) g hEnorm p z) 4
      (metricRm04At (I := I) g (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K := by
  apply hRm
  have hdist := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p
    (Exponential.NormalCoordinates.normalFrame (I := I) g p z) (s := 0) (t := 1) zero_le_one
  have hbound : riemannianEDist I p (intrinsicFramedExp (I := I) g hEnorm p z) ≤
      ENNReal.ofReal ‖z‖ := by
    change riemannianEDist I p
      (intrinsicGeodesic (I := I) g hEnorm p (Exponential.NormalCoordinates.normalFrame (I := I) g p z) 1) ≤
        ENNReal.ofReal ‖z‖
    simpa only [intrinsicGeodesic_zero, Exponential.NormalCoordinates.normalFrame_sqrt, sub_zero, mul_one] using hdist
  exact hbound.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).2 hz)

variable [CompleteSpace E]

theorem intrInj_ge_cgt_of_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {K ρ R r₀ s : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hRρ : R ≤ ρ)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    (herror : ∀ a : ℝ, 0 ≤ a → a ≤ R →
      gronwallBound 0 (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1)
        (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1 ≤ 1 / 4)
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4) :
    ENNReal.ofReal (r₀ / 2) *
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
      (riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
        intrinsicPullVol (I := I) g hEnorm p (r₀ + s)) ≤
      InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  have hrad : ∀ z : E, ‖z‖ < 3 * R / 4 →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (intrinsicFramedExp (I := I) g hEnorm p z) 4
        (metricRm04At (I := I) g (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K := by
    intro z hz
    apply intrinsicFrame_curvatureNorm_le_of_ball (I := I) g hEnorm p hRm
    linarith
  exact intrinsicInjRadius_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi hrad
    (Comparison.Jacobi.intrinsicFrame_localOn_of_gronwall (I := I) g hEnorm p hK.le hRρ hRm herror)
    hr₀ hfit hquarter

theorem exists_uniform_local_cgt_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧ R ≤ Real.pi / Real.sqrt K ∧ ∀ p : M,
      (∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
          (metricRm04At (I := I) g y)) ≤ K) →
      ENNReal.ofReal (R / 16) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal (R / 8)} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal (R / 8)} +
          intrinsicPullVol (I := I) g hEnorm p (R / 4)) ≤
        InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  obtain ⟨r, hr, hrρ, herror⟩ :=
    Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale (Module.finrank ℝ E) hρ hK.le
  let R : ℝ := min r (Real.pi / Real.sqrt K)
  have hR : 0 < R := lt_min hr (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))
  have hRr : R ≤ r := min_le_left _ _
  have hRρ : R ≤ ρ := hRr.trans hrρ
  have hRpi : R ≤ Real.pi / Real.sqrt K := min_le_right _ _
  refine ⟨R, hR, hRρ, hRpi, ?_⟩
  intro p hRm
  have hCGT := intrInj_ge_cgt_of_ball (I := I) g hEnorm p hK hR hRρ hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRr))
    (r₀ := R / 8) (s := R / 8) (by positivity)
    (by linarith) (by linarith)
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  simpa only [hhalf, hadd] using hCGT

local instance localCGTMeasurableE : MeasurableSpace E := borel E
local instance localCGTBorelE : BorelSpace E := ⟨rfl⟩

theorem intrInj_ge_vol_of_local_ball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {K R r₀ s q : Real} {v : ENNReal}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRmBall : ∀ y : M, y ∈ Metric.eball p (ENNReal.ofReal (3 * R / 4)) →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
        (metricRm04At (I := I) (M := M) g y)) ≤ K)
    (hloc : IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball (0 : E) R))
    (hr₀ : 0 < r₀) (hs : 0 < s)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (hq : 0 ≤ q)
    (hRicBall : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal (r₀ + s) →
      ∀ w : TangentSpace I y,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) * g.inner y w w ≤
          ricciTensor (I := I) g y w w)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal s)))
    (hvol : v ≤ riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}) :
    ENNReal.ofReal (r₀ / 2) * v /
        (((volume : Measure
            (EuclideanSpace Real (Fin (Module.finrank Real E)))).toSphere Set.univ) *
          ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) s) +
        (volume : Measure E).toSphere Set.univ *
          ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) (r₀ + s)))
      ≤ InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  classical
  let V : ENNReal :=
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
  let P : ENNReal := intrinsicPullVol (I := I) g hEnorm p (r₀ + s)
  let D : ENNReal :=
    ((volume : Measure
        (EuclideanSpace Real (Fin (Module.finrank Real E)))).toSphere Set.univ) *
      ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) s) +
    (volume : Measure E).toSphere Set.univ *
      ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) (r₀ + s))
  have hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (metricRm04At (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K := by
    intro z hz
    refine intrinsicFrame_curvatureNorm_le_of_ball (I := I) g hEnorm p (ρ := 3 * R / 4) ?_ ?_
    · intro y hy
      apply hRmBall
      change edist y p < ENNReal.ofReal (3 * R / 4)
      rw [edist_comm, IsRiemannianManifold.out (I := I) p y]
      exact hy
    · linarith
  have hno : ∀ z, z ∈ Metric.ball (0 : E) (r₀ + s) → z ≠ 0 →
      ∀ t, t ∈ Ioo (0 : Real) 1 →
        ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
          ((t • Exponential.NormalCoordinates.normalFrame (I := I) g p z : TangentSpace I p) : E) := by
    intro z hz hz0 t ht
    have htz : t • z ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      calc
        t * ‖z‖ < 1 * ‖z‖ :=
          mul_lt_mul_of_pos_right ht.2 (norm_pos_iff.mpr hz0)
        _ = ‖z‖ := one_mul _
        _ < r₀ + s := hz
        _ < R := by linarith
    have hraw := Exponential.Intrinsic.Framed.framedExp_not_conj (I := I) g hEnorm p (t • z)
      (hloc ⟨t • z, htz⟩)
    simpa only [map_smul] using hraw
  have hV :
      V ≤ ((volume : Measure
          (EuclideanSpace Real (Fin (Module.finrank Real E)))).toSphere Set.univ) *
        ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) s) := by
    simpa only [V] using
      (Volume.Bishop.riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
        (I := I) g hEnorm p hq hs hcpt
        (fun y w hy => hRicBall y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) w))
  have hP :
      P ≤ (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) (r₀ + s)) := by
    simpa only [P] using
      (intrinsicPullVol_le_hyperbolic_of_ricciBoundedBelowOn (I := I) g hEnorm p hq
        (add_pos hr₀ hs) hno
        (fun y hy w => hRicBall y hy w))
  have hDen : V + P ≤ D := by
    simpa only [D] using add_le_add hV hP
  have hcgt :
      ENNReal.ofReal (r₀ / 2) * V / (V + P) ≤
        InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
    simpa only [V, P] using
      (intrinsicInjRadius_ge_cheeger_gromov_taylor_on (I := I) (K := K) (R := R) (r₀ := r₀)
        (s := s) g hEnorm p hK hR hRpi hRm hloc hr₀ hfit hquarter)
  have hvolV : v ≤ V := by simpa only [V] using hvol
  exact
    (ENNReal.div_le_div
      (mul_le_mul_right hvolV (ENNReal.ofReal (r₀ / 2))) hDen).trans hcgt

variable [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem intrInj_ge_vol_of_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {K ρ R r₀ s q : ℝ} {v : ENNReal}
    (hK : 0 < K) (hR : 0 < R) (hRρ : R ≤ ρ)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    (herror : ∀ a : ℝ, 0 ≤ a → a ≤ R →
      gronwallBound 0 (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1)
        (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1 ≤ 1 / 4)
    (hr₀ : 0 < r₀) (hs : 0 < s)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hvol : v ≤ riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}) :
    ENNReal.ofReal (r₀ / 2) * v /
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ *
          ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s) +
        (volume : Measure E).toSphere Set.univ *
          ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r₀ + s))) ≤
      InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  have hball : ∀ y : M, y ∈ Metric.eball p (ENNReal.ofReal (3 * R / 4)) →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K := by
    intro y hy
    apply hRm
    have hy' : edist y p < ENNReal.ofReal (3 * R / 4) := by
      change edist y p < ENNReal.ofReal (3 * R / 4) at hy
      exact hy
    rw [edist_comm, IsRiemannianManifold.out (I := I) p y] at hy'
    exact hy'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact intrinsicInj_ge_vol (I := I) g hEnorm p hK hR hRpi hball
    (Comparison.Jacobi.intrinsicFrame_localOn_of_gronwall (I := I) g hEnorm p hK.le hRρ hRm herror)
    hr₀ hs hfit hquarter hq hRic hvol

theorem exists_uniform_local_volume_inj_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ρ K q : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧ R ≤ Real.pi / Real.sqrt K ∧
      ∀ (p : M) (v : ENNReal),
      (∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
          (metricRm04At (I := I) g y)) ≤ K) →
      v ≤ riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I p y < ENNReal.ofReal (R / 8)} →
      ENNReal.ofReal (R / 16) * v /
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ *
            ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R / 8)) +
          (volume : Measure E).toSphere Set.univ *
            ENNReal.ofReal (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R / 4))) ≤
        InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  obtain ⟨r, hr, hrρ, herror⟩ :=
    Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale (Module.finrank ℝ E) hρ hK.le
  let R : ℝ := min r (Real.pi / Real.sqrt K)
  have hR : 0 < R := lt_min hr (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))
  have hRr : R ≤ r := min_le_left _ _
  have hRρ : R ≤ ρ := hRr.trans hrρ
  have hRpi : R ≤ Real.pi / Real.sqrt K := min_le_right _ _
  refine ⟨R, hR, hRρ, hRpi, ?_⟩
  intro p v hRm hvol
  have hCGT := intrInj_ge_vol_of_ball (I := I) g hEnorm p hK hR hRρ hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRr))
    (r₀ := R / 8) (s := R / 8) (by positivity) (by positivity)
    (by linarith) (by linarith) hq hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  simpa only [hhalf, hadd] using hCGT

end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
