module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.ExponentialBallCovering
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperBallExhaustion

public section


noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
theorem sigmaBall_nesting
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) {α β : Nat}
    (hfreq : ∃ᶠ k in atTop, BInter hd D P L.lamInf α β (L.φ k))
    (k : Nat) (hk : BInter hd D P L.lamInf α β (L.φ k))
    {x y : (X.obj (L.φ k)).M}
    (hx : seqCenter hd D P (L.φ k) α = some x)
    (hy : seqCenter hd D P (L.φ k) β = some y) :
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    Metric.ball x (16 * L.lamInf α) ⊆
      Metric.ball y ((exponentialBallRadiusFactor hd D / 2) * L.lamInf β) := by
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have : ProperSpace (X.obj (L.φ k)).M := (P (L.φ k)).proper
  obtain ⟨x', y', hx', hy', hmeet⟩ := hk
  have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
  have hyy : y' = y := Option.some.inj (hy'.symm.trans hy)
  rw [hxx, hyy] at hmeet
  obtain ⟨w, hwx, hwy⟩ := Set.not_disjoint_iff.mp hmeet
  rw [Metric.mem_ball] at hwx hwy
  have hdxy : dist x y < 5 * L.lamInf α + 5 * L.lamInf β := by
    have htri := dist_triangle x w y
    rw [dist_comm w x] at hwx
    linarith
  have hlamBetaPos : 0 < L.lamInf β := hd.lambda_pos hD (L.rInf β)
  have hAlphaZero : L.lamInf α ≤ hd.lambda D 0 :=
    hd.lambda_antitone hD (L.rInf_mem α).1
  have hBetaZero : L.lamInf β ≤ hd.lambda D 0 :=
    hd.lambda_antitone hD (L.rInf_mem β).1
  have hclose := L.rInf_close hd P hfreq
  have hgap : L.rInf β - L.rInf α ≤ 10 * hd.lambda D 0 := by
    linarith
  have hratio :
      L.lamInf α ≤
        Real.exp (hd.C * (10 * hd.lambda D 0)) * L.lamInf β :=
    hd.lambda_exp_le hD hgap
  set E1 := Real.exp (hd.C * (10 * hd.lambda D 0)) with hE1
  set E2 := Real.exp (hd.C * (20 * hd.lambda D 0)) with hE2
  have hE1ge1 : (1 : Real) ≤ E1 := by
    rw [hE1, show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    exact mul_nonneg hd.C_nonneg (by linarith [(hd.lambda_pos hD 0).le])
  have hEmul : E1 * E1 = E2 := by
    rw [hE1, hE2, ← Real.exp_add]
    congr 1
    ring
  have hE12 : E1 ≤ E2 := by
    nlinarith
  have hE2ge1 : (1 : Real) ≤ E2 := hE1ge1.trans hE12
  have hAlphaBeta : L.lamInf α ≤ E2 * L.lamInf β := by
    exact hratio.trans (mul_le_mul_of_nonneg_right hE12 hlamBetaPos.le)
  have hBetaBeta : L.lamInf β ≤ E2 * L.lamInf β := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hE2ge1 hlamBetaPos.le
  have hscalePos : 0 < E2 * L.lamInf β :=
    mul_pos (zero_lt_one.trans_le hE2ge1) hlamBetaPos
  refine Metric.ball_subset_ball' ?_
  have hdist : 16 * L.lamInf α + dist x y < 26 * (E2 * L.lamInf β) := by
    nlinarith
  have hfac : 26 * (E2 * L.lamInf β) ≤
      (exponentialBallRadiusFactor hd D / 2) * L.lamInf β := by
    rw [exponentialBallRadiusFactor, ← hE2]
    nlinarith [hscalePos]
  linarith

theorem pair_exp_maps
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (α β : Fin (pb.A r))
    (hfreq : ∃ᶠ j in atTop, BInter hd D P L.lamInf (α : Nat) (β : Nat) (L.φ j))
    (k : Nat) (hk : BInter hd D P L.lamInf (α : Nat) (β : Nat) (L.φ k))
    {x y : (X.obj (L.φ k)).M}
    (hx : seqCenter hd D P (L.φ k) (α : Nat) = some x)
    (hy : seqCenter hd D P (L.φ k) (β : Nat) = some y)
    (hrad : ExponentialBallRadiusAt (I := I) hd D P L pb r
      (exponentialBallRadiusFactor hd D) k)
    (hmetric :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      ∀ z : E, (X.obj (L.φ k)).metric.inner x z z ≤ 2 * ‖z‖ ^ 2)
    (hhalf :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      (1 / 2 : Real) ≤
        Exponential.GaussLemma.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y)
    (hgp :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat) <
        Exponential.GaussLemma.metricCoerciveExpRadius
          (I := I) (X.obj (L.φ k)).metric y) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    Set.MapsTo
      (fun z : E => DifferentialGeometry.Geometry.Comparison.NormalCoordinates.expMapDiffeo
        (I := I) (X.obj (L.φ k)).metric x z)
      (Metric.ball 0 (8 * L.lamInf (α : Nat)))
      ((fun v : E => DifferentialGeometry.Geometry.Exponential.expMap
        (I := I) (X.obj (L.φ k)).metric y (show TangentSpace I y from v)) ''
          Metric.ball 0 (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat))) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : SigmaCompactSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have hExp :
      (1 : Real) ≤ Real.exp (hd.C * (20 * hd.lambda D 0)) := by
    rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr
      (mul_nonneg hd.C_nonneg (by nlinarith [(hd.lambda_pos hD 0).le]))
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor hd D := by
    rw [exponentialBallRadiusFactor]
    nlinarith
  have hsourceC2 :
      8 * L.lamInf (α : Nat) ≤
        Exponential.GaussLemma.expMapC2Radius
          (I := I) (X.obj (L.φ k)).metric x := by
    calc
      8 * L.lamInf (α : Nat) ≤
          exponentialBallRadiusFactor hd D * L.lamInf (α : Nat) :=
        mul_le_mul_of_nonneg_right hfactor
          (hd.lambda_pos hD (L.rInf (α : Nat))).le
      _ ≤ Exponential.GaussLemma.expMapC2Radius
            (I := I) (X.obj (L.φ k)).metric x := (hrad α x hx).2
  have hsource := CheegerGromov.Pointed.Metric.exp_sigma_maps (I := I) (X.obj (L.φ k))
    (P (L.φ k)).ms (P (L.φ k)).realizes x hmetric hsourceC2
  have hnest := L.sigmaBall_nesting hd hD P hfreq k hk hx hy
  have hApos : 0 < exponentialBallRadiusFactor hd D * L.lamInf (β : Nat) :=
    mul_pos (exponential_ball_radius_factor_pos hd D) (hd.lambda_pos hD (L.rInf (β : Nat)))
  have hcoercPos :
      0 < Exponential.GaussLemma.metricCoerciveConst
        (I := I) (X.obj (L.φ k)).metric y :=
    Exponential.GaussLemma.metricCoerciveConst_pos
      (I := I) (X.obj (L.φ k)).metric y
  have hsqrtPos :
      0 < Real.sqrt (Exponential.GaussLemma.metricCoerciveConst
        (I := I) (X.obj (L.φ k)).metric y) := Real.sqrt_pos.mpr hcoercPos
  have hsqrtHalf :
      Real.sqrt (1 / 2 : Real) ≤
        Real.sqrt (Exponential.GaussLemma.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y) := Real.sqrt_le_sqrt hhalf
  have hhalfLt : (1 / 2 : Real) < Real.sqrt (1 / 2 : Real) := by
    have hsqrtSq := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1 / 2)
    have hsqrtNonneg := Real.sqrt_nonneg (1 / 2 : Real)
    nlinarith
  have hhalfSqrt :
      (1 / 2 : Real) < Real.sqrt
        (Exponential.GaussLemma.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y) := hhalfLt.trans_le hsqrtHalf
  have hcoord :
      ((exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat)) /
          Real.sqrt (Exponential.GaussLemma.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) <
        exponentialBallRadiusFactor hd D * L.lamInf (β : Nat) := by
    rw [div_lt_iff₀ hsqrtPos]
    calc
      (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat) =
          (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) * (1 / 2 : Real) := by ring
      _ < (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) *
          Real.sqrt (Exponential.GaussLemma.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) :=
        mul_lt_mul_of_pos_left hhalfSqrt hApos
  have htarget := CheegerGromov.Pointed.Metric.properBall_to_exp (I := I) (X.obj (L.φ k))
    (P (L.φ k)).ms (P (L.φ k)).realizes
    (c := y) (R := (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat))
    (σ := exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) hgp hcoord
  intro z hz
  have hzC2 : ‖z‖ < Exponential.GaussLemma.expMapC2Radius
      (I := I) (X.obj (L.φ k)).metric x := by
    have hz8 : ‖z‖ < 8 * L.lamInf (α : Nat) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hz8.trans_le hsourceC2
  have hzSource := Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius
    (I := I) (X.obj (L.φ k)).metric x hzC2
  change DifferentialGeometry.Geometry.Comparison.NormalCoordinates.expMapDiffeo
    (I := I) (X.obj (L.φ k)).metric x z ∈ _
  rw [DifferentialGeometry.Geometry.Comparison.NormalCoordinates.expMapDiffeo_apply_eq
    (I := I) (X.obj (L.φ k)).metric x hzSource]
  exact htarget (Metric.ball_subset_closedBall (hnest (hsource hz)))


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData
