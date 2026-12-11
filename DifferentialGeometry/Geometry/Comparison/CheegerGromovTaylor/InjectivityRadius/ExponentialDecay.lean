module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.BallVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.VolumeOverlap
public import DifferentialGeometry.Geometry.Comparison.Jacobi.FrameBounds

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering

public section

set_option autoImplicit false


open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open _root_.Bundle _root_.Manifold MeasureTheory _root_.Metric Set
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Chart

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle
  PointedRiemannianManifold.riemBundle PointedRiemannianManifold.riemInner
  PointedRiemannianManifold.riemBundle_cont PointedRiemannianManifold.emetricSpace

lemma hyperbolicRadialVolume_add_le_exp_mul
    (d : Nat) {q s D : Real} (hq : 0 ≤ q) (hs : 0 < s) (hD : 0 ≤ D) :
    hyperbolicRadialVolume q d (D + s) ≤
      (2 ^ (d + 1) * Real.exp (q * (d : Real) * s)) *
        Real.exp ((q * (d : Real) + (d + 1 : Nat) / s) * D) *
          hyperbolicRadialVolume q d s := by
  have hsR : s ≤ D + s := by linarith
  have hratio := Volume.Segment.hyperbolicRadialVolume_ratio_le d hq hs hsR
  have hsdiv : 0 ≤ D / s := div_nonneg hD hs.le
  have hone : 1 + D / s ≤ Real.exp (D / s) := by
    simpa only [add_comm] using Real.add_one_le_exp (D / s)
  have hfrac : (D + s) / (s / 2) = 2 * (1 + D / s) := by
    field_simp
    ring
  have hbase : 0 ≤ 2 * (1 + D / s) := by positivity
  have hpow :
      ((D + s) / (s / 2)) ^ (d + 1) ≤
        (2 * Real.exp (D / s)) ^ (d + 1) := by
    rw [hfrac]
    exact pow_le_pow_left₀ hbase
      (mul_le_mul_of_nonneg_left hone (by norm_num)) _
  calc
    hyperbolicRadialVolume q d (D + s)
        ≤ Real.exp (q * (d : Real) * (D + s)) *
            ((D + s) / (s / 2)) ^ (d + 1) *
              hyperbolicRadialVolume q d s := hratio
    _ ≤ Real.exp (q * (d : Real) * (D + s)) *
            (2 * Real.exp (D / s)) ^ (d + 1) *
              hyperbolicRadialVolume q d s := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
            ((pow_nonneg (by positivity : 0 ≤ s / 2) _).trans
              (Volume.Segment.hyperbolicRadialVolume_ge d hq hs))
    _ = (2 ^ (d + 1) * Real.exp (q * (d : Real) * s)) *
          Real.exp ((q * (d : Real) + (d + 1 : Nat) / s) * D) *
            hyperbolicRadialVolume q d s := by
          rw [mul_pow, ← Real.exp_nat_mul (D / s) (d + 1)]
          calc
            Real.exp (q * (d : Real) * (D + s)) *
                  (2 ^ (d + 1) *
                    Real.exp ((d + 1 : Nat) * (D / s))) *
                  hyperbolicRadialVolume q d s =
                2 ^ (d + 1) *
                  (Real.exp (q * (d : Real) * (D + s)) *
                    Real.exp ((d + 1 : Nat) * (D / s))) *
                  hyperbolicRadialVolume q d s := by ring
            _ = 2 ^ (d + 1) *
                  Real.exp
                    (q * (d : Real) * (D + s) +
                      (d + 1 : Nat) * (D / s)) *
                  hyperbolicRadialVolume q d s := by
                rw [Real.exp_add]
            _ = 2 ^ (d + 1) *
                  Real.exp
                    (q * (d : Real) * s +
                      (q * (d : Real) + (d + 1 : Nat) / s) * D) *
                  hyperbolicRadialVolume q d s := by
                congr 3
                ring
            _ = (2 ^ (d + 1) * Real.exp (q * (d : Real) * s)) *
                  Real.exp
                    ((q * (d : Real) + (d + 1 : Nat) / s) * D) *
                  hyperbolicRadialVolume q d s := by
                rw [Real.exp_add]
                ring

lemma ofReal_add_mul {a b c : Real}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal c +
        ENNReal.ofReal b * ENNReal.ofReal c =
      ENNReal.ofReal ((a + b) * c) := by
  rw [← add_mul, ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_mul (add_nonneg ha hb)]

lemma add_two_mul_lt_five_mul_of_pos {s : Real} (hs : 0 < s) :
    s + 2 * s < 5 * s := by
  nlinarith

lemma lt_five_mul_div_four_of_pos {s : Real} (hs : 0 < s) :
    s < (5 * s) / 4 := by
  nlinarith

lemma shift_exp_mul_inv_eq
    {shift lower s C D : Real} (hshift : shift ≠ 0) :
    (shift * Real.exp (C * D)) *
        ((lower / shift) * s * Real.exp (-C * D)) = lower * s := by
  field_simp
  calc
    Real.exp (C * D) * lower * s * Real.exp (-(C * D)) =
        lower * s * (Real.exp (C * D) * Real.exp (-(C * D))) := by ring
    _ = lower * s := by
      rw [← Real.exp_add]
      ring_nf
      norm_num

lemma decay_ratio_mul_pow_div_eq
    {lower tau b shift spheres upper e : Real} (n : Nat)
    (hshift : shift ≠ 0) (hspheres : spheres ≠ 0)
    (hupper : upper ≠ 0) (htau : tau ≠ 0) (hb : b ≠ 0) :
    ((tau * b) / 2) *
          ((lower / shift) * (tau * b) ^ n * e) /
        (spheres * (upper * (tau * b) ^ n)) =
      (lower * tau / (2 * shift * spheres * upper)) * b * e := by
  field_simp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem decay_of_curvatureBound
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    {K rho : Real} (hK : 0 ≤ K) (hrho : 0 < rho)
    (hRm : Volume.Ball.Rm04GlobalBound (I := I) (M := Y.M) Y.metric K)
    (hbase : Bounds.HasInjRadiusAt (I := I) Y Y.basepoint rho) :
    exists a C : Real, 0 < a ∧ 0 ≤ C ∧
      ∀ x : Y.M,
        Bounds.HasInjRadiusAt (I := I) Y x
          (a * rho ^ Module.finrank Real E *
            Real.exp (-C *
              (riemannianEDist I Y.basepoint x).toReal)) := by
  classical
  let : IsManifold I 1 Y.M :=
    IsManifold.of_le (I := I) (M := Y.M) (n := ∞) (by decide)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let : ConnectedSpace Y.M := hconn
  have : IsRiemannianManifold I Y.M := ⟨fun _ _ => rfl⟩
  let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := Y.M) Y.metric := by
    intro y w
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) Y.metric y w
  let Kpos : Real := K + 1
  have hKpos : 0 < Kpos := by
    dsimp only [Kpos]
    linarith
  obtain ⟨rCtrl, hrCtrl, _hrCtrlOne, hcontrol⟩ :=
    Comparison.Jacobi.exists_uniform_intrinsicFrame_metric_bounds_and_localDiffeomorph (I := I) Y.metric hEnorm
      (R := 1) (K := K) one_pos hK
  have hcontrolX : ∀ x : Y.M,
      (∀ z ∈ Metric.ball (0 : E) rCtrl, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤
            intrinsicFrameMetric (I := I) Y.metric hEnorm x z v v ∧
          intrinsicFrameMetric (I := I) Y.metric hEnorm x z v v ≤
            2 * ‖v‖ ^ 2) ∧
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I ∞
        (intrinsicFramedExp (I := I) Y.metric hEnorm x)
        (Metric.ball (0 : E) rCtrl) := by
    intro x
    have hx := hcontrol x (fun y _ => hRm y)
    exact ⟨hx.1, hx.2.2.2⟩
  let n : Nat := Module.finrank Real E
  let d : Nat := n - 1
  let b : Real := min rho 1
  let q : Real := (n : Real) * Real.sqrt K
  let tau : Real :=
    min (rCtrl / 10)
      (min (Real.pi / (10 * Real.sqrt Kpos)) (1 / 2))
  let s : Real := tau * b
  let dens : Real :=
    Real.sqrt (((1 / 2 : Real) * Volume.Intrinsic.modelCoeffMin (E := E) ^ 2) ^ n)
  let unitVol : Real :=
    ((modelHaar (E := E)) (Metric.ball (0 : E) 1)).toReal
  let lowerC : Real := dens * unitVol
  let shiftC : Real :=
    2 ^ n * Real.exp (q * (d : Real) * s)
  let sphereB : Real :=
    (((volume : Measure
      (EuclideanSpace Real (Fin n))).toSphere Set.univ)).toReal
  let sphereP : Real :=
    (((volume : Measure E).toSphere Set.univ)).toReal
  let upperC : Real :=
    2 ^ n * Real.exp (q * (d : Real) * (2 * s))
  let a0 : Real :=
    lowerC * tau /
      (2 * shiftC * (sphereB + sphereP) * upperC)
  let a : Real := a0 * b ^ n / rho ^ n
  let Cdecay : Real := q * (d : Real) + (n : Real) / s
  have hn : 0 < n := by
    exact Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hb : 0 < b := lt_min hrho one_pos
  have hb1 : b ≤ 1 := min_le_right _ _
  have hKnonneg : 0 ≤ K := hK
  have hsqrtKpos : 0 < Real.sqrt Kpos := Real.sqrt_pos.mpr hKpos
  have htau : 0 < tau := by
    dsimp only [tau]
    apply lt_min
    · positivity
    · apply lt_min
      · exact div_pos Real.pi_pos (mul_pos (by norm_num) hsqrtKpos)
      · norm_num
  have hs : 0 < s := mul_pos htau hb
  have hq : 0 ≤ q := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hdens : 0 < dens := by
    dsimp only [dens]
    apply Real.sqrt_pos.mpr
    apply pow_pos
    exact mul_pos (by norm_num) (sq_pos_of_pos (Volume.Intrinsic.modelCoeffMin_pos (E := E)))
  have hunit : 0 < unitVol := by
    dsimp only [unitVol]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos (modelHaar (E := E)) (0 : E) one_pos).ne'
      measure_ball_lt_top.ne
  have hlower : 0 < lowerC := mul_pos hdens hunit
  have hshift : 0 < shiftC :=
    mul_pos (pow_pos (by norm_num) _) (Real.exp_pos _)
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  have hfinEucl :
      0 < Module.finrank Real (EuclideanSpace Real (Fin n)) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hn
  let : Nontrivial (EuclideanSpace Real (Fin n)) :=
    Module.nontrivial_of_finrank_pos hfinEucl
  have hsphereB : 0 < sphereB := by
    dsimp only [sphereB]
    exact ENNReal.toReal_pos
      (Measure.measure_univ_pos.mpr
        (Measure.toSphere_ne_zero
          (volume : Measure (EuclideanSpace Real (Fin n))))).ne'
      (measure_lt_top _ _).ne
  have hsphereP : 0 ≤ sphereP := ENNReal.toReal_nonneg
  have hspheres : 0 < sphereB + sphereP :=
    add_pos_of_pos_of_nonneg hsphereB hsphereP
  have hupper : 0 < upperC :=
    mul_pos (pow_pos (by norm_num) _) (Real.exp_pos _)
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    positivity
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hCdecay : 0 ≤ Cdecay := by
    dsimp only [Cdecay]
    exact add_nonneg (mul_nonneg hq (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) hs.le)
  refine ⟨a, Cdecay, ha, hCdecay, ?_⟩
  intro x
  refine ⟨?_, ?_⟩
  · dsimp only [a]
    positivity
  · intro hcomplete'
    let : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete'
    have htauCtrl : tau ≤ rCtrl / 10 := by
      exact min_le_left _ _
    have htauPi :
        tau ≤ Real.pi / (10 * Real.sqrt Kpos) := by
      exact (min_le_right _ _).trans (min_le_left _ _)
    have htauHalf : tau ≤ 1 / 2 := by
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hsTau : s ≤ tau := by
      dsimp only [s]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hb1 htau.le)
    have hsRho : s < rho := by
      have hsb : s ≤ (1 / 2 : Real) * b := by
        dsimp only [s]
        exact mul_le_mul_of_nonneg_right htauHalf hb.le
      have hbRho : b ≤ rho := min_le_left _ _
      linarith
    have hfiveCtrl : 5 * s < rCtrl := by
      have hfiveTau : 5 * tau ≤ rCtrl / 2 := by
        calc
          5 * tau ≤ 5 * (rCtrl / 10) :=
            mul_le_mul_of_nonneg_left htauCtrl (by norm_num)
          _ = rCtrl / 2 := by ring
      linarith
    have hsCtrl : s < rCtrl := by
      linarith
    have hpiHalf :
        Real.pi / (2 * Real.sqrt Kpos) ≤
          Real.pi / Real.sqrt Kpos := by
      have hpiDiv : 0 < Real.pi / Real.sqrt Kpos :=
        div_pos Real.pi_pos hsqrtKpos
      have heq :
          Real.pi / (2 * Real.sqrt Kpos) =
            (1 / 2 : Real) * (Real.pi / Real.sqrt Kpos) := by
        field_simp
      rw [heq]
      exact mul_le_of_le_one_left hpiDiv.le (by norm_num)
    have hfivePi :
        5 * s ≤ Real.pi / Real.sqrt Kpos := by
      calc
        5 * s ≤ 5 * tau :=
          mul_le_mul_of_nonneg_left hsTau (by norm_num)
        _ ≤ Real.pi / (2 * Real.sqrt Kpos) := by
          calc
            5 * tau ≤ 5 * (Real.pi / (10 * Real.sqrt Kpos)) :=
              mul_le_mul_of_nonneg_left htauPi (by norm_num)
            _ = Real.pi / (2 * Real.sqrt Kpos) := by
              field_simp
              ring
        _ ≤ Real.pi / Real.sqrt Kpos := hpiHalf
    have hmetricCtrl :
        ∀ z ∈ Metric.ball (0 : E) rCtrl, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤
              intrinsicFrameMetric (I := I) Y.metric hEnorm x z v v ∧
            intrinsicFrameMetric (I := I) Y.metric hEnorm x z v v ≤
              2 * ‖v‖ ^ 2 := by
      exact (hcontrolX x).1
    have hlocalCtrl :
        IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I ∞
          (intrinsicFramedExp (I := I) Y.metric hEnorm x)
          (Metric.ball (0 : E) rCtrl) := by
      exact (hcontrolX x).2
    have hlocalS :
        IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I ∞
          (intrinsicFramedExp (I := I) Y.metric hEnorm
            Y.basepoint)
          (Metric.ball (0 : E) s) := by
      intro z
      exact (hcontrolX Y.basepoint).2
        ⟨z.1, _root_.Metric.ball_subset_ball hsCtrl.le z.2⟩
    have hinjS :
        InjOn
          (intrinsicFramedExp (I := I) Y.metric hEnorm
            Y.basepoint)
          (Metric.ball (0 : E) s) := by
      exact hbase.injOn_ball hcomplete' hsRho
    obtain ⟨baseChart⟩ :=
      Intrinsic.Framed.exists_intrinsic_ball_chart (I := I) Y.metric hEnorm
        Y.basepoint hlocalS hinjS
    have hmetricS :
        ∀ z ∈ Metric.ball (0 : E) s, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤
              intrinsicFrameMetric (I := I) Y.metric hEnorm
                Y.basepoint z v v ∧
            intrinsicFrameMetric (I := I) Y.metric hEnorm
                Y.basepoint z v v ≤
              2 * ‖v‖ ^ 2 := by
      intro z hz v
      apply (hcontrolX Y.basepoint).1 z
      exact _root_.Metric.ball_subset_ball hsCtrl.le hz
    let V0 : ENNReal :=
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := Y.M)
        Y.metric
        {y : Y.M |
          riemannianEDist I Y.basepoint y <
            ENNReal.ofReal s}
    have hV0raw :
        ENNReal.ofReal dens *
            (modelHaar (E := E)) (Metric.ball (0 : E) s) ≤ V0 := by
      simpa only [dens, V0, Comparison.Convexity.smallNormalBall] using
        (Volume.Intrinsic.intrinsicBall_vol_ge (I := I) Y.metric hEnorm
          Y.basepoint hs baseChart hmetricS)
    have hunitEq :
        (modelHaar (E := E)) (Metric.ball (0 : E) 1) =
          ENNReal.ofReal unitVol := by
      exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hspow : 0 ≤ s ^ n := pow_nonneg hs.le _
    have hV0 :
        ENNReal.ofReal (lowerC * s ^ n) ≤ V0 := by
      calc
        ENNReal.ofReal (lowerC * s ^ n) =
            (ENNReal.ofReal dens * ENNReal.ofReal unitVol) *
              ENNReal.ofReal (s ^ n) := by
          rw [ENNReal.ofReal_mul hlower.le,
            ENNReal.ofReal_mul hdens.le]
        _ = ENNReal.ofReal dens *
            (ENNReal.ofReal (s ^ n) *
              (modelHaar (E := E)) (Metric.ball (0 : E) 1)) := by
          rw [hunitEq]
          ac_rfl
        _ = ENNReal.ofReal dens *
            (modelHaar (E := E)) (Metric.ball (0 : E) s) := by
          rw [Volume.Ball.modelHaar_ball (E := E) hs]
        _ ≤ V0 := hV0raw
    let D : Real := (edist x Y.basepoint).toReal
    have hD : 0 ≤ D := by
      exact ENNReal.toReal_nonneg
    have hedistTop :
        edist x Y.basepoint ≠ (⊤ : ENNReal) := by
      rw [IsRiemannianManifold.out (I := I)]
      exact riemannianEDist_ne_top (I := I) x Y.basepoint
    have hdist :
        riemannianEDist I Y.basepoint x =
          ENNReal.ofReal D := by
      rw [← IsRiemannianManifold.out (I := I)]
      dsimp only [D]
      rw [edist_comm]
      exact (ENNReal.ofReal_toReal hedistTop).symm
    let Vx : ENNReal :=
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := Y.M)
        Y.metric
        {y : Y.M |
          riemannianEDist I x y < ENNReal.ofReal s}
    let VxR : ENNReal :=
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := Y.M)
        Y.metric
        {y : Y.M |
          riemannianEDist I x y < ENNReal.ofReal (D + s)}
    have hV0shift : V0 ≤ VxR := by
      exact measure_mono
        (Volume.Segment.edistBall_shift (I := I) (a := Y.basepoint) (b := x)
          (t := D) (ρ := s) hdist.le hD hs.le)
    have hRic :
        RicciBoundedBelow (I := I) Y.metric
          (-(((n - 1 : Nat) : Real) * q ^ 2)) := by
      by_cases hn1 : n = 1
      · have hzero : ((n - 1 : Nat) : Real) * q ^ 2 = 0 := by
          rw [hn1]
          norm_num
        rw [hzero, neg_zero]
        exact ricci_dim1_bddBelow (by simpa only [n] using hn1)
          Y.metric
      · have hn2 : 2 ≤ n := by
          omega
        have hsrc :
            RicciBoundedBelow (I := I) Y.metric
              (-((n : Real) ^ 2 * K)) :=
          ricciLower_of_rm (I := I) Y.metric
            (by
              simpa only [n,
                Comparison.Volume.Ball.Rm04GlobalBound] using
                hRm)
        have hq2 : q ^ 2 = (n : Real) ^ 2 * K := by
          dsimp only [q]
          rw [mul_pow, Real.sq_sqrt hKnonneg]
        intro y v
        have hinner :
            0 ≤ Y.metric.inner y v v := by
          rcases eq_or_ne v 0 with hv | hv
          · subst hv
            simp
          · exact (Y.metric.pos y v hv).le
        have hkappa :
            -(((n - 1 : Nat) : Real) * q ^ 2) ≤
              -((n : Real) ^ 2 * K) := by
          rw [neg_le_neg_iff, hq2]
          have hone : (1 : Real) ≤ ((n - 1 : Nat) : Real) := by
            have : 1 ≤ n - 1 := by omega
            exact_mod_cast this
          have hbaseSq : 0 ≤ (n : Real) ^ 2 * K :=
            mul_nonneg (sq_nonneg _) hKnonneg
          calc
            (n : Real) ^ 2 * K = 1 * ((n : Real) ^ 2 * K) := by
              rw [one_mul]
            _ ≤ ((n - 1 : Nat) : Real) * ((n : Real) ^ 2 * K) :=
              mul_le_mul_of_nonneg_right hone hbaseSq
        calc
          -(((n - 1 : Nat) : Real) * q ^ 2) *
                Y.metric.inner y v v
              ≤ -((n : Real) ^ 2 * K) *
                  Y.metric.inner y v v :=
            mul_le_mul_of_nonneg_right hkappa hinner
          _ ≤ ricciTensor (I := I) Y.metric y v v := hsrc y v
    have hdSucc : d + 1 = n := by
      dsimp only [d]
      omega
    have hrel :
        VxR * ENNReal.ofReal (hyperbolicRadialVolume q d s) ≤
          ENNReal.ofReal (hyperbolicRadialVolume q d (D + s)) * Vx := by
      simpa only [VxR, Vx, d, n] using
        (Volume.Segment.Polar.segmentBall_vol_rel (I := I) Y.metric hEnorm x hq hs
          (by linarith : s ≤ D + s) hRic)
    have hmodelShift :
        hyperbolicRadialVolume q d (D + s) ≤
          (shiftC * Real.exp (Cdecay * D)) * hyperbolicRadialVolume q d s := by
      simpa only [shiftC, Cdecay, hdSucc, mul_assoc] using
        (hyperbolicRadialVolume_add_le_exp_mul d hq hs hD)
    have hcoeffNonneg :
        0 ≤ shiftC * Real.exp (Cdecay * D) :=
      mul_nonneg hshift.le (Real.exp_pos _).le
    have hmodelShiftE :
        ENNReal.ofReal (hyperbolicRadialVolume q d (D + s)) ≤
          ENNReal.ofReal (shiftC * Real.exp (Cdecay * D)) *
            ENNReal.ofReal (hyperbolicRadialVolume q d s) := by
      calc
        ENNReal.ofReal (hyperbolicRadialVolume q d (D + s))
            ≤ ENNReal.ofReal
                ((shiftC * Real.exp (Cdecay * D)) * hyperbolicRadialVolume q d s) :=
          ENNReal.ofReal_le_ofReal hmodelShift
        _ = ENNReal.ofReal (shiftC * Real.exp (Cdecay * D)) *
              ENNReal.ofReal (hyperbolicRadialVolume q d s) := by
          rw [ENNReal.ofReal_mul hcoeffNonneg]
    have hmodelSPos : 0 < hyperbolicRadialVolume q d s :=
      hyperbolicRadialVolume_pos hq hs
    have hmodelS0 :
        ENNReal.ofReal (hyperbolicRadialVolume q d s) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hmodelSPos
    have hVxRel :
        VxR ≤ ENNReal.ofReal (shiftC * Real.exp (Cdecay * D)) * Vx := by
      apply
        (ENNReal.mul_le_mul_iff_left hmodelS0 ENNReal.ofReal_ne_top).mp
      calc
        VxR * ENNReal.ofReal (hyperbolicRadialVolume q d s)
            ≤ ENNReal.ofReal (hyperbolicRadialVolume q d (D + s)) * Vx := hrel
        _ ≤ (ENNReal.ofReal (shiftC * Real.exp (Cdecay * D)) *
                ENNReal.ofReal (hyperbolicRadialVolume q d s)) * Vx := by
          gcongr
        _ = (ENNReal.ofReal (shiftC * Real.exp (Cdecay * D)) * Vx) *
              ENNReal.ofReal (hyperbolicRadialVolume q d s) := by
          ac_rfl
    let low : Real :=
      (lowerC / shiftC) * s ^ n * Real.exp (-Cdecay * D)
    have hlow : 0 < low := by
      dsimp only [low]
      exact mul_pos
        (mul_pos (div_pos hlower hshift) (pow_pos hs _))
        (Real.exp_pos _)
    have hlowMul :
        (shiftC * Real.exp (Cdecay * D)) * low =
          lowerC * s ^ n := by
      dsimp only [low]
      exact shift_exp_mul_inv_eq hshift.ne'
    have hVxLow : ENNReal.ofReal low ≤ Vx := by
      apply
        (ENNReal.mul_le_mul_iff_right
          (ENNReal.ofReal_ne_zero_iff.mpr
            (mul_pos hshift (Real.exp_pos _)))
          ENNReal.ofReal_ne_top).mp
      rw [← ENNReal.ofReal_mul hcoeffNonneg, hlowMul]
      exact hV0.trans (hV0shift.trans hVxRel)
    have hRmKpos :
        Volume.Ball.Rm04GlobalBound (I := I) (M := Y.M)
          Y.metric Kpos := by
      intro y
      exact (hRm y).trans (by
        dsimp only [Kpos]
        linarith)
    have hlocalFive :
        IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I ∞
          (intrinsicFramedExp (I := I) Y.metric hEnorm x)
          (Metric.ball (0 : E) (5 * s)) := by
      intro z
      exact hlocalCtrl
        ⟨z.1, _root_.Metric.ball_subset_ball hfiveCtrl.le z.2⟩
    have htwoCtrl : 2 * s < rCtrl := by
      exact
        (mul_lt_mul_of_pos_right (by norm_num : (2 : Real) < 5) hs).trans
          hfiveCtrl
    have hno :
        ∀ z, z ∈ Metric.ball (0 : E) (2 * s) → z ≠ 0 →
          ∀ t, t ∈ Ioo (0 : Real) 1 →
            ¬ ConjugatePoint.IsConjVec (I := I) Y.metric hEnorm x
              ((t • NormalCoordinates.normalFrame (I := I) Y.metric x z :
                TangentSpace I x) : E) := by
      intro z hz hz0 t ht
      have htz : t • z ∈ Metric.ball (0 : E) rCtrl := by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        calc
          t * ‖z‖ < 1 * ‖z‖ :=
            mul_lt_mul_of_pos_right ht.2 (norm_pos_iff.mpr hz0)
          _ = ‖z‖ := one_mul _
          _ < 2 * s := hz
          _ < rCtrl := htwoCtrl
      have hraw :=
        Intrinsic.Framed.intrinsicFrame_not_conj (I := I) Y.metric hEnorm x
          (t • z) (c := (1 / 2 : Real)) (by norm_num)
          (fun v => (hmetricCtrl (t • z) htz v).1)
      simpa only [map_smul] using hraw
    let P : ENNReal :=
      intrinsicPullVol (I := I) Y.metric hEnorm x (2 * s)
    have hPraw :
        P ≤ (volume : Measure E).toSphere Set.univ *
          ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := by
      simpa only [P, d, n] using
        (intrinsicPullVol_le_hyperbolic (I := I) Y.metric hEnorm x hq
          (by positivity : 0 < 2 * s) hno hRic)
    have hVxRaw :
        Vx ≤
          (volume : Measure
            (EuclideanSpace Real (Fin n))).toSphere Set.univ *
              ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := by
      calc
        Vx ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := Y.M)
              Y.metric
              {y : Y.M |
                riemannianEDist I x y < ENNReal.ofReal (2 * s)} := by
          exact measure_mono
            (Volume.Segment.edistBall_mono (I := I) x (by linarith : s ≤ 2 * s))
        _ ≤
            (volume : Measure
              (EuclideanSpace Real (Fin n))).toSphere Set.univ *
                ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := by
          simpa only [d, n] using
            (Volume.Segment.Ball.segmentBall_vol_le_euclidean (I := I) Y.metric hEnorm x hq
              (by positivity : 0 < 2 * s) hRic)
    have hmodelTwo :
        hyperbolicRadialVolume q d (2 * s) ≤ upperC * s ^ n := by
      calc
        hyperbolicRadialVolume q d (2 * s)
            ≤ (2 * s) ^ (d + 1) *
                Real.exp (q * (d : Real) * (2 * s)) :=
          Volume.Segment.hyperbolicRadialVolume_le d hq (by positivity)
        _ = upperC * s ^ n := by
          dsimp only [upperC]
          rw [hdSucc, mul_pow]
          ring
    have hmodelTwoE :
        ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) ≤
          ENNReal.ofReal (upperC * s ^ n) :=
      ENNReal.ofReal_le_ofReal hmodelTwo
    have hsphereBEq :
        (volume : Measure
          (EuclideanSpace Real (Fin n))).toSphere Set.univ =
            ENNReal.ofReal sphereB := by
      exact (ENNReal.ofReal_toReal (measure_lt_top _ _).ne).symm
    have hspherePEq :
        (volume : Measure E).toSphere Set.univ =
          ENNReal.ofReal sphereP := by
      exact (ENNReal.ofReal_toReal (measure_lt_top _ _).ne).symm
    let T : Real := upperC * s ^ n
    have hT : 0 < T := mul_pos hupper (pow_pos hs _)
    have hVxUpper :
        Vx ≤ ENNReal.ofReal sphereB * ENNReal.ofReal T := by
      calc
        Vx ≤
            (volume : Measure
              (EuclideanSpace Real (Fin n))).toSphere Set.univ *
                ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := hVxRaw
        _ = ENNReal.ofReal sphereB *
              ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := by
          rw [hsphereBEq]
        _ ≤ ENNReal.ofReal sphereB *
              ENNReal.ofReal (upperC * s ^ n) := by
          gcongr
        _ = ENNReal.ofReal sphereB * ENNReal.ofReal T := by
          rfl
    have hPUpper :
        P ≤ ENNReal.ofReal sphereP * ENNReal.ofReal T := by
      calc
        P ≤ (volume : Measure E).toSphere Set.univ *
              ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := hPraw
        _ = ENNReal.ofReal sphereP *
              ENNReal.ofReal (hyperbolicRadialVolume q d (2 * s)) := by
          rw [hspherePEq]
        _ ≤ ENNReal.ofReal sphereP *
              ENNReal.ofReal (upperC * s ^ n) := by
          gcongr
        _ = ENNReal.ofReal sphereP * ENNReal.ofReal T := by
          rfl
    let den : Real := (sphereB + sphereP) * T
    have hden : 0 < den := mul_pos hspheres hT
    have hDen : Vx + P ≤ ENNReal.ofReal den := by
      calc
        Vx + P ≤
            ENNReal.ofReal sphereB * ENNReal.ofReal T +
              ENNReal.ofReal sphereP * ENNReal.ofReal T :=
          add_le_add hVxUpper hPUpper
        _ = ENNReal.ofReal ((sphereB + sphereP) * T) :=
          ofReal_add_mul hsphereB.le hsphereP
        _ = ENNReal.ofReal den := rfl
    have hfivePos : 0 < 5 * s :=
      mul_pos (by norm_num) hs
    have hfit : s + 2 * s < 5 * s := add_two_mul_lt_five_mul_of_pos hs
    have hquarter : s < (5 * s) / 4 := lt_five_mul_div_four_of_pos hs
    have hcgt :
        ENNReal.ofReal (s / 2) * Vx / (Vx + P) ≤
          InjectivityRadius.intrinsicInjRadius (I := I) Y.metric hEnorm x := by
      simpa only [Vx, P, two_mul] using
        (intrinsicInjRadius_ge_cheeger_gromov_taylor (I := I) (K := Kpos) (R := 5 * s)
          (r₀ := s) (s := s) Y.metric hEnorm x
          hKpos hfivePos hfivePi hRmKpos hlocalFive hs hfit hquarter)
    have hratio :
        ENNReal.ofReal ((s / 2) * low / den) ≤
          ENNReal.ofReal (s / 2) * Vx / (Vx + P) := by
      rw [ENNReal.ofReal_div_of_pos hden,
        ENNReal.ofReal_mul (by positivity : 0 ≤ s / 2)]
      exact ENNReal.div_le_div
        (by
          gcongr)
        hDen
    have hbpow : b ^ n ≤ b :=
      pow_le_of_le_one hb.le hb1 (Nat.ne_of_gt hn)
    have hratioEq :
        (s / 2) * low / den =
          a0 * b * Real.exp (-Cdecay * D) := by
      dsimp only [low, den, T, a0]
      rw [show s = tau * b from rfl]
      exact decay_ratio_mul_pow_div_eq n hshift.ne' hspheres.ne' hupper.ne'
        htau.ne' hb.ne'
    have hprofileRatio :
        a0 * b ^ n * Real.exp (-Cdecay * D) ≤
          (s / 2) * low / den := by
      rw [hratioEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbpow ha0.le)
        (Real.exp_pos _).le
    have hfinal :
        ENNReal.ofReal
            (a0 * b ^ n * Real.exp (-Cdecay * D)) ≤
          InjectivityRadius.intrinsicInjRadius (I := I) Y.metric hEnorm x := by
      exact (ENNReal.ofReal_le_ofReal hprofileRatio).trans
        (hratio.trans hcgt)
    have haeq : a * rho ^ n = a0 * b ^ n := by
      dsimp only [a]
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero n hrho.ne')]
    have htarget :
        ENNReal.ofReal (a * rho ^ n * Real.exp (-Cdecay * D)) ≤
          InjectivityRadius.intrinsicInjRadius (I := I) Y.metric hEnorm x := by
      rw [show a * rho ^ n * Real.exp (-Cdecay * D) =
          a0 * b ^ n * Real.exp (-Cdecay * D) by rw [haeq]]
      exact hfinal
    simpa only [n, D, IsRiemannianManifold.out (I := I),
      Manifold.riemannianEDist_comm, PointedRiemannianManifold.intrinsicInjRadius]
      using htarget




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
