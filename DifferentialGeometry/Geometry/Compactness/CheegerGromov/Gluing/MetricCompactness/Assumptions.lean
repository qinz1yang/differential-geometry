module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.RadiusProfile
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.VolumeComparison
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialDecay

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness


open Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

structure MetricCompactSeedWithDivisor
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X
  packAll : ∀ D : Real, 0 < D → decay.PackingBound D
  D : Real
  divisor_pos : 0 < D
  pack : decay.PackingBound D
  volume : Covering.BallMultiplicityBound (I := I) X
  dist_eq : volume.dist = decay.dist
  covering_scale_le_volume_radius :
    max 4 (50 * Real.exp (decay.C * (20 * decay.lambda D 0))) *
      decay.lambda D 0 ≤ volume.r0
  realizes : decay.RealizesDistance

structure MetricCompactSeed
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X
  packAll : ∀ D : Real, 0 < D → decay.PackingBound D
  volume : Covering.BallMultiplicityBound (I := I) X
  dist_eq : volume.dist = decay.dist
  realizes : decay.RealizesDistance

namespace MetricCompactSeed

def withDivisor
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (s : MetricCompactSeed (I := I) X) (D : Real) (hD : 0 < D)
    (hcap :
      max 4 (50 * Real.exp (s.decay.C * (20 * s.decay.lambda D 0))) *
        s.decay.lambda D 0 ≤ s.volume.r0) :
    MetricCompactSeedWithDivisor (I := I) X where
  decay := s.decay
  packAll := s.packAll
  D := D
  divisor_pos := hD
  pack := s.packAll D hD
  volume := s.volume
  dist_eq := s.dist_eq
  covering_scale_le_volume_radius := hcap
  realizes := s.realizes

theorem exists_admissible_divisor
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (s : MetricCompactSeed (I := I) X) (c : Real) :
    ∃ D : Real, 0 < D ∧
      max 4 (50 * Real.exp (s.decay.C * (20 * s.decay.lambda D 0))) *
          s.decay.lambda D 0 ≤ s.volume.r0 ∧
        1 < D ∧ s.decay.mu 0 ≤ D ∧ c < D := by
  let q : Real :=
    s.decay.a * (min s.decay.baseInj.ρ 1) ^ (Module.finrank Real E)
  have hq : 0 < q := by
    dsimp only [q]
    exact mul_pos s.decay.a_pos
      (pow_pos (lt_min s.decay.baseInj.pos one_pos) _)
  obtain ⟨D, hD_one, hqD, hcD, hcap⟩ :=
    DifferentialGeometry.Analysis.exists_large_mul_exp_inv_le
      (q := q) (r0 := s.volume.r0) (C := s.decay.C)
      hq s.volume.r0_pos s.decay.C_nonneg c
  have hD : 0 < D := zero_lt_one.trans hD_one
  have hmuD : s.decay.mu 0 ≤ D := by
    simpa only [BoundedGeometry.InjectivityRadiusDecay.mu, q, mul_zero, Real.exp_zero, mul_one]
      using hqD
  have hlambda : s.decay.lambda D 0 = q / D := by
    dsimp only [BoundedGeometry.InjectivityRadiusDecay.lambda, BoundedGeometry.InjectivityRadiusDecay.mu, q]
    simp only [mul_zero, Real.exp_zero, mul_one]
  refine ⟨D, hD, ?_, hD_one, hmuD, hcD⟩
  simpa only [hlambda] using hcap

end MetricCompactSeed

namespace MetricCompactSeedWithDivisor

theorem exists_stable_net
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) :
    ∃ L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P,
      ∀ α β : Nat,
        (∀ᶠ k in atTop,
          Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf α β (L.φ k)) ∨
        (∀ᶠ k in atTop,
          ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf α β (L.φ k)) :=
  Covering.GoodCovering.exists_netLimitData_with_stable_intersections inp.decay inp.divisor_pos P

end MetricCompactSeedWithDivisor

noncomputable def properMetricsOfCompleteConnected
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k) :=
  fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) (X.obj k)
    (hcomplete.complete k) (hconn k)

structure MetricCompactBase
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X
  pack : ∀ D : Real, 0 < D → decay.PackingBound D
  volume : Covering.BallMultiplicityBound (I := I) X
  dist_eq : volume.dist = decay.dist
  realizes : decay.RealizesDistance
  normalBounds : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X
  normalRadius : BoundedGeometry.NormalCoordinates.NormalRadiusProfile decay normalBounds

namespace MetricCompactBase

def toSeed
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) :
    MetricCompactSeed (I := I) X where
  decay := b.decay
  packAll := b.pack
  volume := b.volume
  dist_eq := b.dist_eq
  realizes := b.realizes

instance
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)} :
    Coe (MetricCompactBase (I := I) X) (MetricCompactSeed (I := I) X) :=
  ⟨toSeed⟩

theorem exists_large_divisor
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) (c : Real) :
    ∃ D : Real, 1 < D ∧
      b.decay.mu 0 ≤ D ∧
      c < b.normalRadius.metricCoerciveRatio * D ∧
      max 4 (50 * Real.exp (b.decay.C * (20 * b.decay.lambda D 0))) *
        b.decay.lambda D 0 ≤ b.volume.r0 := by
  let q : Real :=
    b.decay.a * (min b.decay.baseInj.ρ 1) ^ (Module.finrank Real E)
  have hq : 0 < q := by
    dsimp only [q]
    exact mul_pos b.decay.a_pos
      (pow_pos (lt_min b.decay.baseInj.pos one_pos) _)
  obtain ⟨D, hD_one, hqD, hcD, hcap⟩ :=
    DifferentialGeometry.Analysis.exists_large_mul_exp_inv_le
      (q := q) (r0 := b.volume.r0) (C := b.decay.C)
      hq b.volume.r0_pos b.decay.C_nonneg
      (c / b.normalRadius.metricCoerciveRatio)
  have hmuD : b.decay.mu 0 ≤ D := by
    simpa only [BoundedGeometry.InjectivityRadiusDecay.mu, q, mul_zero, Real.exp_zero, mul_one]
      using hqD
  have hc : c < b.normalRadius.metricCoerciveRatio * D := by
    simpa only [mul_comm] using
      (div_lt_iff₀ b.normalRadius.metricCoerciveRatio_pos).mp hcD
  have hlambda : b.decay.lambda D 0 = q / D := by
    dsimp only [BoundedGeometry.InjectivityRadiusDecay.lambda, BoundedGeometry.InjectivityRadiusDecay.mu, q]
    simp only [mul_zero, Real.exp_zero, mul_one]
  refine ⟨D, hD_one, hmuD, hc, ?_⟩
  simpa only [hlambda] using hcap

theorem exists_large_divisor_for_exponential_scales
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) (c₀ : Real) :
    ∃ D : Real, 1 < D ∧
      b.decay.mu 0 ≤ D ∧
      c₀ < b.normalRadius.metricCoerciveRatio * D ∧
      (8 : Real) < b.normalRadius.metricCoerciveRatio * D ∧
      (16 : Real) < b.normalRadius.ratio * D ∧
      2 * Covering.exponentialBallRadiusFactor b.decay D < D ∧
      2 * Covering.exponentialBallRadiusFactor b.decay D < b.normalRadius.ratio * D ∧
      max 4 (50 * Real.exp (b.decay.C * (20 * b.decay.lambda D 0))) *
        b.decay.lambda D 0 ≤ b.volume.r0 := by
  let q : Real :=
    b.decay.a * (min b.decay.baseInj.ρ 1) ^ (Module.finrank Real E)
  let Q : Real := 410 * Real.exp (b.decay.C * 20)
  let c : Real := max c₀ (max 8
    (max Q (Q * b.normalRadius.metricCoerciveRatio)))
  have hq : 0 < q := by
    dsimp only [q]
    exact mul_pos b.decay.a_pos
      (pow_pos (lt_min b.decay.baseInj.pos one_pos) _)
  obtain ⟨D, hD_one, hqD, hcD, hcap⟩ :=
    DifferentialGeometry.Analysis.exists_large_mul_exp_inv_le
      (q := q) (r0 := b.volume.r0) (C := b.decay.C)
      hq b.volume.r0_pos b.decay.C_nonneg
      (c / b.normalRadius.metricCoerciveRatio)
  have hD : 0 < D := zero_lt_one.trans hD_one
  have hmuD : b.decay.mu 0 ≤ D := by
    simpa only [BoundedGeometry.InjectivityRadiusDecay.mu, q, mul_zero, Real.exp_zero, mul_one]
      using hqD
  have hc : c < b.normalRadius.metricCoerciveRatio * D := by
    simpa only [mul_comm] using
      (div_lt_iff₀ b.normalRadius.metricCoerciveRatio_pos).mp hcD
  have hlambda : b.decay.lambda D 0 = q / D := by
    dsimp only [BoundedGeometry.InjectivityRadiusDecay.lambda, BoundedGeometry.InjectivityRadiusDecay.mu, q]
    simp only [mul_zero, Real.exp_zero, mul_one]
  have hc₀c : c₀ ≤ c := by
    dsimp only [c]
    exact le_max_left _ _
  have h8c : (8 : Real) ≤ c := by
    dsimp only [c]
    exact (le_max_left (8 : Real) _).trans (le_max_right c₀ _)
  have hQc : Q ≤ c := by
    dsimp only [c]
    exact ((le_max_left Q _).trans (le_max_right 8 _)).trans
      (le_max_right c₀ _)
  have hQgc : Q * b.normalRadius.metricCoerciveRatio ≤ c := by
    dsimp only [c]
    exact ((le_max_right Q _).trans (le_max_right 8 _)).trans
      (le_max_right c₀ _)
  have hc₀ : c₀ < b.normalRadius.metricCoerciveRatio * D := hc₀c.trans_lt hc
  have h8 : (8 : Real) < b.normalRadius.metricCoerciveRatio * D := h8c.trans_lt hc
  have hQgp : Q < b.normalRadius.metricCoerciveRatio * D := hQc.trans_lt hc
  have hQg : Q * b.normalRadius.metricCoerciveRatio <
      b.normalRadius.metricCoerciveRatio * D := hQgc.trans_lt hc
  have hQD : Q < D := by
    exact lt_of_mul_lt_mul_right (by simpa only [mul_comm] using hQg)
      b.normalRadius.metricCoerciveRatio_pos.le
  have hQratio : Q < b.normalRadius.ratio * D := by
    exact hQgp.trans_le (mul_le_mul_of_nonneg_right
      b.normalRadius.metricCoerciveRatio_le_ratio hD.le)
  have h16Q : (16 : Real) ≤ Q := by
    dsimp only [Q]
    have hexp : (1 : Real) ≤ Real.exp (b.decay.C * 20) :=
      Real.one_le_exp (mul_nonneg b.decay.C_nonneg (by norm_num))
    calc
      (16 : Real) ≤ 410 * 1 := by norm_num
      _ ≤ 410 * Real.exp (b.decay.C * 20) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
  have h16 : (16 : Real) < b.normalRadius.ratio * D :=
    h16Q.trans_lt hQratio
  have hlam_le : b.decay.lambda D 0 ≤ 1 :=
    b.decay.lambda_le_one_at_zero (by simpa only [q] using hqD)
  have harg :
      b.decay.C * (20 * b.decay.lambda D 0) ≤ b.decay.C * 20 := by
    have h20 : 20 * b.decay.lambda D 0 ≤ (20 : Real) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlam_le (by norm_num : (0 : Real) ≤ 20)
    exact mul_le_mul_of_nonneg_left h20 b.decay.C_nonneg
  have hfac : 2 * Covering.exponentialBallRadiusFactor b.decay D ≤ Q := by
    dsimp only [Covering.exponentialBallRadiusFactor, Q]
    calc
      2 * (205 * Real.exp (b.decay.C * (20 * b.decay.lambda D 0))) =
          410 * Real.exp (b.decay.C * (20 * b.decay.lambda D 0)) := by ring
      _ ≤ 410 * Real.exp (b.decay.C * 20) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  refine ⟨D, hD_one, hmuD, hc₀, h8, h16, hfac.trans_lt hQD,
    hfac.trans_lt hQratio, ?_⟩
  simpa only [hlambda] using hcap

end MetricCompactBase

structure MetricCompactnessAssumptions
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X
  packAll : ∀ D : Real, 0 < D → decay.PackingBound D
  D : Real
  divisor_pos : 0 < D
  pack : decay.PackingBound D
  volume : Covering.BallMultiplicityBound (I := I) X
  dist_eq : volume.dist = decay.dist
  covering_scale_le_volume_radius :
    max 4 (50 * Real.exp (decay.C * (20 * decay.lambda D 0))) *
      decay.lambda D 0 <= volume.r0
  realizes : decay.RealizesDistance
  normalBounds : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X
  normalRadius : BoundedGeometry.NormalCoordinates.NormalRadiusProfile decay normalBounds

namespace MetricCompactnessAssumptions

def toSeedWithDivisor
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) :
    MetricCompactSeedWithDivisor (I := I) X where
  decay := inp.decay
  packAll := inp.packAll
  D := inp.D
  divisor_pos := inp.divisor_pos
  pack := inp.pack
  volume := inp.volume
  dist_eq := inp.dist_eq
  covering_scale_le_volume_radius := inp.covering_scale_le_volume_radius
  realizes := inp.realizes

instance
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)} :
    Coe (MetricCompactnessAssumptions (I := I) X)
      (MetricCompactSeedWithDivisor (I := I) X) :=
  ⟨toSeedWithDivisor⟩

def toBase
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) :
    MetricCompactBase (I := I) X where
  decay := inp.decay
  pack := inp.packAll
  volume := inp.volume
  dist_eq := inp.dist_eq
  realizes := inp.realizes
  normalBounds := inp.normalBounds
  normalRadius := inp.normalRadius

def ofBase
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) (D : Real) (hD : 0 < D)
    (hcap :
      max 4 (50 * Real.exp (b.decay.C * (20 * b.decay.lambda D 0))) *
        b.decay.lambda D 0 ≤ b.volume.r0) :
    MetricCompactnessAssumptions (I := I) X where
  decay := b.decay
  packAll := b.pack
  D := D
  divisor_pos := hD
  pack := b.pack D hD
  volume := b.volume
  dist_eq := b.dist_eq
  covering_scale_le_volume_radius := hcap
  realizes := b.realizes
  normalBounds := b.normalBounds
  normalRadius := b.normalRadius

theorem exists_of_base
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) (c : Real) :
    ∃ inp : MetricCompactnessAssumptions (I := I) X,
      1 < inp.D ∧ inp.decay.mu 0 ≤ inp.D ∧
        c < inp.normalRadius.metricCoerciveRatio * inp.D := by
  obtain ⟨D, hD_one, hmuD, hc, hcap⟩ := b.exists_large_divisor c
  have hD : 0 < D := zero_lt_one.trans hD_one
  refine ⟨ofBase b D hD hcap, ?_, ?_, ?_⟩
  · exact hD_one
  · exact hmuD
  · exact hc

theorem exists_of_base_with_exponential_scale_bounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X) (c₀ : Real) :
    ∃ inp : MetricCompactnessAssumptions (I := I) X,
      1 < inp.D ∧ inp.decay.mu 0 ≤ inp.D ∧
      c₀ < inp.normalRadius.metricCoerciveRatio * inp.D ∧
      (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D ∧
      (16 : Real) < inp.normalRadius.ratio * inp.D ∧
      2 * Covering.exponentialBallRadiusFactor inp.decay inp.D < inp.D ∧
      2 * Covering.exponentialBallRadiusFactor inp.decay inp.D <
        inp.normalRadius.ratio * inp.D := by
  obtain ⟨D, hD_one, hmuD, hc₀, h8, h16, hradD, hradRatio, hcap⟩ :=
    b.exists_large_divisor_for_exponential_scales c₀
  have hD : 0 < D := zero_lt_one.trans hD_one
  refine ⟨ofBase b D hD hcap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hD_one
  · exact hmuD
  · exact hc₀
  · exact h8
  · exact h16
  · exact hradD
  · exact hradRatio

theorem physScale_of_extra
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) {aMin : Real}
    (haMin : 0 < aMin)
    (hextra :
      (8 * Real.exp inp.decay.C / aMin) * inp.normalRadius.metricCoerciveRatio <
        inp.normalRadius.metricCoerciveRatio * inp.D) :
    8 * Real.exp inp.decay.C < aMin * inp.D := by
  have hD : 8 * Real.exp inp.decay.C / aMin < inp.D := by
    exact lt_of_mul_lt_mul_right
      (by simpa only [mul_comm] using hextra) inp.normalRadius.metricCoerciveRatio_pos.le
  simpa only [mul_comm] using (div_lt_iff₀ haMin).1 hD

theorem exponential_scale_tails
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * Covering.exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData (I := I) inp.decay inp.D P) (r : Real) :
    Covering.ExponentialRadiusScaleTail (I := I) inp.decay inp.D P L inp.pack r ∧
      Covering.ExponentialBallRadiusTail (I := I) inp.decay inp.D P L inp.pack r
        (Covering.exponentialBallRadiusFactor inp.decay inp.D) := by
  exact ⟨inp.normalRadius.metricCoerciveRatio_scale_tail inp.divisor_pos h8 P inp.realizes L inp.pack r,
    inp.normalRadius.radius_scale_tail inp.divisor_pos
      (Covering.exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
      P inp.realizes L inp.pack r⟩

def ofUniformVolume
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    (packAll : ∀ D : Real, 0 < D → decay.PackingBound D)
    (D : Real) (hD : 0 < D)
    (vol : Covering.UniformBallVolumeBounds (I := I) X)
    (dist_eq : vol.dist = decay.dist)
    (covering_scale_le_volume_radius :
      max 4 (50 * Real.exp (decay.C * (20 * decay.lambda D 0))) *
        decay.lambda D 0 ≤ vol.r0)
    (realizes : decay.RealizesDistance)
    (normalBounds : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    (normalRadius : BoundedGeometry.NormalCoordinates.NormalRadiusProfile decay normalBounds) :
    MetricCompactnessAssumptions (I := I) X where
  decay := decay
  packAll := packAll
  D := D
  divisor_pos := hD
  pack := packAll D hD
  volume := vol.toBallMultiplicityBound
  dist_eq := by
    change vol.dist = decay.dist
    exact dist_eq
  covering_scale_le_volume_radius := by
    change max 4 (50 * Real.exp (decay.C * (20 * decay.lambda D 0))) *
      decay.lambda D 0 ≤ vol.r0
    exact covering_scale_le_volume_radius
  realizes := realizes
  normalBounds := normalBounds
  normalRadius := normalRadius

def subseq
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) (f : Nat -> Nat) :
    MetricCompactnessAssumptions (I := I) (X.subseq f) where
  decay := inp.decay.subseq f
  packAll := fun D hD => (inp.packAll D hD).subseq f
  D := inp.D
  divisor_pos := inp.divisor_pos
  pack := inp.pack.subseq f
  volume := inp.volume.subseq f
  dist_eq := by
    funext k x y
    change inp.volume.dist (f k) x y = inp.decay.dist (f k) x y
    rw [inp.dist_eq]
  covering_scale_le_volume_radius := by
    change max 4 (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0))) *
      inp.decay.lambda inp.D 0 ≤ inp.volume.r0
    exact inp.covering_scale_le_volume_radius
  realizes := inp.realizes.subseq f
  normalBounds := inp.normalBounds.subseq f
  normalRadius := inp.normalRadius.subseq f

end MetricCompactnessAssumptions


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness
