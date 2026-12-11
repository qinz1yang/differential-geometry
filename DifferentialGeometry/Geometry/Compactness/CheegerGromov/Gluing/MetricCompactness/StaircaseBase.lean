module

public import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.BallRadiusProfile
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.BallBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Gluing.MetricCompactness

open _root_.Bundle Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

local instance staircaseBaseFormNormedAddCommGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance staircaseBaseFormNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

structure StaircaseMetricCompactBase
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X
  pack : forall D : Real, 0 < D -> decay.PackingBound D
  volume : Covering.BallMultiplicityBound (I := I) X
  dist_eq : volume.dist = decay.dist
  realizes : decay.RealizesDistance
  normalBounds : NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X
  normalRadius : BoundedGeometry.NormalCoordinates.BallRadiusProfile (I := I) decay normalBounds.radius

namespace StaircaseMetricCompactBase

def toSeed
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : StaircaseMetricCompactBase (I := I) X) :
    MetricCompactSeed (I := I) X where
  decay := b.decay
  packAll := b.pack
  volume := b.volume
  dist_eq := b.dist_eq
  realizes := b.realizes

instance
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)} :
    Coe (StaircaseMetricCompactBase (I := I) X) (MetricCompactSeed (I := I) X) :=
  ⟨toSeed⟩

theorem metricCoerciveRatio_pos
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : StaircaseMetricCompactBase (I := I) X) :
    0 < b.normalRadius.metricCoerciveRatio :=
  BoundedGeometry.NormalCoordinates.BallRadiusProfile.metricCoerciveRatio_pos (I := I) b.normalRadius

def ofFramedCoordMetricBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (decay : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    (pack : forall D : Real, 0 < D -> decay.PackingBound D)
    (volume : Covering.BallMultiplicityBound (I := I) X)
    (dist_eq : volume.dist = decay.dist)
    (realizes : decay.RealizesDistance)
    (normalBounds : NormalCoordinates.Metric.FramedCoordMetricBounds (I := I) X)
    (normalRadius : BoundedGeometry.NormalCoordinates.BallRadiusProfile (I := I) decay normalBounds.radius) :
    StaircaseMetricCompactBase (I := I) X where
  decay := decay
  pack := pack
  volume := volume
  dist_eq := dist_eq
  realizes := realizes
  normalBounds := NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds.ofFramedCoordMetricBounds (I := I)
    normalBounds
  normalRadius := normalRadius

end StaircaseMetricCompactBase

namespace SeqBallFramedCoordMetricBounds

omit [NeZero (Module.finrank Real E)] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds.fderiv_bound_shift
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X)
    {n j : Nat} (hnj : n + 1 <= j) {x : (X.obj j).M}
    (hx : (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
      letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
      riemannianEDistOf (I := I) (X.obj j).metric (X.obj j).basepoint x <=
        ENNReal.ofReal (min h.A (n : Real))))
    {z : E} (hz : z ∈ Metric.ball (0 : E) (h.radius j x)) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     ‖fderiv Real (NormalCoordinates.Metric.framedCoordMetric (I := I) (X.obj j) x) z‖ <= h.metricC n 1) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  rw [← norm_iteratedFDeriv_one (f := NormalCoordinates.Metric.framedCoordMetric (I := I) (X.obj j) x)]
  exact h.metric_deriv n 1 j hnj x hx z hz

omit [NeZero (Module.finrank Real E)] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds.exists_framedMetric0_subseq
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X)
    (c : forall k : Nat, (X.obj k).M) (N : Nat)
    (hc : forall k : Nat,
      (letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
       letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
       letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
       riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint (c k) <=
         ENNReal.ofReal (min input.A (N : Real)))) :
    exists (phi : Nat -> Nat)
        (gInf : E -> (E →L[Real] E →L[Real] Real)),
      StrictMono phi ∧ ContDiffOn Real (⊤ : ℕ∞) gInf Set.univ ∧
        Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts Set.univ
          (fun k _ => NormalCoordinates.Metric.framedCoordMetric (I := I) (X.obj (phi k)) (c (phi k)) 0)
          gInf ∧
        forall z : E, forall v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 <= gInf z v v ∧
            gInf z v v <= 2 * ‖v‖ ^ 2 := by
  let g0 : Nat -> E -> (E →L[Real] E →L[Real] Real) :=
    fun k _ => NormalCoordinates.Metric.framedCoordMetric (I := I) (X.obj k) (c k) 0
  have hzero : forall k, (0 : E) ∈ Metric.ball 0 (input.radius k (c k)) := by
    intro k
    rw [Metric.mem_ball, dist_self]
    exact input.radius_pos k (c k)
  have hcA : forall k : Nat,
      (letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
       letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
       letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
       riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint (c k) <=
         ENNReal.ofReal input.A) := by
    intro k
    refine (hc k).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hsmooth : forall k, ContDiffOn Real (⊤ : ℕ∞) (g0 k) Set.univ :=
    fun _ => contDiffOn_const
  have hbdd : forall r : Nat, forall K : Set E, IsCompact K -> K ⊆ Set.univ ->
      exists C : Real, ∀ᶠ k in atTop, forall x, x ∈ K ->
        ‖iteratedFDeriv Real r (g0 k) x‖ <= C := by
    intro r K _hK _hKU
    rcases eq_or_ne r 0 with hr | hr
    · subst hr
      refine ⟨input.metricC N 0, eventually_atTop.mpr ⟨N, fun k hk => ?_⟩⟩
      intro x _hx
      let : TopologicalSpace (X.obj k).M := (X.obj k).topology
      let : ChartedSpace H (X.obj k).M := (X.obj k).charted
      let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      let : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      have hkn : N + 0 <= k := by omega
      have hderiv := input.metric_deriv N 0 k hkn (c k) (hc k) 0 (hzero k)
      simpa only [g0, norm_iteratedFDeriv_zero] using hderiv
    · refine ⟨0, Eventually.of_forall (fun k x _hx => ?_)⟩
      simp only [g0, iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
      exact le_refl 0
  have hequiv : forall k : Nat, forall z, z ∈ (Set.univ : Set E) -> forall v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 <= g0 k z v v ∧
        g0 k z v v <= 2 * ‖v‖ ^ 2 := by
    intro k _z _hz v
    exact input.metric_equiv k (c k) (hcA k) 0 (hzero k) v
  simpa only [g0, Set.mem_univ, forall_const] using
    (Analysis.Calculus.Compactness.exists_smooth_bilinear_form_limit_subsequence_on_of_eventually_bdd
      (E := E) isOpen_univ g0 hsmooth hbdd (1 / 2) 2 hequiv)

end SeqBallFramedCoordMetricBounds

omit [NeZero (Module.finrank Real E)] in
theorem framedCoordMetric_zero_eq_innerSL_and_normalCoordMetric_zero_eq_inner
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    (letI : TopologicalSpace Y.M := Y.topology
     letI : ChartedSpace H Y.M := Y.charted
     letI : IsManifold I ∞ Y.M := Y.smooth
     letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
     NormalCoordinates.Metric.framedCoordMetric (I := I) Y x 0 =
         (innerSL Real : E →L[Real] E →L[Real] Real) ∧
       NormalCoordinates.Metric.normalCoordMetric (I := I) Y x 0 = Y.metric.inner x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨NormalCoordinates.Metric.framedCoordMetric_zero (I := I) Y x, NormalCoordinates.Metric.normal_coord_metric_zero (I := I) Y x⟩

section StaircaseEngineVariables

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace SeqBallFramedCoordMetricBounds

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds.trimRadius
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X) {rho : Real} (hrho : 0 < rho) :
    NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X where
  A := h.A
  A_pos := h.A_pos
  metricC := h.metricC
  metricC_nonneg := h.metricC_nonneg
  radius := fun k x => min (h.radius k x) rho
  radius_pos := fun k x => lt_min (h.radius_pos k x) hrho
  radius_le_A := fun k x => (min_le_left _ _).trans (h.radius_le_A k x)
  metric_equiv := by
    intro k x hx
    exact fun z hz v =>
      h.metric_equiv k x hx z (_root_.Metric.ball_subset_ball (min_le_left _ _) hz) v
  metric_deriv := by
    intro n p j hnj x hx
    exact fun z hz =>
      h.metric_deriv n p j hnj x hx z (_root_.Metric.ball_subset_ball (min_le_left _ _) hz)

omit [NeZero (Module.finrank Real E)] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds.metric_deriv_one_of_le
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordinates.Metric.SeqBallFramedCoordMetricBounds (I := I) X)
    {n j : Nat} (hnj : n + 1 <= j) {x : (X.obj j).M}
    (hx : (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
      letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
      riemannianEDistOf (I := I) (X.obj j).metric (X.obj j).basepoint x <=
        ENNReal.ofReal (min h.A (n : Real)))) :
    NormalCoordinates.Metric.FramedCoordMetricDerivBound (I := I) (X.obj j) x
      (Metric.ball (0 : E) (h.radius j x)) 1 (h.metricC n 1) :=
  h.metric_deriv n 1 j hnj x hx

end SeqBallFramedCoordMetricBounds

namespace StaircaseMetricCompactBase

omit [CompleteSpace E] in
def subseq
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : StaircaseMetricCompactBase (I := I) X)
    (f : Nat -> Nat) (hf : StrictMono f) :
    StaircaseMetricCompactBase (I := I) (X.subseq f) where
  decay := b.decay.subseq f
  pack := fun D hD => (b.pack D hD).subseq f
  volume := b.volume.subseq f
  dist_eq := by
    funext k x y
    change b.volume.dist (f k) x y = b.decay.dist (f k) x y
    rw [b.dist_eq]
  realizes := b.realizes.subseq f
  normalBounds := b.normalBounds.subseq f (fun j => hf.id_le j)
  normalRadius := b.normalRadius.subseq f

end StaircaseMetricCompactBase

end StaircaseEngineVariables


end Gluing.MetricCompactness
end DifferentialGeometry.Geometry.Compactness.CheegerGromov
