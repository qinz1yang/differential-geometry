module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization.Defs

@[expose] public section

set_option autoImplicit false

section
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance pinchingRigidityTopology : TopologicalSpace F.M := F.topology
local instance pinchingRigidityCharted : ChartedSpace H F.M := F.charted
local instance pinchingRigiditySmooth : IsManifold I ∞ F.M := F.smooth
local instance pinchingRigidityC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance pinchingRigidityT2 : T2Space F.M := F.t2
local instance pinchingRigiditySigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_sphericalSpaceFormFlow_of_backward_pinching
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (hcompact : CompactSpace F.M) {a c : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hc : Tendsto c atTop (𝓝 (1 / 3)))
    (hcUpper : ∀ i, c i < 1 / 3)
    (hpositive : ∀ i, ∀ x : F.M, 0 < F.S.scalar (a i) x)
    (hpinch : ∀ i, ∀ x : F.M, ∀ v : TangentSpace I x,
      c i * F.S.scalar (a i) x * (F.S.metric (a i)).inner x v v ≤
        F.S.ricciAt (a i) x (vec2 v v)) : IsShrinkingSphericalSpaceFormFlow F := by
  let _ : CompactSpace F.M := hcompact
  let _ : ConnectedSpace F.M := hconn
  have hconstant := ancient_scalar_constant_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hpinch
  have hEin := ancient_ricci_einstein_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hpinch
  have hpos (b : ℝ) (hb : b ≤ 0) (x : F.M) : 0 < F.S.scalar b x := by
    obtain ⟨i, hi⟩ := (ha.eventually (eventually_le_atBot b)).exists
    exact (hpositive i x).trans_le (ancient_scalar_monotone_of_spatially_constant F
      hconstant x (hi.trans hb) hb hi)
  obtain ⟨hT, hprofile, hmetric⟩ := ancient_einstein3_roundScaling F.S F.isSolution hdim
    hpos hconstant hEin F.basepoint
  let T := 3 / (2 * F.S.scalar 0 F.basepoint)
  let k := 1 / (4 * T)
  have hk : 0 < k := one_div_pos.mpr (mul_pos (by norm_num) hT)
  have hsec : ∀ x : F.M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (F.S.metric 0) x X Y Y X = k *
        ((F.S.metric 0).inner x X X * (F.S.metric 0).inner x Y Y -
          (F.S.metric 0).inner x X Y * (F.S.metric 0).inner x X Y) := by
    intro x X Y
    let g := F.S.metric 0
    obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
      ricciEigen3 g (F.S.ricciAt 0 x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm F.S 0 x)
    have htrace := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt F.S (t := 0) (x := x) (basis := basis) horth
    have hneg (i j : Fin 3) : ricciCompAt basis (-(F.S.ricciAt 0 x)) i j =
        ((-F.S.scalar 0 x) / 3) * delta3 i j := by
      rw [ricciCompAt_apply]
      change -(F.S.ricciAt 0 x (vec2 (basis i) (basis j))) = _
      rw [hEin 0 le_rfl x (basis i) (basis j)]
      change -((F.S.scalar 0 x / 3) * g.inner x (basis i) (basis j)) = _
      rw [horth i j]
      ring
    have hRm := riemannTensor_apply_eq_neg_scalar_div_six_of_einstein htrace hneg X Y
    rw [hprofile 0 le_rfl x] at hRm
    dsimp only [k, T]
    refine hRm.trans ?_
    simp only [sub_zero, div_mul_eq_div_div]
    ring
  obtain ⟨D, e, hQ⟩ := Metric.exists_roundSphereQuotient_metric hcompact hconn
    (inferInstance : I.Boundaryless) hdim (F.S.metric 0) k hk hsec
  refine ⟨T, hT, D, e, fun t ht => ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [hmetric t ht, scaleMetric_inner, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rw [hQ x v w]
  change ((T - t) / T) * (F.S.metric 0).inner x v w =
    (4 * (T - t)) * (k * (F.S.metric 0).inner x v w)
  dsimp only [k]
  simp only [div_mul_eq_div_div]
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.TensorField
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance pastHomothetyTopology : TopologicalSpace F.M := F.topology
local instance pastHomothetyCharted : ChartedSpace H F.M := F.charted
local instance pastHomothetySmooth : IsManifold I ∞ F.M := F.smooth
local instance pastHomothetyC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance pastHomothetyT2 : T2Space F.M := F.t2
local instance pastHomothetySigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem backward_homothetic_ricci
    (g : SmoothRiemannianMetric I F.M) {a T : ℝ} (ha : a ≤ 0) (haT : a < T)
    (hmetric : ∀ (t : ℝ) (ht : t ≤ a), F.S.metric t =
      scaleMetric (4 * (T - t)) (mul_pos (by norm_num) (sub_pos.mpr (ht.trans_lt haT))) g)
    {s : ℝ} (hs : s < a) (x : F.M) (v w : TangentSpace I x) :
    F.S.ricciAt s x (vec2 v w) = 2 * g.inner x v w := by
  have hevent : (fun t : ℝ => (F.S.metric t).inner x v w) =ᶠ[𝓝 s]
      (fun t : ℝ => 4 * (T - t) * g.inner x v w) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [hmetric t ht.le, scaleMetric_inner]
  have hlinear : HasDerivAt (fun t : ℝ => 4 * (T - t) * g.inner x v w)
      (-4 * g.inner x v w) s := by
    have h := (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul 4).mul_const
      (g.inner x v w)
    simpa using h
  have hactual := hlinear.congr_of_eventuallyEq hevent
  have hpde := metricDerivAt F.S F.isSolution ⟨s, hs.trans_le ha⟩ x v w
  have hderiv := hpde.unique hactual
  linarith

omit [I.Boundaryless] in
private theorem backward_homothetic_einstein3
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I F.M)
    {a T : ℝ} (ha : a ≤ 0) (haT : a < T)
    (hmetric : ∀ (t : ℝ) (ht : t ≤ a), F.S.metric t =
      scaleMetric (4 * (T - t)) (mul_pos (by norm_num) (sub_pos.mpr (ht.trans_lt haT))) g)
    {s : ℝ} (hs : s < a) (x : F.M) :
    F.S.scalar s x = 3 / (2 * (T - s)) ∧
      ∀ v w : TangentSpace I x, F.S.ricciAt s x (vec2 v w) =
        (F.S.scalar s x / 3) * (F.S.metric s).inner x v w := by
  have hTs : 0 < T - s := sub_pos.mpr (hs.trans haT)
  have hcoef (v w : TangentSpace I x) : F.S.ricciAt s x (vec2 v w) =
      (1 / (2 * (T - s))) * (F.S.metric s).inner x v w := by
    rw [backward_homothetic_ricci F g ha haT hmetric hs x v w,
      hmetric s hs.le, scaleMetric_inner]
    field_simp [hTs.ne']
    ring
  have hRic : F.S.ricciAt s x =
      (1 / (2 * (T - s))) • metricTensor0S (F.S.metric s) x := by
    ext v
    have hv : v = vec2 (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, Tensor0SSpace.smul_apply, metricTensor0S_apply]
    exact hcoef _ _
  have htrace := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply F.S s x
  rw [hRic, metricTracePair0SAt_smul, metricTracePair0SAt_metric, hdim] at htrace
  have hscalar : F.S.scalar s x = 3 / (2 * (T - s)) := by
    calc
      _ = (1 / (2 * (T - s))) * (3 : ℝ) := by
        simpa only [Nat.cast_ofNat] using htrace
      _ = _ := by ring
  refine ⟨hscalar, fun v w => ?_⟩
  rw [hscalar]
  convert hcoef v w using 1
  ring

private theorem ancient_sphericalSpaceFormFlow_of_backward_homothety
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (hcompact : CompactSpace F.M) (g : SmoothRiemannianMetric I F.M)
    {a T : ℝ} (ha : a ≤ 0) (haT : a < T)
    (hmetric : ∀ (t : ℝ) (ht : t ≤ a), F.S.metric t =
      scaleMetric (4 * (T - t)) (mul_pos (by norm_num) (sub_pos.mpr (ht.trans_lt haT))) g) :
    IsShrinkingSphericalSpaceFormFlow F := by
  let times : ℕ → ℝ := fun i => a - ((i : ℝ) + 1)
  let c : ℕ → ℝ := fun i => 1 / 3 - (1 / 3) / ((i : ℝ) + 1)
  have hplus : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have htimes : Tendsto times atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [hplus.eventually_ge_atTop (a - b)] with i hi
    dsimp only [times]
    linarith
  have hc : Tendsto c atTop (𝓝 (1 / 3)) := by
    have hz := tendsto_inv_atTop_zero.comp hplus
    have h : Tendsto (fun i : ℕ => (1 / 3 : ℝ) - (1 / 3) * ((i : ℝ) + 1)⁻¹)
        atTop (𝓝 ((1 / 3 : ℝ) - (1 / 3) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)
    simpa only [c, div_eq_mul_inv, mul_zero, sub_zero] using h
  have hcUpper (i : ℕ) : c i < 1 / 3 := by
    have hp : 0 < (1 / 3 : ℝ) / ((i : ℝ) + 1) := by positivity
    dsimp only [c]
    linarith
  have hbefore (i : ℕ) : times i < a := by
    dsimp only [times]
    have hi := Nat.cast_nonneg (α := ℝ) i
    linarith
  have hpositive (i : ℕ) (x : F.M) : 0 < F.S.scalar (times i) x := by
    rw [(backward_homothetic_einstein3 F hdim g ha haT hmetric (hbefore i) x).1]
    exact div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr ((hbefore i).trans haT)))
  have hpinch (i : ℕ) (x : F.M) (v : TangentSpace I x) :
      c i * F.S.scalar (times i) x * (F.S.metric (times i)).inner x v v ≤
        F.S.ricciAt (times i) x (vec2 v v) := by
    rw [(backward_homothetic_einstein3 F hdim g ha haT hmetric (hbefore i) x).2 v v]
    calc
      _ ≤ ((1 / 3 : ℝ) * F.S.scalar (times i) x) *
          (F.S.metric (times i)).inner x v v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcUpper i).le (hpositive i x).le)
          (DifferentialGeometry.metric_inner_self_nonneg
            (F.S.metric (times i)) x v)
      _ = _ := by ring
  exact ancient_sphericalSpaceFormFlow_of_backward_pinching F hdim hconn hcompact
    htimes hc hcUpper hpositive hpinch

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance normalizedRoundTopology : TopologicalSpace F.M := F.topology
local instance normalizedRoundCharted : ChartedSpace H F.M := F.charted
local instance normalizedRoundSmooth : IsManifold I ∞ F.M := F.smooth
local instance normalizedRoundC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance normalizedRoundT2 : T2Space F.M := F.t2
local instance normalizedRoundSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem round_of_curvatureNormalizedFlow_round
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (t0 Q : ℝ) (hQ : 0 < Q) (ht0 : t0 ≤ 0) (p : F.M)
    (hround : IsShrinkingSphericalSpaceFormFlow
      (curvatureNormalizedFlow F rfl rfl t0 Q hQ ht0 p)) :
    IsShrinkingSphericalSpaceFormFlow F := by
  obtain ⟨T, hT, D, e, hmetric⟩ := hround
  have hsurj : Function.Surjective D.proj := by
    intro y
    exact ⟨_, (D.sectionAt y).proj_localSection
      ⟨y, (D.sectionAt y).mem_baseNeighborhood⟩⟩
  let _ : CompactSpace D.Q := hsurj.compactSpace D.proj_smooth.continuous
  have hcompact : CompactSpace F.M := e.symm.surjective.compactSpace e.symm.continuous
  let g : SmoothRiemannianMetric I F.M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross D.gQuot e
  let Tpast : ℝ := T / Q + t0
  have hTpast : t0 < Tpast := by
    have hpos := div_pos hT hQ
    dsimp only [Tpast]
    linarith
  have hpast (t : ℝ) (ht : t ≤ t0) : F.S.metric t =
      scaleMetric (4 * (Tpast - t))
        (mul_pos (by norm_num) (sub_pos.mpr (ht.trans_lt hTpast))) g := by
    have hs : Q * (t - t0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr ht)
    have htime : parabolicTime t0 Q (Q * (t - t0)) = t := by
      unfold parabolicTime
      field_simp [hQ.ne']
      ring
    have h := hmetric (Q * (t - t0)) hs
    change scaleMetric Q hQ (F.S.metric (parabolicTime t0 Q (Q * (t - t0)))) =
      scaleMetric (4 * (T - Q * (t - t0)))
        (mul_pos (by norm_num) (sub_pos.mpr (hs.trans_lt hT))) g at h
    rw [htime] at h
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hv := congrArg (fun gm : SmoothRiemannianMetric I F.M => gm.inner x v w) h
    simp only [scaleMetric_inner] at hv ⊢
    apply mul_left_cancel₀ hQ.ne'
    rw [hv]
    dsimp only [Tpast]
    field_simp [hQ.ne']
    ring
  exact ancient_sphericalSpaceFormFlow_of_backward_homothety F hdim hconn hcompact
    g ht0 hTpast hpast

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end
