module

public import DifferentialGeometry.Geometry.Geodesic.Convergence.BufferedGeodesicEquation
public import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Bundle
open scoped Bundle Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

section RestrictOpenComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem riemannianEDistOf_restrictOpen_le_of_subset
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hUV : U ≤ V)
    (x y : U) :
    riemannianEDistOf (g.restrictOpen V) (TopologicalSpace.Opens.inclusion hUV x)
        (TopologicalSpace.Opens.inclusion hUV y) ≤
      riemannianEDistOf (g.restrictOpen U) x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let γ' : Path (TopologicalSpace.Opens.inclusion hUV x)
      (TopologicalSpace.Opens.inclusion hUV y) :=
    γ.map (f := TopologicalSpace.Opens.inclusion hUV) (continuous_inclusion hUV)
  have hγ' : CMDiff 1 γ' := by
    change CMDiff 1 (fun t => TopologicalSpace.Opens.inclusion hUV (γ t))
    exact (contMDiff_inclusion (I := I) hUV).comp hγ
  refine iInf_le_of_le γ' (iInf_le_of_le hγ' ?_)
  apply le_of_eq
  apply MeasureTheory.lintegral_congr
  intro t
  have hc := mfderiv_comp t
    ((contMDiff_inclusion (I := I) hUV).contMDiffAt.mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiableAt one_ne_zero)
  change mfderiv% γ' t = _ at hc
  rw [hc, mfderiv_opens_incl]
  rfl

end RestrictOpenComparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem riemannianEDistOf_restrictOpen_eq_of_closedBall_subset
    (g : SmoothRiemannianMetric I M)
    (hNorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) {n q : U}
    (hball : Metric.closedBall (n : M) (dist (n : M) (q : M)) ⊆ U) :
    riemannianEDistOf (g.restrictOpen U) n q = edist (n : M) (q : M) := by
  let : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold (I := I)
  let r : ℝ := dist (n : M) (q : M)
  have hr : 0 ≤ r := dist_nonneg
  have hKU : Metric.closedBall (n : M) r ⊆ U := by simpa only [r] using hball
  have hK : IsCompact (Metric.closedBall (n : M) r) := isCompact_closedBall (n : M) r
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  have hstep : Metric.closedBall (n : M) (r + δ) ⊆
      Metric.cthickening δ (Metric.closedBall (n : M) r) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    by_cases hle : dist y (n : M) ≤ r
    · exact Metric.self_subset_cthickening (Metric.closedBall (n : M) r)
        (Metric.mem_closedBall.mpr hle)
    · have hlt : r < dist y (n : M) := lt_of_not_ge hle
      have hlt' : r < dist (n : M) y := by simpa only [dist_comm] using hlt
      have hrI : r ∈ Icc (0 : ℝ) (dist (n : M) y) := ⟨hr, hlt'.le⟩
      have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (dist (n : M) y) := ⟨le_rfl, dist_nonneg⟩
      obtain ⟨c, hc0, hcend, hcdist⟩ :=
        Manifold.exists_unit_speed_segment_of_isRiemannianManifold (I := I) (n : M) y
      let z := c r
      have hzK : z ∈ Metric.closedBall (n : M) r := by
        rw [Metric.mem_closedBall]
        have h := hcdist r hrI 0 h0I
        rw [hc0] at h
        rw [show dist z (n : M) = dist (c r) (n : M) from rfl]
        exact le_of_eq (by simpa only [sub_zero, abs_of_nonneg hr] using h)
      have hyz : dist y z ≤ δ := by
        have h := hcdist (dist (n : M) y) ⟨dist_nonneg, le_rfl⟩ r hrI
        rw [hcend] at h
        rw [h, abs_of_nonneg (sub_nonneg.mpr hlt'.le)]
        have hyn : dist (n : M) y ≤ r + δ := by simpa only [dist_comm] using hy
        linarith
      rw [Metric.mem_cthickening_iff]
      refine (Metric.infEDist_le_edist_of_mem hzK).trans ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hyz
  have hLball : Metric.closedBall (n : M) (r + δ) ⊆ U := hstep.trans hδU
  have hL : 0 < r + δ := add_pos_of_nonneg_of_pos hr hδ
  have hd (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hNorm,
      ← IsRiemannianManifold.out (I := I)]
  let L : ℝ := r + δ
  have hbuffer : Metric.closedBall (n : M) L ⊆ U := by simpa only [L] using hLball
  have hnear : riemannianEDistOf g (n : M) (q : M) < ENNReal.ofReal L := by
    rw [hd, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hL).mpr (by change r < r + δ; linarith)
  let j := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) U ⟨n⟩
  have hjFun : (j : U → M) = Subtype.val :=
    U.openPartialHomeomorphSubtypeCoe_coe ⟨n⟩
  have hjTarget : j.target = U := U.openPartialHomeomorphSubtypeCoe_target ⟨n⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    hNorm.isContinuousRiemannianBundle
  have hclosed : riemannianClosedBallOf g (n : M) L = Metric.closedBall (n : M) L := by
    ext x
    change riemannianEDistOf g (n : M) x ≤ ENNReal.ofReal L ↔ dist x (n : M) ≤ L
    rw [hd, edist_dist]
    simpa only [dist_comm] using (ENNReal.ofReal_le_ofReal_iff hL.le)
  have hcpt : IsCompact (riemannianClosedBallOf g (n : M) L) :=
    hclosed ▸ isCompact_closedBall (n : M) L
  have hsource : riemannianClosedBallOf g (n : M) L ⊆ j.symm.source := by
    rw [hclosed]
    change Metric.closedBall (n : M) L ⊆ j.target
    rw [hjTarget]
    exact hbuffer
  have hmetric : ∀ x ∈ j.source, ∀ v w : TangentSpace I x,
      (g.restrictOpen U).inner x v w = g.inner (j x)
        (mfderiv I I (j : U → M) x v) (mfderiv I I (j : U → M) x w) := by
    intro x _hx v w
    change g.inner (x : M) v w = g.inner (x : M)
      (mfderiv I I (Subtype.val : U → M) x v) (mfderiv I I (Subtype.val : U → M) x w)
    rw [DifferentialGeometry.mfderiv_subtype_val_apply,
      DifferentialGeometry.mfderiv_subtype_val_apply]
  have hinverse (x : M) (hx : x ∈ riemannianClosedBallOf g (n : M) L)
      (v : TangentSpace I x) : g.inner x v v =
        (g.restrictOpen U).inner (j.symm x)
          (mfderiv I I (j.symm : M → U) x v) (mfderiv I I (j.symm : M → U) x v) :=
    DifferentialGeometry.Geometry.Geodesic.Convergence.metric_identity_of_partialDiffeomorph_inverse
      (g.restrictOpen U) g j hmetric x (hsource hx) v v
  have hlo := le_riemannianEDistOf_map_of_buffered g (g.restrictOpen U) j.symm (n : M)
    (lam := 0) (by norm_num) hcpt hsource
    (fun x hx v => by simpa only [sub_zero, one_pow, one_mul] using (hinverse x hx v).le)
    hnear
  have hhi := riemannianEDistOf_map_le_of_buffered g (g.restrictOpen U) j.symm (n : M)
    (lam := 0) hL (by norm_num) hsource
    (fun x hx v => by simpa only [add_zero, one_pow, one_mul] using (hinverse x hx v).symm.le)
    hnear
  have hnInv : j.symm (n : M) = n := by
    have hh := j.left_inv (show n ∈ j.source from mem_univ n)
    rwa [show j n = (n : M) from congrFun hjFun n] at hh
  have hqInv : j.symm (q : M) = q := by
    have hh := j.left_inv (show q ∈ j.source from mem_univ q)
    rwa [show j q = (q : M) from congrFun hjFun q] at hh
  rw [hnInv, hqInv, sub_zero, _root_.ENNReal.ofReal_one, one_mul, hd] at hlo
  rw [hnInv, hqInv, add_zero, _root_.ENNReal.ofReal_one, one_mul, hd] at hhi
  exact le_antisymm hhi hlo

end DifferentialGeometry.Geometry.Metric
