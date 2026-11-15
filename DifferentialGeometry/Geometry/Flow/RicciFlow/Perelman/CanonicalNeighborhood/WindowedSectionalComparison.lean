module

public import DifferentialGeometry.Geometry.Curvature.SectionalPerturbation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveSectionalScalingTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology


namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}

private theorem _root_.DifferentialGeometry.Geometry.Curvature.riemannOp_norm_le_of_rmNormSq_le
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N) (z : N) {K : ℝ} (hK : 0 ≤ K)
    (hrm : normSq0S g z 4 (metricRm04At g z) ≤ K ^ 2)
    (a b c : TangentSpace Topology.Manifold.ThreeSpaceModel z) :
    Real.sqrt (g.inner z (riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) z a b c)
      (riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) z a b c)) ≤
      K * Real.sqrt (g.inner z a a) * Real.sqrt (g.inner z b b) *
        Real.sqrt (g.inner z c c) := by
  have hn := riemannOp_normSq_le_of_rmNormSq_le g z hrm a b c
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ K ^ 2 * g.inner z a a * g.inner z b b * g.inner z c c := hn
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g z a),
        Real.sq_sqrt (metric_inner_self_nonneg g z b),
        Real.sq_sqrt (metric_inner_self_nonneg g z c)]

omit [SigmaCompactSpace M] in
private theorem windowed_metric_inner_sub_le
    {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    {s : ℝ} (hs : s ∈ Icc (-modelDepth delta) 0)
    {y : sourceOpen W.embedding}
    (hy : (y : W.model.M) ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint (modelRadius delta)) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y) :
    |(witnessPullbackMetric W.embedding (rescaledMetric S t (S.scalar t x) W.scalar_pos) s).inner
        y v w - (witnessModelMetric W.embedding W.model.S.base.metric s).inner y v w| ≤
      delta * Real.sqrt ((W.model.S.base.metric s).inner (y : W.model.M) v v) *
        Real.sqrt ((W.model.S.base.metric s).inner (y : W.model.M) w w) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (W.model.S.base.metric s) (y : W.model.M)
  have h := abs_apply_le_sqrt_normSq0S (W.model.S.base.metric s) (y : W.model.M) 2
    basis hON (W.comparison.jet 0 s (y : W.model.M))
    (vec2 (I := Topology.Manifold.ThreeSpaceModel) (x := (y : W.model.M)) v w)
  have hjet : Real.sqrt (normSq0S (W.model.S.base.metric s) (y : W.model.M) 2
      (W.comparison.jet 0 s (y : W.model.M))) ≤ delta :=
    W.comparison.close 0 0 (by omega) s hs (y : W.model.M) hy
  have hprod : (∏ i : Fin 2, Real.sqrt ((W.model.S.base.metric s).inner (y : W.model.M)
      (vec2 (I := Topology.Manifold.ThreeSpaceModel) (x := (y : W.model.M)) v w i)
      (vec2 (I := Topology.Manifold.ThreeSpaceModel) (x := (y : W.model.M)) v w i))) =
      Real.sqrt ((W.model.S.base.metric s).inner (y : W.model.M) v v) *
        Real.sqrt ((W.model.S.base.metric s).inner (y : W.model.M) w w) := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod, W.comparison.jet_zero, W.comparison.pullback_eq s (y : W.model.M) hy] at h
  rw [witnessPullbackMetric, openPullbackMetric_inner]
  exact h.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hjet
      (mul_nonneg (Real.sqrt_nonneg ((W.model.S.base.metric s).inner (y : W.model.M) v v))
        (Real.sqrt_nonneg ((W.model.S.base.metric s).inner (y : W.model.M) w w))))

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Curvature.secLower_of_metricCovDerivClose
    {g ĝ : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {U : Set M} {δ R K c c' L : ℝ}
    (hδ : 0 ≤ δ) (hc' : 0 ≤ c') (hL : 0 ≤ L)
    (hmetric : ∀ y ∈ U, ∀ u v : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      |ĝ.inner y u v - g.inner y u v| ≤
        δ * Real.sqrt (g.inner y u u) * Real.sqrt (g.inner y v v))
    (hdiff : ∀ y ∈ U, ∀ u v w : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      let d := riemannOp (cov := leviCivitaConnection ĝ) (hcov := leviCivitaConnection_contMDiffCovariantDerivative ĝ) y u v w -
        riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) y u v w
      Real.sqrt (g.inner y d d) ≤
        R * Real.sqrt (g.inner y u u) * Real.sqrt (g.inner y v v) *
          Real.sqrt (g.inner y w w))
    (hmodel : ∀ y ∈ U, ∀ u v w : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      let r := riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) y u v w
      Real.sqrt (g.inner y r r) ≤
        K * Real.sqrt (g.inner y u u) * Real.sqrt (g.inner y v v) *
          Real.sqrt (g.inner y w w))
    (hupper : ∀ y ∈ U, ∀ u : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      ĝ.inner y u u ≤ L * g.inner y u u)
    (hsec : SecLower g c U)
    (hsmall : ((1 + δ) * R + δ * K) + c' * L ^ 2 ≤ c) :
    SecLower ĝ c' U := by
  change ∀ y ∈ U, ∀ u v : TangentSpace Topology.Manifold.ThreeSpaceModel y,
    c' * (ĝ.inner y u u * ĝ.inner y v v - (ĝ.inner y u v) ^ 2) ≤
      metricRm04StandardAt ĝ y u v v u
  refine metricRm04StandardAt_lower_bound_on_of_metric_and_riemannOp_bounds
    ĝ g hδ hc' hL hmetric hdiff hmodel hupper ?_ hsmall
  intro y hy u v
  have hvec : vec4 (I := Topology.Manifold.ThreeSpaceModel) (x := y) u v v u =
      (fun i : Fin 4 => ![u, v, v, u] i) := by
    funext i
    fin_cases i <;> rfl
  simpa only [metricRm04StandardAt_apply, hvec] using hsec y hy u v

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.pullback_secLower_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hsec : SecLower (W.model.S.base.metric 0) C2⁻¹ K.domain.carrier)
    (hsmall : (1 + delta) * witnessRiemannC delta + delta * C2 ≤ C2⁻¹ / 2) :
    SecLower (witnessPullbackMetric W.embedding
      (rescaledMetric S t (S.scalar t x) W.scalar_pos) 0) ((8 * C2)⁻¹)
      (Subtype.val ⁻¹' K.domain.carrier) := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  let F := W.embedding
  let h := W.model.S.base.metric
  let ghat := rescaledMetric S t (S.scalar t x) W.scalar_pos
  let : SigmaCompactSpace (sourceOpen F) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (sourceOpen F).isOpen)
  have hcomplete : RiemannianMetricComplete (h 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hR : 0 < modelRadius delta := inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos)
  have horder : 2 ≤ modelOrder delta := by
    have hh := five_le_modelOrder W.eps_pos hdelta
    omega
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hmetric : ∀ y ∈ (Subtype.val ⁻¹' K.domain.carrier : Set (sourceOpen F)),
      ∀ u v : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      |(witnessPullbackMetric F ghat 0).inner y u v -
        (witnessModelMetric F h 0).inner y u v| ≤
        delta * Real.sqrt ((witnessModelMetric F h 0).inner y u u) *
          Real.sqrt ((witnessModelMetric F h 0).inner y v v) := by
    intro y hy u v
    exact windowed_metric_inner_sub_le W ht0
      (W.canonical_domain_subset_comparison_ball K hbuffer hy) u v
  have hdiff : ∀ y ∈ (Subtype.val ⁻¹' K.domain.carrier : Set (sourceOpen F)),
      ∀ u v w : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      let d := riemannOp (cov := leviCivitaConnection (witnessPullbackMetric F ghat 0)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessPullbackMetric F ghat 0)) y u v w -
        riemannOp (cov := leviCivitaConnection (witnessModelMetric F h 0)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h 0)) y u v w
      Real.sqrt ((witnessModelMetric F h 0).inner y d d) ≤
        witnessRiemannC delta * Real.sqrt ((witnessModelMetric F h 0).inner y u u) *
          Real.sqrt ((witnessModelMetric F h 0).inner y v v) *
          Real.sqrt ((witnessModelMetric F h 0).inner y w w) := by
    intro y hy u v w
    exact W.comparison.riemannOp_sub_norm_le (h 0) hcomplete W.model.basepoint hR
      W.eps_pos.le W.eps_lt_one horder ht0 (y := y)
      (W.canonical_domain_subset_comparison_ball K hbuffer hy) u v w
  have hmodel : ∀ y ∈ (Subtype.val ⁻¹' K.domain.carrier : Set (sourceOpen F)),
      ∀ u v w : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      let r := riemannOp (cov := leviCivitaConnection (witnessModelMetric F h 0)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h 0)) y u v w
      Real.sqrt ((witnessModelMetric F h 0).inner y r r) ≤
        C2 * Real.sqrt ((witnessModelMetric F h 0).inner y u u) *
          Real.sqrt ((witnessModelMetric F h 0).inner y v v) *
          Real.sqrt ((witnessModelMetric F h 0).inner y w w) := by
    intro y hy u v w
    have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
    have hrm : W.model.rmNormSq 0 (y : W.model.M) ≤ C2 ^ 2 := by
      have hb := K.rm_bound (y : W.model.M) hy
      rw [hbase, mul_one] at hb
      change Real.sqrt (W.model.rmNormSq 0 (y : W.model.M)) ≤ C2 at hb
      have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 (y : W.model.M))
      nlinarith [Real.sqrt_nonneg (W.model.rmNormSq 0 (y : W.model.M))]
    have hmodelnorm : normSq0S (witnessModelMetric F h 0) y 4
        (metricRm04At (witnessModelMetric F h 0) y) ≤ C2 ^ 2 := by
      rw [witnessModelMetric, Geometry.Neck.rmNormSq_restrictOpen (h 0) (sourceOpen F) y]
      exact hrm
    exact riemannOp_norm_le_of_rmNormSq_le (witnessModelMetric F h 0) y hC2.le
      hmodelnorm u v w
  have hupper : ∀ y ∈ (Subtype.val ⁻¹' K.domain.carrier : Set (sourceOpen F)),
      ∀ u : TangentSpace Topology.Manifold.ThreeSpaceModel y,
      (witnessPullbackMetric F ghat 0).inner y u u ≤
        2 * (witnessModelMetric F h 0).inner y u u := by
    intro y hy u
    have hyball := W.canonical_domain_subset_comparison_ball K hbuffer hy
    have hb := (W.comparison.equivalence 0 ht0 (y : W.model.M) hyball u).2
    rw [W.comparison.pullback_eq 0 (y : W.model.M) hyball (fun _ => u)] at hb
    rw [witnessPullbackMetric, openPullbackMetric_inner]
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + delta ≤ 2)
      (metric_inner_self_nonneg (witnessModelMetric F h 0) y u))
  have hsecU : SecLower (witnessModelMetric F h 0) C2⁻¹
      (Subtype.val ⁻¹' K.domain.carrier) := by
    intro y hy v w
    change C2⁻¹ *
        ((witnessModelMetric F h 0).inner y v v * (witnessModelMetric F h 0).inner y w w -
          (witnessModelMetric F h 0).inner y v w ^ 2) ≤
      metricRm04StandardAt (witnessModelMetric F h 0) y v w w v
    rw [witnessModelMetric, metricRm04StandardAt_restrictOpen]
    simp only [mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner]
    have hvec : vec4 (I := Topology.Manifold.ThreeSpaceModel) (x := (y : W.model.M)) v w w v =
        (fun i : Fin 4 => ![v, w, w, v] i) := by
      funext i
      fin_cases i <;> rfl
    erw [metricRm04StandardAt_apply, hvec]
    exact hsec (y : W.model.M) hy v w
  have hsmall' : ((1 + delta) * witnessRiemannC delta + delta * C2) +
      (8 * C2)⁻¹ * (2 : ℝ) ^ 2 ≤ C2⁻¹ := by
    have heq : (8 * C2)⁻¹ * (2 : ℝ) ^ 2 = C2⁻¹ / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  exact secLower_of_metricCovDerivClose (g := witnessModelMetric F h 0)
    (ĝ := witnessPullbackMetric F ghat 0)
    (U := Subtype.val ⁻¹' K.domain.carrier) (R := witnessRiemannC delta)
    (K := C2) (c := C2⁻¹) (c' := (8 * C2)⁻¹) (L := 2)
    W.eps_pos.le (inv_nonneg.mpr (mul_nonneg (by norm_num) hC2.le)) (by norm_num)
    hmetric hdiff hmodel hupper hsecU hsmall'

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.sectional_lower_bound_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hsec : SecLower (W.model.S.base.metric 0) C2⁻¹ K.domain.carrier)
    (hsmall : (1 + delta) * witnessRiemannC delta + delta * C2 ≤ C2⁻¹ / 2) :
    SecLower (S.base.metric t) ((8 * C2)⁻¹ * S.scalar t x)
      (W.embedding '' K.domain.carrier) := by
  let F := W.embedding
  let ghat := rescaledMetric S t (S.scalar t x) W.scalar_pos
  have hpull : SecLower (witnessPullbackMetric F ghat 0) ((8 * C2)⁻¹)
      (Subtype.val ⁻¹' K.domain.carrier) :=
    W.pullback_secLower_on_canonical_domain K hdelta hbuffer hsec hsmall
  have hsource := W.canonical_domain_subset_source K hbuffer
  have htarget : SecLower (ghat 0) ((8 * C2)⁻¹) (F '' K.domain.carrier) :=
    secLower_image_of_openPullbackMetric F hsource (ghat 0) hpull
  exact (secLower_scaleMetric_iff W.scalar_pos (S.base.metric t)
    (W.embedding '' K.domain.carrier)).mp (by simpa only [ghat, rescaledMetric,
      parabolicTime_zero, F] using htarget)

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.sectional_lower_bound_on_canonical_domain_of_small
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hsec : SecLower (W.model.S.base.metric 0) C2⁻¹ K.domain.carrier)
    (hsmall : 2 * C2 * (25 + C2) * delta ≤ 1) :
    SecLower (S.base.metric t) ((8 * C2)⁻¹ * S.scalar t x)
      (W.embedding '' K.domain.carrier) := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  apply W.sectional_lower_bound_on_canonical_domain K hdelta hbuffer hsec
  have hR := witnessRiemannC_le W.eps_pos.le hdelta
  have hprod := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ 1 + delta by linarith [W.eps_pos])
  have hquad : delta ^ 2 ≤ delta / 4 := by
    nlinarith [mul_nonneg W.eps_pos.le (sub_nonneg.mpr hdelta)]
  have herr : (1 + delta) * witnessRiemannC delta + delta * C2 ≤
      (25 + C2) * delta := by nlinarith
  have hbd : (25 + C2) * delta ≤ C2⁻¹ / 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * C2 by positivity)).mp
    have hinv : (2 * C2) * (C2⁻¹ / 2) = 1 := by field_simp
    rw [hinv]
    nlinarith
  exact herr.trans hbd

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
