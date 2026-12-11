module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Continuity
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.RadialMinimizer

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Exponential




open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
lemma sqrt_gInner_smul_self (g : SmoothRiemannianMetric I M) (p : M)
    {b : ℝ} (hb : 0 ≤ b) (v : TangentSpace I p) :
    Real.sqrt (g.inner p (b • v) (b • v)) = b * Real.sqrt (g.inner p v v) := by
  rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p b v, Real.sqrt_mul (sq_nonneg b),
    Real.sqrt_sq hb]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma continuous_gInner_self (g : SmoothRiemannianMetric I M) (p : M) :
    Continuous (fun v : TangentSpace I p => g.inner p v v) :=
  (g.inner p).continuous.clm_apply continuous_id

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma continuous_sqrt_gInner_self (g : SmoothRiemannianMetric I M) (p : M) :
    Continuous (fun v : TangentSpace I p => Real.sqrt (g.inner p v v)) :=
  Real.continuous_sqrt.comp (continuous_gInner_self (I := I) g p)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma gUnitSphere_isClosed (g : SmoothRiemannianMetric I M) (p : M) :
    IsClosed {w : TangentSpace I p | g.inner p w w = 1} :=
  isClosed_eq (continuous_gInner_self (I := I) g p) continuous_const

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma gUnitSphere_isBounded (g : SmoothRiemannianMetric I M) (p : M) :
    Bornology.IsBounded {w : TangentSpace I p | g.inner p w w = 1} := by
  obtain ⟨r, hr⟩ :=
    (NormedSpace.isVonNBounded_iff' ℝ (E := TangentSpace I p)).1 (g.isVonNBounded p)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * r, fun v hv => ?_⟩
  have hgvv : g.inner p v v = 1 := hv
  set w : TangentSpace I p := (2 : ℝ)⁻¹ • v with hw
  have hgw : g.inner p w w < 1 := by
    have hscale : g.inner p w w = (2 : ℝ)⁻¹ ^ 2 * g.inner p v v :=
      SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p _ v
    rw [hscale, hgvv]; norm_num
  have hwnorm : ‖w‖ ≤ r := hr w hgw
  have hv_eq : v = (2 : ℝ) • w := by rw [hw, smul_smul]; norm_num
  rw [hv_eq, norm_smul, Real.norm_eq_abs]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left hwnorm (by norm_num)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma gUnitSphere_isCompact (g : SmoothRiemannianMetric I M) (p : M) :
    IsCompact {w : TangentSpace I p | g.inner p w w = 1} := by
  have : ProperSpace (TangentSpace I p) :=
    FiniteDimensional.proper_real (TangentSpace I p)
  exact Metric.isCompact_of_isClosed_isBounded
    (gUnitSphere_isClosed (I := I) g p) (gUnitSphere_isBounded (I := I) g p)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
lemma gLenBall_isCompact (g : SmoothRiemannianMetric I M) (p : M) (C : ℝ) :
    IsCompact {v : E | Real.sqrt (g.inner p v v) ≤ C} := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (continuous_sqrt_gInner_self (I := I) g p)) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max 0
    (C / Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p)), fun v hv => ?_⟩
  have hc_pos : 0 < GaussLemma.metricCoerciveConst (I := I) g p :=
    GaussLemma.metricCoerciveConst_pos (I := I) g p
  have hsc_pos : 0 < Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p) :=
    Real.sqrt_pos.mpr hc_pos
  have hcoerc :
      GaussLemma.metricCoerciveConst (I := I) g p * ‖v‖ ^ 2 ≤ g.inner p v v :=
    GaussLemma.metricCoerciveConst_le (I := I) g p v
  have hkey :
      Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p) * ‖v‖ ≤
        Real.sqrt (g.inner p v v) := by
    have hlhs :
        Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p) * ‖v‖ =
          Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p * ‖v‖ ^ 2) := by
      rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (norm_nonneg v)]
    rw [hlhs]
    exact Real.sqrt_le_sqrt hcoerc
  have hnorm :
      ‖v‖ ≤ Real.sqrt (g.inner p v v) /
        Real.sqrt (GaussLemma.metricCoerciveConst (I := I) g p) := by
    rw [le_div_iff₀ hsc_pos, mul_comm]
    exact hkey
  exact hnorm.trans
    ((div_le_div_iff_of_pos_right hsc_pos).2 hv |>.trans (le_max_right _ _))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicSphere_isCompact
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (δ : ℝ) :
    IsCompact
      ((fun w : TangentSpace I p => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • w))
        '' {w : TangentSpace I p | g.inner p w w = 1}) := by
  have hexp : Continuous (fun v : TangentSpace I p =>
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v) :=
    Intrinsic.Geodesic.expMapIntrinsic_continuous (I := I) g hEnorm p
  have hscale : Continuous (fun w : TangentSpace I p => δ • w) :=
    continuous_const_smul δ
  have hcomp : Continuous
      (fun w : TangentSpace I p => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • w)) :=
    hexp.comp hscale
  exact (gUnitSphere_isCompact (I := I) g p).image hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
lemma continuous_riemannianEDist_to
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (q : M) :
    Continuous (fun q' : M => riemannianEDist I q' q) := by
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  exact (continuous_id.edist continuous_const)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem exists_min_riemannianEDist_on_intrinsicSphere
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (δ : ℝ) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      ∀ w : TangentSpace I p, g.inner p w w = 1 →
        riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • u)) q ≤
          riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • w)) q := by
  classical
  set f : TangentSpace I p → M :=
    fun w => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • w) with hf_def
  set sph : Set (TangentSpace I p) := {w : TangentSpace I p | g.inner p w w = 1}
    with hsph_def
  have hsph_ne : sph.Nonempty := by
    have hfin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
    obtain ⟨x, hx_ne⟩ : ∃ x : TangentSpace I p, x ≠ 0 :=
      ⟨(exists_ne (0 : E)).choose, (exists_ne (0 : E)).choose_spec⟩
    have hc_pos : 0 < g.inner p x x := g.pos p x hx_ne
    have hc_ne : g.inner p x x ≠ 0 := ne_of_gt hc_pos
    set s : ℝ := Real.sqrt (g.inner p x x)⁻¹ with hs_def
    have hs_sq : s * s = (g.inner p x x)⁻¹ := by
      rw [hs_def]
      exact Real.mul_self_sqrt (inv_nonneg.mpr hc_pos.le)
    refine ⟨s • x, ?_⟩
    change g.inner p (s • x) (s • x) = 1
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p s x]
    rw [show s ^ 2 = s * s by ring, hs_sq, inv_mul_cancel₀ hc_ne]
  have hcont : Continuous (fun x : M => riemannianEDist I x q) :=
    continuous_riemannianEDist_to (I := I) q
  have hfcont : Continuous f := by
    have hexp : Continuous (fun v : TangentSpace I p =>
        Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v) :=
      Intrinsic.Geodesic.expMapIntrinsic_continuous (I := I) g hEnorm p
    exact hexp.comp (continuous_const_smul δ)
  have hcompact : IsCompact sph := gUnitSphere_isCompact (I := I) g p
  have hcontOn : ContinuousOn (fun w : TangentSpace I p =>
      riemannianEDist I (f w) q) sph :=
    (hcont.comp hfcont).continuousOn
  obtain ⟨u, hu_mem, hu_min⟩ :=
    hcompact.exists_isMinOn hsph_ne hcontOn
  refine ⟨u, hu_mem, ?_⟩
  intro w hw
  exact hu_min (show w ∈ sph from hw)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem radialRay_continuous
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) :
    Continuous (fun t : ℝ => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) := by
  have heq : (fun t : ℝ => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u))
      = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u := by
    funext t
    rw [Intrinsic.Geodesic.expMapIntrinsic_def, Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u t]
  rw [heq]
  exact Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem riemannianEDist_ne_top
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (p q : M) : riemannianEDist I p q ≠ (⊤ : ℝ≥0∞) := by
  exact (Manifold.riemannianEDist_lt_top (I := I) p q).ne

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem radialDistToReal_continuous
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I p) :
    Continuous (fun t : ℝ =>
      (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal) := by
  have hray : Continuous (fun t : ℝ =>
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) :=
    radialRay_continuous (I := I) g hEnorm p u
  have hdist : Continuous (fun x : M => riemannianEDist I x q) :=
    continuous_riemannianEDist_to (I := I) q
  have hcomp : Continuous (fun t : ℝ =>
      riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q) :=
    hdist.comp hray
  refine ENNReal.continuousOn_toReal.comp_continuous hcomp (fun t => ?_)
  rw [Set.mem_ofPred_eq]
  exact riemannianEDist_ne_top (I := I) _ q

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem propagationSet_isClosed
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I p) (r : ℝ) :
    IsClosed
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) r ∧
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} := by
  have hdistCont : Continuous (fun t : ℝ =>
      (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal) :=
    radialDistToReal_continuous (I := I) g hEnorm p q u
  have hlinCont : Continuous (fun t : ℝ => r - t) :=
    continuous_const.sub continuous_id
  have heq : IsClosed
      {t : ℝ |
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} :=
    isClosed_eq hdistCont hlinCont
  have hsplit :
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) r ∧
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} =
      Set.Icc (0 : ℝ) r ∩
        {t : ℝ |
          (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
            = r - t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hsplit]
  exact isClosed_Icc.inter heq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem riemannianEDist_eq_zero_imp_eq
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (a b : M) (h : riemannianEDist I a b = 0) : a = b := by
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  have : T3Space M := inferInstance
  let em : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hedist : @edist M em.toEDist a b = 0 := h
  exact em.eq_of_edist_eq_zero hedist

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicGeodesic_speedSq_eq
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v t)
        (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t 1)
        (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t 1)
      = g.inner p v v := by
  set γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v with hγ_def
  have hgeo : IsGeodesic (I := I) g γ :=
    Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v
  have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ Set.univ :=
    Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v
  have hconst := Comparison.HopfRinow.isGeodesicOn_speedSq_const (I := I) g (t₀ := t) (t₁ := 0)
    isOpen_univ (hgeo.isGeodesicOn Set.univ) hC1 (Set.subset_univ _)
  rw [hconst]
  have h0 : γ 0 = p := Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hvelE : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (v : E) :=
    Intrinsic.Geodesic.intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
  refine (congrArg₂ (fun (x : M) (w : E) => g.inner x w w) h0 ?_)
  exact hvelE

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicGeo_velocity_ne
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) (t : Real) :
    mfderiv 𝓘(Real, Real) I
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t (1 : Real) ≠ 0 := by
  intro hzero
  have hspeed := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t
  have hinner0 :
      g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v t)
          (mfderiv 𝓘(Real, Real) I
            (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t (1 : Real))
          (mfderiv 𝓘(Real, Real) I
            (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t (1 : Real)) = 0 := by
    rw [hzero]
    simp
  exact (g.pos p v hv).ne' (hspeed.symm.trans hinner0)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicGeodesic_velocity_enorm_le
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) t (1 : ℝ)‖ₑ
      ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
  set γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v with hγ_def
  set c : ℝ := Real.sqrt (g.inner p v v) with hc_def
  have hc_nn : (0 : ℝ) ≤ c := Real.sqrt_nonneg _
  have hspeedSq : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = c ^ 2 := by
    rw [intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t, hc_def,
      Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p v)]
  rw [hEnorm]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  calc Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
      = Real.sqrt (c ^ 2) := by rw [hspeedSq]
    _ = c := Real.sqrt_sq hc_nn

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicGeodesic_riemannianEDist_le
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {s t : ℝ} (hst : s ≤ t) :
    riemannianEDist I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v s)
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v) * (t - s)) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v with hγ_def
  set c : ℝ := Real.sqrt (g.inner p v v) with hc_def
  have hc_nn : (0 : ℝ) ≤ c := Real.sqrt_nonneg _
  have hγ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc s t) :=
    (Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v).mono (Set.subset_univ _)
  have h_pathLen_le : pathELength I γ s t ≤ ENNReal.ofReal (c * (t - s)) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have h_le :
        ∫⁻ τ in Set.Icc s t, (fun τ => ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ) τ
          ≤ ∫⁻ _ in Set.Icc s t, ENNReal.ofReal c := by
      refine MeasureTheory.setLIntegral_mono' measurableSet_Icc (fun τ _ => ?_)
      simpa [hγ_def, hc_def] using
        intrinsicGeodesic_velocity_enorm_le (I := I) g hEnorm p v τ
    have h_const :
        (∫⁻ _ in Set.Icc s t, ENNReal.ofReal c)
          = ENNReal.ofReal c * MeasureTheory.volume (Set.Icc s t) :=
      MeasureTheory.setLIntegral_const (Set.Icc s t) (ENNReal.ofReal c)
    have h_vol : MeasureTheory.volume (Set.Icc s t) = ENNReal.ofReal (t - s) :=
      Real.volume_Icc
    have h_mul :
        ENNReal.ofReal c * ENNReal.ofReal (t - s) = ENNReal.ofReal (c * (t - s)) :=
      (ENNReal.ofReal_mul hc_nn).symm
    calc
      ∫⁻ τ in Set.Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ
          ≤ ∫⁻ _ in Set.Icc s t, ENNReal.ofReal c := h_le
      _ = ENNReal.ofReal c * MeasureTheory.volume (Set.Icc s t) := h_const
      _ = ENNReal.ofReal c * ENNReal.ofReal (t - s) := by rw [h_vol]
      _ = ENNReal.ofReal (c * (t - s)) := h_mul
  have h_dist_le : riemannianEDist I (γ s) (γ t) ≤ pathELength I γ s t :=
    riemannianEDist_le_pathELength (I := I) (γ := γ) (a := s) (b := t)
      hγ_C1 rfl rfl hst
  exact h_dist_le.trans h_pathLen_le

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem radial_dist_ne_top
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I p)
    (hpq : riemannianEDist I p q ≠ ⊤) (t : ℝ) :
    riemannianEDist I
      (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q ≠ ⊤ := by
  have hpr :
      riemannianEDist I p
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) ≠ ⊤ := by
    by_cases ht : 0 ≤ t
    · have hle := intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm p u (s := 0) (t := t) ht
      rw [Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p u] at hle
      have heq :
          Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u) =
            Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t := by
        rw [Intrinsic.Geodesic.expMapIntrinsic_def,
          Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u t]
      rw [heq]
      exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have hle := intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm p u (s := t) (t := 0) ht'
      rw [Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p u] at hle
      have heq :
          Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u) =
            Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t := by
        rw [Intrinsic.Geodesic.expMapIntrinsic_def,
          Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u t]
      rw [heq, riemannianEDist_comm]
      exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)
  have hrp :
      riemannianEDist I
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) p ≠ ⊤ := by
    rw [riemannianEDist_comm]
    exact hpr
  have htri :
      riemannianEDist I
          (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q ≤
        riemannianEDist I
            (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) p +
          riemannianEDist I p q :=
    riemannianEDist_triangle
  exact ne_of_lt (htri.trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_ne le_top hrp, lt_of_le_of_ne le_top hpq⟩))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem radialDist_cont_ne
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I p)
    (hpq : riemannianEDist I p q ≠ ⊤) :
    Continuous (fun t : ℝ =>
      (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal) := by
  have hray : Continuous (fun t : ℝ =>
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) :=
    radialRay_continuous (I := I) g hEnorm p u
  have hdist : Continuous (fun x : M => riemannianEDist I x q) :=
    continuous_riemannianEDist_to (I := I) q
  have hcomp : Continuous (fun t : ℝ =>
      riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q) :=
    hdist.comp hray
  refine ENNReal.continuousOn_toReal.comp_continuous hcomp (fun t => ?_)
  rw [Set.mem_ofPred_eq]
  exact radial_dist_ne_top (I := I) g hEnorm p q u hpq t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem propSet_closed_ne
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I p) (r : ℝ)
    (hpq : riemannianEDist I p q ≠ ⊤) :
    IsClosed
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) r ∧
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} := by
  have hdistCont : Continuous (fun t : ℝ =>
      (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal) :=
    radialDist_cont_ne (I := I) g hEnorm p q u hpq
  have hlinCont : Continuous (fun t : ℝ => r - t) :=
    continuous_const.sub continuous_id
  have heq : IsClosed
      {t : ℝ |
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} :=
    isClosed_eq hdistCont hlinCont
  have hsplit :
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) r ∧
        (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
          = r - t} =
      Set.Icc (0 : ℝ) r ∩
        {t : ℝ |
          (riemannianEDist I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u)) q).toReal
            = r - t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hsplit]
  exact isClosed_Icc.inter heq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem expMapIntrinsic_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p 0 = p := by
  set γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (0 : TangentSpace I p)
    with hγ_def
  have h0 : γ 0 = p := Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p 0
  have hspeed0 : Real.sqrt (g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p)) = 0 := by
    rw [show g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 0 by simp,
      Real.sqrt_zero]
  have hbound := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p
    (0 : TangentSpace I p) (s := 0) (t := 1) (by norm_num)
  rw [hspeed0, zero_mul, ENNReal.ofReal_zero] at hbound
  have hzero : riemannianEDist I (γ 0) (γ 1) = 0 := le_antisymm hbound (by simp)
  have heq : γ 0 = γ 1 :=
    riemannianEDist_eq_zero_imp_eq (I := I) (γ 0) (γ 1) hzero
  change γ 1 = p
  rw [← heq, h0]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_expMapIntrinsic_eq_expMap_radius
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I p},
      Real.sqrt (g.inner p (v : E) (v : E)) < ρ →
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v = expMap (I := I) g p v := by
  obtain ⟨ρ₁, hρ₁_pos, hbridge⟩ :=
    Intrinsic.Geodesic.expMapIntrinsic_eq_expMap_of_small (I := I) g hEnorm p
  obtain ⟨ρ₂, hρ₂_pos, hfoot⟩ :=
    Intrinsic.Geodesic.intrinsicGeodesic_foot_in_source_of_small (I := I) g hEnorm p
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_⟩
  intro v hv
  have hv₁ : Real.sqrt (g.inner p (v : E) (v : E)) < ρ₁ :=
    lt_of_lt_of_le hv (min_le_left _ _)
  have hv₂ : Real.sqrt (g.inner p (v : E) (v : E)) < ρ₂ :=
    lt_of_lt_of_le hv (min_le_right _ _)
  exact hbridge hv₁ (hfoot hv₂)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def expDiffeoRadius
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) : ℝ :=
  min
    (Classical.choose
      (exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p))
    (GaussLemma.metricCoerciveExpRadius (I := I) g p)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expDiffeoRadius_pos
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    0 < expDiffeoRadius (I := I) g hEnorm p := by
  rw [expDiffeoRadius, lt_min_iff]
  exact ⟨(Classical.choose_spec
      (exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p)).1,
    GaussLemma.metricCoerciveExpRadius_pos (I := I) g p⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expDiffeo_mem_of_lt
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {v : TangentSpace I p}
    (hv : Real.sqrt (g.inner p (v : E) (v : E)) <
      expDiffeoRadius (I := I) g hEnorm p) :
    (v : E) ∈ (Comparison.NormalCoordinates.expMapDiffeo (I := I) g p).source := by
  have hvGp : Real.sqrt (g.inner p (v : E) (v : E)) <
      GaussLemma.metricCoerciveExpRadius (I := I) g p :=
    lt_of_lt_of_le hv (min_le_right _ _)
  have hvNorm :=
    GaussLemma.norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hvGp
  exact GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hvNorm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expDiffeo_eq_intr
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {v : TangentSpace I p}
    (hv : Real.sqrt (g.inner p (v : E) (v : E)) <
      expDiffeoRadius (I := I) g hEnorm p) :
    Comparison.NormalCoordinates.expMapDiffeo (I := I) g p (v : E) =
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v := by
  have hvAgree : Real.sqrt (g.inner p (v : E) (v : E)) <
      Classical.choose
        (exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p) :=
    lt_of_lt_of_le hv (min_le_left _ _)
  have hvSource := expDiffeo_mem_of_lt (I := I) g hEnorm p hv
  rw [Comparison.NormalCoordinates.expMapDiffeo_apply_eq (I := I) g p hvSource]
  exact ((Classical.choose_spec
    (exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p)).2 hvAgree).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem radial_riemannianEDist_eq_of_small
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {u : TangentSpace I p}, g.inner p u u = 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ < ρ →
        riemannianEDist I p (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (δ • u))
          = ENNReal.ofReal δ := by
  obtain ⟨ρ₀, hρ₀_pos, hagree⟩ :=
    exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p
  set ρ : ℝ := min ρ₀ (GaussLemma.metricCoerciveExpRadius (I := I) g p) with hρ_def
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (GaussLemma.metricCoerciveExpRadius_pos (I := I) g p)
  refine ⟨ρ, hρ_pos, ?_⟩
  intro u hu δ hδ_nn hδ
  set vδ : TangentSpace I p := δ • u with hvδ_def
  have hnorm_vδ : Real.sqrt (g.inner p (vδ : E) (vδ : E)) = δ := by
    rw [hvδ_def, sqrt_gInner_smul_self (I := I) g p hδ_nn u, hu, Real.sqrt_one, mul_one]
  have hvδ_lt_ρ₀ : Real.sqrt (g.inner p (vδ : E) (vδ : E)) < ρ₀ := by
    rw [hnorm_vδ]; exact lt_of_lt_of_le hδ (min_le_left _ _)
  have hvδ_lt_gp : Real.sqrt (g.inner p (vδ : E) (vδ : E)) < GaussLemma.metricCoerciveExpRadius (I := I) g p := by
    rw [hnorm_vδ]; exact lt_of_lt_of_le hδ (min_le_right _ _)
  have hagree_vδ : Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p vδ = expMap (I := I) g p vδ :=
    hagree hvδ_lt_ρ₀
  set vE : E := (vδ : E) with hvE_def
  have hvE_inner : g.inner p vE vE = g.inner p (vδ : E) (vδ : E) := rfl
  have hvE_lt_gp : Real.sqrt (g.inner p vE vE) < GaussLemma.metricCoerciveExpRadius (I := I) g p := by
    rw [hvE_inner]; exact hvδ_lt_gp
  have hvδ_normE : ‖vE‖ < GaussLemma.expMapC2Radius (I := I) g p :=
    GaussLemma.norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hvE_lt_gp
  have hvδ_dom : (show TangentSpace I p from vE) ∈ expDomain (I := I) g p :=
    GaussLemma.mem_expDomain_of_norm_lt_radius (I := I) g p hvδ_normE
  have hvδ_ball : vE ∈ (Comparison.NormalCoordinates.normalChartAt (I := I) g p).target :=
    GaussLemma.ball_subset_normalChartAt_target (I := I) g p hvδ_normE
  have hlower :
      ENNReal.ofReal (Real.sqrt (g.inner p vE vE)) ≤
        riemannianEDist I p (expMap (I := I) g p (show TangentSpace I p from vE)) :=
    GaussLemma.normalBall_radial_length_le_riemannianEDist (I := I) g p hEnorm hvδ_ball hvE_lt_gp
  have hupper :
      riemannianEDist I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p vδ 0)
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p vδ 1)
        ≤ ENNReal.ofReal (Real.sqrt (g.inner p vδ vδ) * (1 - 0)) :=
    intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p vδ (by norm_num)
  rw [hnorm_vδ] at hlower
  have hg0 : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p vδ 0 = p :=
    Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p vδ
  have hg1 : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p vδ 1 = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p vδ :=
    rfl
  rw [hg0, hg1, hnorm_vδ, sub_zero, mul_one] at hupper
  have hlower' :
      ENNReal.ofReal δ ≤ riemannianEDist I p (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p vδ) := by
    rw [hagree_vδ]; exact hlower
  exact le_antisymm hupper hlower'

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDist_expMapIntrinsic_eq_norm_of_small
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {w : TangentSpace I p},
      Real.sqrt (g.inner p (w : E) (w : E)) < ρ →
        riemannianEDist I p (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p w)
          = ENNReal.ofReal (Real.sqrt (g.inner p (w : E) (w : E))) := by
  obtain ⟨ρ, hρ_pos, hradial⟩ := radial_riemannianEDist_eq_of_small (I := I) g hEnorm p
  refine ⟨ρ, hρ_pos, ?_⟩
  intro w hw
  set s : ℝ := Real.sqrt (g.inner p (w : E) (w : E)) with hs_def
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs_nn with hs0 | hspos
  · have hs_eq : s = 0 := hs0.symm
    have hww0 : g.inner p (w : E) (w : E) = 0 := by
      have hsq : Real.sqrt (g.inner p (w : E) (w : E)) = 0 := hs_eq
      nlinarith [Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p w), hsq,
        metric_inner_self_nonneg (I := I) g p w]
    have hw0 : w = 0 := by
      by_contra hne
      exact absurd hww0 (ne_of_gt (g.pos p w hne))
    rw [hw0, expMapIntrinsic_zero (I := I) g hEnorm p, riemannianEDist_self, hs_eq,
      ENNReal.ofReal_zero]
  · set u : TangentSpace I p := s⁻¹ • w with hu_def
    have hu_unit : g.inner p u u = 1 := by
      rw [hu_def, SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p s⁻¹ w]
      rw [show (s⁻¹) ^ 2 = (s ^ 2)⁻¹ by rw [inv_pow]]
      rw [show g.inner p (w : E) (w : E) = s ^ 2 from
        (Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p w)).symm]
      exact inv_mul_cancel₀ (by positivity)
    have hw_eq : w = s • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hspos), one_smul]
    rw [hw_eq, hradial hu_unit hs_nn hw]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expMapIntrinsic_local_surjective
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {q : M},
      q ∈ (Comparison.NormalCoordinates.normalChartAt (I := I) g p).source →
      Real.sqrt (g.inner p
        ((Comparison.NormalCoordinates.normalChartAt (I := I) g p q : E))
        ((Comparison.NormalCoordinates.normalChartAt (I := I) g p q : E))) < ρ →
      ∃ w : TangentSpace I p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p w = q ∧
        Real.sqrt (g.inner p (w : E) (w : E)) = (riemannianEDist I p q).toReal := by
  obtain ⟨ρ₁, hρ₁_pos, hagree⟩ :=
    exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm p
  obtain ⟨ρ₂, hρ₂_pos, hdist⟩ :=
    riemannianEDist_expMapIntrinsic_eq_norm_of_small (I := I) g hEnorm p
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_⟩
  intro q hq_source hsmall
  set ψ := Comparison.NormalCoordinates.normalChartAt (I := I) g p with hψ_def
  set w : E := ψ q with hw_def
  have hw_lt1 : Real.sqrt (g.inner p (w : E) (w : E)) < ρ₁ :=
    lt_of_lt_of_le hsmall (min_le_left _ _)
  have hw_lt2 : Real.sqrt (g.inner p (w : E) (w : E)) < ρ₂ :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  have hw_target : w ∈ ψ.target := by
    rw [hw_def]; exact ψ.map_source hq_source
  have hexp_eq_q : expMap (I := I) g p (show TangentSpace I p from w) = q := by
    have hround : ψ.symm (ψ q) = q :=
      Comparison.NormalCoordinates.normalChartAt_left_inv (I := I) g p hq_source
    have hsymm : ψ.symm w = expMap (I := I) g p (show TangentSpace I p from w) :=
      Comparison.NormalCoordinates.normalChartAt_symm_apply (I := I) g p
        (show w ∈ ψ.symm.source from hw_target)
    rw [← hsymm, hw_def, hround]
  have hintr_eq_q :
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from w) = q := by
    rw [hagree hw_lt1, hexp_eq_q]
  refine ⟨(show TangentSpace I p from w), hintr_eq_q, ?_⟩
  have hd : riemannianEDist I p
      (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from w))
      = ENNReal.ofReal (Real.sqrt (g.inner p (w : E) (w : E))) := hdist hw_lt2
  rw [hintr_eq_q] at hd
  rw [hd, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
theorem chartCurve_contDiffAt_top_of_isGeodesicOn
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn
      (I := I) g γ s)
    (hcont : ContinuousOn γ s) :
    ContDiffAt ℝ ∞
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve.chartCurve
        (I := I) (γ t) γ) t := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set α : M := γ t with hα_def
  set u : ℝ → E := DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve.chartCurve
    (I := I) α γ with hu_def
  have hα_source : α ∈ (chartAt H α).source := mem_chart_source H α
  have hcontAt_t : ContinuousAt γ t := hcont.continuousAt (hs.mem_nhds ht)
  have hsrc_nhds : (fun s' => γ s') ⁻¹' (chartAt H α).source ∈ 𝓝 t :=
    hcontAt_t.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds hα_source)
  have hW_nhds : (fun s' => γ s') ⁻¹' (chartAt H α).source ∩ s ∈ 𝓝 t :=
    Filter.inter_mem hsrc_nhds (hs.mem_nhds ht)
  obtain ⟨W', hW'_sub, hW'_open, htW'⟩ := mem_nhds_iff.mp hW_nhds
  have hW'_source : ∀ r ∈ W', γ r ∈ (chartAt H α).source := fun r hr => (hW'_sub hr).1
  have hW'_geo : ∀ r ∈ W',
      DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt
        (I := I) g γ r := fun r hr => hγ r (hW'_sub hr).2
  have hW'_contAt : ∀ r ∈ W', ContinuousAt γ r :=
    fun r hr => hcont.continuousAt (hs.mem_nhds (hW'_sub hr).2)
  set Z : ℝ → E × E := fun r => (u r, deriv u r) with hZ_def
  have hZ_ode : ∀ r ∈ W',
      HasDerivAt Z
        (DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF
          (I := I) g α (Z r)) r := by
    intro r hr
    have hu_d : HasDerivAt u (deriv u r) r := by
      have hev :=
        DifferentialGeometry.Geometry.Geodesic.Local.hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt_uniq
          (I := I) g α (γ := γ) (t := r) (hW'_contAt r hr) (hW'_source r hr)
          (hW'_geo r hr)
      simpa [hu_def] using hev.self_of_nhds
    have hdu_d : HasDerivAt (deriv u)
        (- DifferentialGeometry.Geometry.Geodesic.Equation.chartChristoffelContraction
            (I := I) g α (deriv u r) (deriv u r) (u r)) r := by
      simpa [hu_def] using
        DifferentialGeometry.Geometry.Geodesic.Local.hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity_uniq
          (I := I) g α (γ := γ) (t := r) (hW'_contAt r hr) (hW'_source r hr)
          (hW'_geo r hr)
    have hprod : HasDerivAt Z
        (deriv u r,
          - DifferentialGeometry.Geometry.Geodesic.Equation.chartChristoffelContraction
              (I := I) g α (deriv u r) (deriv u r) (u r)) r :=
      hu_d.prodMk hdu_d
    simpa only [hZ_def,
      DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF_mk] using hprod
  have hu_int : ∀ r ∈ W', u r ∈ interior (extChartAt I α).target := by
    intro r hr
    have hur : u r = extChartAt I α (γ r) := by
      rw [hu_def,
        DifferentialGeometry.Geometry.Connection.ParallelTransport.chartCurve_def]
    rw [hur]
    exact DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) α
      ((extChartAt I α).map_source (by rw [extChartAt_source]; exact hW'_source r hr))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW'_open t htW'
  set a : ℝ := t - ε / 2 with ha_def
  set b : ℝ := t + ε / 2 with hb_def
  have hIcc_sub : Set.Icc a b ⊆ W' := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    rcases hr with ⟨hr1, hr2⟩
    rw [abs_lt]
    refine ⟨by simp only [ha_def] at hr1; linarith, by simp only [hb_def] at hr2; linarith⟩
  have ht_mem_lo : a < t := by simp only [ha_def]; linarith
  have ht_mem_hi : t < b := by simp only [hb_def]; linarith
  have hZ_smooth : ContDiffOn ℝ ∞ Z (Set.Icc a b) := by
    refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := fun _ : ℝ =>
        DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF (I := I) g α)
      (u := interior (extChartAt I α).target ×ˢ (Set.univ : Set E))
      (n := (⊤ : ℕ∞)) ?_ ?_ ?_
    · have huncurry :
          Function.uncurry
            (fun _ : ℝ =>
              DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF (I := I) g α)
            = fun p : ℝ × (E × E) =>
                DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF
                  (I := I) g α p.2 := by
        funext p; rfl
      rw [huncurry]
      exact (DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF_contDiffOn
        (I := I) g α).comp contDiffOn_snd (fun p hp => hp.2)
    · intro r hr
      exact (hZ_ode r (hIcc_sub hr)).hasDerivWithinAt
    · intro r hr
      exact ⟨hu_int r (hIcc_sub hr), Set.mem_univ _⟩
  have hZ_at : ContDiffAt ℝ ∞ Z t :=
    (hZ_smooth.contDiffWithinAt ⟨ht_mem_lo.le, ht_mem_hi.le⟩).contDiffAt
      (Icc_mem_nhds ht_mem_lo ht_mem_hi)
  have hu_at : ContDiffAt ℝ ∞ u t := by
    have hfst := hZ_at.fst
    simpa [hZ_def] using hfst
  rw [hu_def] at hu_at
  exact hu_at

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_contMDiffAt_top
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn
      (I := I) g γ s)
    (hcont : ContinuousOn γ s) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := by
  classical
  set α : M := γ t with hα_def
  set u : ℝ → E := DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve.chartCurve
    (I := I) α γ with hu_def
  have hu_cd : ContDiffAt ℝ ∞ u t :=
    chartCurve_contDiffAt_top_of_isGeodesicOn (I := I) g hs ht hγ hcont
  have hu_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u t := hu_cd.contMDiffAt
  have hα_source : α ∈ (chartAt H α).source := mem_chart_source H α
  have hα_ext_source : α ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hα_source
  have hut_eq : u t = extChartAt I α α := by
    rw [hu_def,
      DifferentialGeometry.Geometry.Connection.ParallelTransport.chartCurve_def, hα_def]
  have hut_target : u t ∈ (extChartAt I α).target := by
    rw [hut_eq]; exact (extChartAt I α).map_source hα_ext_source
  have htarget_nhds : (extChartAt I α).target ∈ 𝓝 (u t) := by
    have hut_int : u t ∈ interior (extChartAt I α).target := by
      rw [hut_eq]
      exact DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
        (I := I) α ((extChartAt I α).map_source hα_ext_source)
    exact mem_nhds_iff.mpr ⟨interior (extChartAt I α).target, interior_subset,
      isOpen_interior, hut_int⟩
  have hsymm_within : ContMDiffWithinAt 𝓘(ℝ, E) I ∞
      (extChartAt I α).symm (extChartAt I α).target (u t) :=
    contMDiffWithinAt_extChartAt_symm_target (I := I) α hut_target
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I α).symm (u t) :=
    hsymm_within.contMDiffAt htarget_nhds
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ ((extChartAt I α).symm ∘ u) t :=
    hsymm_at.comp t hu_cmd
  have hcontAt_t : ContinuousAt γ t := hcont.continuousAt (hs.mem_nhds ht)
  have hsrc_nhds : (fun s' => γ s') ⁻¹' (chartAt H α).source ∈ 𝓝 t :=
    hcontAt_t.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds hα_source)
  have heq : ((extChartAt I α).symm ∘ u) =ᶠ[𝓝 t] γ := by
    filter_upwards [hsrc_nhds] with s' hs'
    have hs'_ext : γ s' ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact hs'
    change (extChartAt I α).symm (u s') = γ s'
    rw [hu_def,
      DifferentialGeometry.Geometry.Connection.ParallelTransport.chartCurve_def]
    exact (extChartAt I α).left_inv hs'_ext
  exact hcomp.congr_of_eventuallyEq heq.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_contMDiffOn_top
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ}
    (hs : IsOpen s)
    (hγ : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn
      (I := I) g γ s)
    (hcont : ContinuousOn γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s := fun _t ht =>
  (isGeodesicOn_contMDiffAt_top (I := I) g hs ht hγ hcont).contMDiffWithinAt

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem isGeodesic_contMDiff
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic (I := I) g γ)
    (hcont : Continuous γ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  rw [← contMDiffOn_univ]
  exact isGeodesicOn_contMDiffOn_top (I := I) g isOpen_univ
    (hγ.isGeodesicOn Set.univ) hcont.continuousOn

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_radial_intermediate_point
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x q : M) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hxq : riemannianEDist I x q = ENNReal.ofReal ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {δ : ℝ}, 0 < δ → δ < R → δ < ρ →
      ∃ (y : M) (w : TangentSpace I x), g.inner x w w = 1 ∧
        y = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm x (δ • w) ∧
        riemannianEDist I x y = ENNReal.ofReal δ ∧
        riemannianEDist I y q = ENNReal.ofReal (ρ - δ) := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨ρ₀, hρ₀_pos, hagree⟩ :=
    exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm x
  obtain ⟨ρ₂, hρ₂_pos, hradial⟩ :=
    radial_riemannianEDist_eq_of_small (I := I) g hEnorm x
  refine ⟨min ρ₀ (min ρ₂ (GaussLemma.metricCoerciveExpRadius (I := I) g x)),
    lt_min hρ₀_pos (lt_min hρ₂_pos (GaussLemma.metricCoerciveExpRadius_pos (I := I) g x)), ?_⟩
  intro δ hδ_pos hδ_R hδ_lt_ρ
  have hδ_lt_ρ₀ : δ < ρ₀ := lt_of_lt_of_le hδ_R (min_le_left _ _)
  have hδ_lt_ρ₂ : δ < ρ₂ := lt_of_lt_of_le hδ_R (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_R : δ < GaussLemma.metricCoerciveExpRadius (I := I) g x :=
    lt_of_lt_of_le hδ_R (le_trans (min_le_right _ _) (min_le_right _ _))
  set f : TangentSpace I x → M :=
    fun w => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm x (δ • w) with hf_def
  set sph : Set (TangentSpace I x) := {w : TangentSpace I x | g.inner x w w = 1}
    with hsph_def
  have hsph_ne : sph.Nonempty := by
    have hfin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
    obtain ⟨a, ha_ne⟩ : ∃ a : TangentSpace I x, a ≠ 0 :=
      ⟨(exists_ne (0 : E)).choose, (exists_ne (0 : E)).choose_spec⟩
    have hc_pos : 0 < g.inner x a a := g.pos x a ha_ne
    set s : ℝ := Real.sqrt (g.inner x a a)⁻¹ with hs_def
    have hs_sq : s * s = (g.inner x a a)⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr hc_pos.le)
    refine ⟨s • a, ?_⟩
    change g.inner x (s • a) (s • a) = 1
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g x s a, show s ^ 2 = s * s by ring, hs_sq,
      inv_mul_cancel₀ (ne_of_gt hc_pos)]
  have hsph_compact : IsCompact sph := gUnitSphere_isCompact (I := I) g x
  set F : E → M := fun u : E => (expMap (I := I) g x (show TangentSpace I x from u) : M) with hF_def
  have hsphnorm : ∀ w ∈ sph,
      Real.sqrt (g.inner x ((δ • w : TangentSpace I x) : E)
        ((δ • w : TangentSpace I x) : E)) = δ := by
    intro w hw
    have hwu : g.inner x w w = 1 := hw
    rw [sqrt_gInner_smul_self (I := I) g x hδ_pos.le w, hwu, Real.sqrt_one, mul_one]
  have hf_agree : ∀ w ∈ sph, f w = F (δ • (w : E)) := by
    intro w hw
    have hlt : Real.sqrt (g.inner x ((δ • w : TangentSpace I x) : E)
        ((δ • w : TangentSpace I x) : E)) < ρ₀ := by rw [hsphnorm w hw]; exact hδ_lt_ρ₀
    rw [hf_def, hF_def]
    exact hagree hlt
  have hexp_contOn : ContinuousOn (fun w : TangentSpace I x => F (δ • (w : E))) sph := by
    intro w₀ hw₀
    have hball : Real.sqrt (g.inner x ((δ • w₀ : TangentSpace I x) : E)
        ((δ • w₀ : TangentSpace I x) : E)) < GaussLemma.metricCoerciveExpRadius (I := I) g x := by
      rw [hsphnorm w₀ hw₀]; exact hδ_lt_R
    have hEucl := GaussLemma.norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g x hball
    have hcd : ContMDiffAt 𝓘(ℝ, E) I 2 F ((δ • (w₀ : E)) : E) :=
      GaussLemma.expMap_contMDiffAt2_of_norm_lt_radius (I := I) g x hEucl
    have hcontAt_u : ContinuousAt F ((δ • (w₀ : E)) : E) := hcd.continuousAt
    have hscale : ContinuousAt (fun w : TangentSpace I x => ((δ • (w : E)) : E)) w₀ :=
      (continuous_const_smul δ).continuousAt
    exact (hcontAt_u.comp hscale).continuousWithinAt
  have hf_contOn : ContinuousOn f sph := hexp_contOn.congr hf_agree
  have hS_compact : IsCompact (f '' sph) := hsph_compact.image_of_continuousOn hf_contOn
  have hS_ne : (f '' sph).Nonempty := hsph_ne.image f
  have hcont : Continuous (fun z : M => riemannianEDist I z q) :=
    continuous_riemannianEDist_to (I := I) q
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  obtain ⟨w, hw_unit, hw_eq⟩ := hy₀_mem
  simp only [hf_def] at hw_eq
  have hdxy : riemannianEDist I x y₀ = ENNReal.ofReal δ := by
    have := hradial hw_unit hδ_pos.le hδ_lt_ρ₂
    rwa [hw_eq] at this
  refine ⟨y₀, w, hw_unit, hw_eq.symm, hdxy, ?_⟩
  have hρδ_nn : 0 ≤ ρ - δ := (sub_nonneg.mpr hδ_lt_ρ.le)
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  have hge : ENNReal.ofReal (ρ - δ) ≤ riemannianEDist I y₀ q := by
    have htri : riemannianEDist I x q ≤ riemannianEDist I x y₀ + riemannianEDist I y₀ q :=
      riemannianEDist_triangle
    rw [hxq, hdxy] at htri
    have hsplit : ENNReal.ofReal ρ = ENNReal.ofReal δ + ENNReal.ofReal (ρ - δ) := by
      rw [← ENNReal.ofReal_add hδ_nn hρδ_nn]; congr 1; ring
    rw [hsplit] at htri
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri
  have hcont_from_x : Continuous (fun z : M => riemannianEDist I x z) := by
    have hc := continuous_riemannianEDist_to (I := I) (M := M) x
    have heq : (fun z : M => riemannianEDist I x z) = (fun z : M => riemannianEDist I z x) := by
      funext z; exact riemannianEDist_comm
    rw [heq]; exact hc
  have hcore : ∀ ε : ℝ, 0 < ε → riemannianEDist I y₀ q ≤ ENNReal.ofReal (ρ - δ + ε) := by
    intro ε hε
    have hlt : riemannianEDist I x q < ENNReal.ofReal (ρ + ε) := by
      rw [hxq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr (by linarith)
    obtain ⟨P, hP0, hP1, hP_C1, hP_len⟩ := exists_lt_of_riemannianEDist_lt hlt
    set h : ℝ → ℝ := fun t => (riemannianEDist I x (P t)).toReal with hh_def
    have hP_contOn : ContinuousOn P (Set.Icc (0 : ℝ) 1) := hP_C1.continuousOn
    have hP_fin : ∀ t ∈ Set.Icc (0 : ℝ) 1, riemannianEDist I x (P t) ≠ ⊤ := by
      intro t ht
      have hC1_sub : ContMDiffOn 𝓘(ℝ, ℝ) I 1 P (Set.Icc 0 t) :=
        hP_C1.mono (Set.Icc_subset_Icc le_rfl ht.2)
      have hdist_le : riemannianEDist I x (P t) ≤ pathELength I P 0 t :=
        riemannianEDist_le_pathELength (I := I) (γ := P) (a := 0) (b := t)
          hC1_sub hP0 rfl ht.1
      have hlen_le : pathELength I P 0 t ≤ pathELength I P 0 1 :=
        pathELength_mono le_rfl ht.2
      exact ne_of_lt ((hdist_le.trans hlen_le).trans_lt
        (hP_len.trans ENNReal.ofReal_lt_top))
    have hh_contOn : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
      have hdistP : ContinuousOn (fun t : ℝ => riemannianEDist I x (P t)) (Set.Icc 0 1) :=
        hcont_from_x.comp_continuousOn hP_contOn
      refine ENNReal.continuousOn_toReal.comp' hdistP ?_
      intro t ht
      exact hP_fin t ht
    have hh0 : h 0 = 0 := by
      simp only [hh_def, hP0, riemannianEDist_self, ENNReal.toReal_zero]
    have hh1 : h 1 = ρ := by
      simp only [hh_def, hP1, hxq, ENNReal.toReal_ofReal hρ_pos.le]
    have hδ_mem : δ ∈ Set.Icc (h 0) (h 1) := by
      rw [hh0, hh1]; exact ⟨hδ_nn, hδ_lt_ρ.le⟩
    obtain ⟨ts, hts_mem, hts_eq⟩ :=
      intermediate_value_Icc (zero_le_one) hh_contOn hδ_mem
    set z : M := P ts with hz_def
    have hz_fin : riemannianEDist I x z ≠ ⊤ := hP_fin ts hts_mem
    have hdxz : riemannianEDist I x z = ENNReal.ofReal δ := by
      have : (riemannianEDist I x z).toReal = δ := hts_eq
      rw [← this, ENNReal.ofReal_toReal hz_fin]
    have hdxz_real : (riemannianEDist I x z).toReal = δ := hts_eq
    have hz_lt_R : (riemannianEDist I x z).toReal < GaussLemma.metricCoerciveExpRadius (I := I) g x := by
      rw [hdxz_real]; exact hδ_lt_R
    obtain ⟨vz, hvz_target, hvz_dom, hvz_norm, hz_eq⟩ :=
      GaussLemma.metricBall_subset_normalBall_of_exp (I := I) g x hEnorm hz_fin hz_lt_R
    rw [hdxz_real] at hvz_norm
    set wz : TangentSpace I x := (δ⁻¹ : ℝ) • (show TangentSpace I x from vz) with hwz_def
    have hgvz : g.inner x (show TangentSpace I x from vz)
      (show TangentSpace I x from vz) = δ ^ 2 := by
      have := Real.sq_sqrt (metric_inner_self_nonneg (I := I) g x (show TangentSpace I x from vz))
      rw [hvz_norm] at this; linarith [this]
    have hwz_unit : g.inner x wz wz = 1 := by
      rw [hwz_def, SmoothRiemannianMetric.metric_inner_smul_self (I := I) g x δ⁻¹ (show TangentSpace I x from vz), hgvz,
        show (δ⁻¹) ^ 2 = (δ ^ 2)⁻¹ by rw [inv_pow]]
      exact inv_mul_cancel₀ (by positivity)
    have hδwz : (δ : ℝ) • wz = (show TangentSpace I x from vz) := by
      rw [hwz_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hδ_pos), one_smul]
    have hz_in_S : z ∈ f '' sph := by
      refine ⟨wz, hwz_unit, ?_⟩
      change Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm x (δ • wz) = z
      have hgwz : Real.sqrt (g.inner x ((δ • wz : TangentSpace I x) : E)
          ((δ • wz : TangentSpace I x) : E)) < ρ₀ := by
        rw [show ((δ • wz : TangentSpace I x) : E) = (show TangentSpace I x from vz) from hδwz]
        rw [hvz_norm]; exact hδ_lt_ρ₀
      rw [hagree hgwz, hδwz, ← hz_eq]
    have hmin_z : riemannianEDist I y₀ q ≤ riemannianEDist I z q := hy₀_min hz_in_S
    have hts_le_one : ts ≤ 1 := hts_mem.2
    have hts_nn : 0 ≤ ts := hts_mem.1
    have hC1_left : ContMDiffOn 𝓘(ℝ, ℝ) I 1 P (Set.Icc 0 ts) :=
      hP_C1.mono (Set.Icc_subset_Icc le_rfl hts_le_one)
    have hC1_right : ContMDiffOn 𝓘(ℝ, ℝ) I 1 P (Set.Icc ts 1) :=
      hP_C1.mono (Set.Icc_subset_Icc hts_nn le_rfl)
    have hdxz_path : riemannianEDist I x z ≤ pathELength I P 0 ts :=
      riemannianEDist_le_pathELength (I := I) (γ := P) (a := 0) (b := ts) hC1_left hP0 rfl hts_nn
    have hdzq_path : riemannianEDist I z q ≤ pathELength I P ts 1 :=
      riemannianEDist_le_pathELength (I := I) (γ := P) (a := ts) (b := 1) hC1_right rfl hP1
        hts_le_one
    have hadd : pathELength I P 0 ts + pathELength I P ts 1 = pathELength I P 0 1 :=
      Manifold.pathELength_add hts_nn hts_le_one
    have hsum_lt : ENNReal.ofReal δ + riemannianEDist I z q < ENNReal.ofReal (ρ + ε) := by
      calc ENNReal.ofReal δ + riemannianEDist I z q
          = riemannianEDist I x z + riemannianEDist I z q := by rw [hdxz]
        _ ≤ pathELength I P 0 ts + pathELength I P ts 1 := add_le_add hdxz_path hdzq_path
        _ = pathELength I P 0 1 := hadd
        _ < ENNReal.ofReal (ρ + ε) := hP_len
    have hsplit2 : ENNReal.ofReal (ρ + ε) = ENNReal.ofReal δ + ENNReal.ofReal (ρ - δ + ε) := by
      rw [← ENNReal.ofReal_add hδ_nn (by linarith)]; congr 1; ring
    rw [hsplit2] at hsum_lt
    have hzq_lt : riemannianEDist I z q < ENNReal.ofReal (ρ - δ + ε) :=
      (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum_lt
    exact hmin_z.trans hzq_lt.le
  have hle : riemannianEDist I y₀ q ≤ ENNReal.ofReal (ρ - δ) := by
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    have h1 : riemannianEDist I y₀ q ≤ ENNReal.ofReal (ρ - δ + (ε : ℝ)) :=
      hcore ε (by exact_mod_cast hε)
    refine h1.trans ?_
    rw [ENNReal.ofReal_add hρδ_nn (le_of_lt (by exact_mod_cast hε))]
    gcongr
    rw [ENNReal.ofReal_coe_nnreal]
  exact le_antisymm hle hge

open DifferentialGeometry.Geometry.Comparison.Variation.Curve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
private lemma chartSlice_mfderiv_value
    (c : M) (y₀ c₀ : E) (ηf : ℝ → ℝ)
    (hη_smooth : ContDiff ℝ ∞ ηf) (hη0 : ηf 0 = 0) (hη'0 : HasDerivAt ηf 1 0)
    (hmem : ∀ u : ℝ, y₀ + ηf u • c₀ ∈ (extChartAt I c).target)
    (hbase : (extChartAt I c).symm y₀ ∈ (chartAt H c).source) :
    ((mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => (extChartAt I c).symm (y₀ + ηf u • c₀)) 0 (1 : ℝ)) : E)
      = (trivializationAt E (TangentSpace I) c).symmL ℝ ((extChartAt I c).symm y₀) c₀ := by
  set ζ : ℝ → M := fun u : ℝ => (extChartAt I c).symm (y₀ + ηf u • c₀) with hζ
  have hsmooth_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (extChartAt I c).target :=
    contMDiffOn_extChartAt_symm c
  have hηM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ηf := by
    rw [contMDiff_iff_contDiff]; exact hη_smooth
  have hcurveE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun u : ℝ => y₀ + ηf u • c₀) :=
    contMDiff_const.add (hηM.smul contMDiff_const)
  have hζsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ ζ :=
    hsmooth_symm.comp_contMDiff hcurveE (fun u => hmem u)
  have hζ0 : ζ 0 ∈ (chartAt H c).source := by
    simp only [hζ, hη0, zero_smul, add_zero]; exact hbase
  have hbridge := ParallelTransport.Derivative.raw_mfderiv_eq_symmL_apply_fderiv (I := I) (M := M)
    (γ := ζ) hζsmooth c hζ0
  rw [hbridge]
  have hζ0eq : ζ 0 = (extChartAt I c).symm y₀ := by simp only [hζ, hη0, zero_smul, add_zero]
  rw [hζ0eq]
  congr 1
  have hcomp_eq : (fun u : ℝ => extChartAt I c (ζ u)) =ᶠ[nhds 0] (fun u : ℝ => y₀ + ηf u • c₀) := by
    filter_upwards with u
    simp only [hζ]
    rw [PartialEquiv.right_inv _ (hmem u)]
  have hfd : fderiv ℝ ((extChartAt I c) ∘ ζ) 0 (1 : ℝ)
      = fderiv ℝ (fun u : ℝ => y₀ + ηf u • c₀) 0 (1 : ℝ) := by
    apply Filter.EventuallyEq.fderiv_eq at hcomp_eq
    rw [show ((extChartAt I c) ∘ ζ) = (fun u : ℝ => extChartAt I c (ζ u)) from rfl, hcomp_eq]
  rw [hfd]
  have h : HasDerivAt (fun u : ℝ => ηf u • c₀) c₀ 0 := by
    have := hη'0.smul_const c₀; simpa using this
  have hderiv : HasDerivAt (fun u : ℝ => y₀ + ηf u • c₀) c₀ 0 := by
    have hsum := (hasDerivAt_const (0 : ℝ) y₀).add h
    rw [zero_add] at hsum; exact hsum
  rw [fderiv_apply_one_eq_deriv]
  exact hderiv.deriv

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
private lemma isSmoothVariation_of_chartGlue
    (c : M) (ξ : ℝ → M) (βf ηf : ℝ → ℝ) (w : E)
    (hξ : ContMDiff 𝓘(ℝ, ℝ) I ∞ ξ)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ βf) (hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ηf)
    (W : Set ℝ) (hWopen : IsOpen W) (hWsub : ∀ t ∈ W, ξ t ∈ (chartAt H c).source)
    (hsupp : tsupport βf ⊆ W)
    (hmem : ∀ p : ℝ × ℝ, p.2 ∈ W →
        extChartAt I c (ξ p.2) + ηf p.1 • (βf p.2 • w) ∈ (extChartAt I c).target)
    (Hfun : ℝ → ℝ → M)
    (hH_in : ∀ s t, t ∈ W → Hfun s t = (extChartAt I c).symm
        (extChartAt I c (ξ t) + ηf s • (βf t • w)))
    (hH_out : ∀ s t, t ∉ tsupport βf → Hfun s t = ξ t) :
    Comparison.Variation.Coordinates.IsSmoothVariation (I := I) (fun s t => Hfun s t) := by
  suffices hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => Hfun p.1 p.2) by
    exact hsmooth.of_le (ENat.LEInfty.out (m := ((8 : ℕ) : WithTop ℕ∞)))
  apply contMDiff_of_locally_contMDiffOn
  intro p
  by_cases hp : p.2 ∈ W
  · refine ⟨{q : ℝ × ℝ | q.2 ∈ W}, hWopen.preimage continuous_snd, hp, ?_⟩
    have hsmooth_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (extChartAt I c).target :=
      contMDiffOn_extChartAt_symm c
    have hcurve : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × ℝ => extChartAt I c (ξ q.2) + ηf q.1 • (βf q.2 • w))
        {q : ℝ × ℝ | q.2 ∈ W} := by
      have hext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I c) (chartAt H c).source :=
        contMDiffOn_extChartAt
      have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
          (fun q : ℝ × ℝ => extChartAt I c (ξ q.2)) {q : ℝ × ℝ | q.2 ∈ W} := by
        apply hext.comp (hξ.comp contMDiff_snd).contMDiffOn
        intro q hq; exact hWsub q.2 hq
      apply hcomp.add
      apply ContMDiffOn.smul (I := 𝓘(ℝ, ℝ))
      · exact (hη.comp contMDiff_fst).contMDiffOn
      · exact ((hβ.comp contMDiff_snd).contMDiffOn).smul
          (I := 𝓘(ℝ, ℝ)) contMDiffOn_const
    have hcompose : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        ((extChartAt I c).symm ∘
          (fun q : ℝ × ℝ => extChartAt I c (ξ q.2) + ηf q.1 • (βf q.2 • w)))
        {q : ℝ × ℝ | q.2 ∈ W} :=
      hsmooth_symm.comp hcurve (fun q hq => hmem q hq)
    apply hcompose.congr
    intro q hq; exact hH_in q.1 q.2 hq
  · refine ⟨{q : ℝ × ℝ | q.2 ∉ tsupport βf},
      (isClosed_tsupport βf).isOpen_compl.preimage continuous_snd,
      (fun hcontra => hp (hsupp hcontra)), ?_⟩
    have : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun q : ℝ × ℝ => ξ q.2)
        {q : ℝ × ℝ | q.2 ∉ tsupport βf} := (hξ.comp contMDiff_snd).contMDiffOn
    apply this.congr
    intro q hq; exact hH_out q.1 q.2 hq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
private lemma broken_piece_firstVariation
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (c : M) (w : E) {ξ : ℝ → M} {len : ℝ} (hlen : 0 < len)
    (hξsmooth : ContMDiff (𝓘(ℝ, ℝ)) I ∞ ξ)
    (hξgeo : IsGeodesicOn (I := I) g ξ (Set.Icc 0 len))
    (hξunit : ∀ t ∈ Set.Icc (0 : ℝ) len,
      g.inner (ξ t) (mfderiv (𝓘(ℝ, ℝ)) I ξ t (1 : ℝ)) (mfderiv (𝓘(ℝ, ℝ)) I ξ t (1 : ℝ)) = 1)
    (ηf βf : ℝ → ℝ)
    (hη_smooth : ContDiff ℝ ∞ ηf) (hη0 : ηf 0 = 0) (hη'0 : HasDerivAt ηf 1 0)
    (hβ_smooth : ContDiff ℝ ∞ βf)
    (W : Set ℝ) (hWopen : IsOpen W) (hWsub : ∀ t ∈ W, ξ t ∈ (chartAt H c).source)
    (hsupp : tsupport βf ⊆ W)
    (hmem : ∀ s t, ξ t ∈ (chartAt H c).source →
        extChartAt I c (ξ t) + ηf s • (βf t • w) ∈ (extChartAt I c).target)
    (Fξ : ℝ → ℝ → M)
    (hF_def : ∀ s t, t ∈ W → Fξ s t = (extChartAt I c).symm
        (extChartAt I c (ξ t) + ηf s • (βf t • w)))
    (hF_out : ∀ s t, t ∉ tsupport βf → Fξ s t = ξ t) :
    HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => Fξ s t) 0 len)
        (g.inner (ξ len)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (ξ len) (βf len • w))
            (mfderiv (𝓘(ℝ, ℝ)) I ξ len (1 : ℝ))
          - g.inner (ξ 0)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (ξ 0) (βf 0 • w))
            (mfderiv (𝓘(ℝ, ℝ)) I ξ 0 (1 : ℝ))) 0
      ∧ arcLength (I := I) g (fun t : ℝ => ξ t) 0 len = len
      ∧ (∀ s : ℝ, riemannianEDist I (Fξ s 0) (Fξ s len)
          ≤ ENNReal.ofReal (arcLength (I := I) g (fun t : ℝ => Fξ s t) 0 len)) := by
  classical
  have hηM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ηf := by rw [contMDiff_iff_contDiff]; exact hη_smooth
  have hβM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ βf := by rw [contMDiff_iff_contDiff]; exact hβ_smooth
  have hsmooth : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) Fξ :=
    isSmoothVariation_of_chartGlue (I := I) c ξ βf ηf w hξsmooth hβM hηM W hWopen hWsub hsupp
      (fun p hp => hmem p.1 p.2 (hWsub p.2 hp)) Fξ hF_def hF_out
  have hF0 : ∀ t, Fξ 0 t = ξ t := by
    intro t
    by_cases ht : t ∈ tsupport βf
    · have hsrc : ξ t ∈ (extChartAt I c).source := by
        rw [extChartAt_source]; exact hWsub t (hsupp ht)
      rw [hF_def 0 t (hsupp ht), hη0, zero_smul, add_zero,
        PartialEquiv.left_inv _ hsrc]
    · exact hF_out 0 t ht
  have hV : ∀ t, ((mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => Fξ u t) 0 (1 : ℝ)) : E)
      = (trivializationAt E (TangentSpace I) c).symmL ℝ (ξ t) (βf t • w) := by
    intro t
    by_cases ht : t ∈ tsupport βf
    · have htW : t ∈ W := hsupp ht
      have hsrc : ξ t ∈ (chartAt H c).source := hWsub t htW
      have hsrc' : (extChartAt I c).symm (extChartAt I c (ξ t)) = ξ t := by
        apply PartialEquiv.left_inv; rw [extChartAt_source]; exact hsrc
      have heqfun : (fun u : ℝ => Fξ u t)
          = (fun u : ℝ => (extChartAt I c).symm (extChartAt I c (ξ t) + ηf u • (βf t • w))) := by
        funext u; exact hF_def u t htW
      rw [heqfun]
      have hbase : (extChartAt I c).symm (extChartAt I c (ξ t)) ∈ (chartAt H c).source := by
        rw [hsrc']; exact hsrc
      have hcsv := chartSlice_mfderiv_value (I := I) c (extChartAt I c (ξ t)) (βf t • w) ηf
        hη_smooth hη0 hη'0 (fun u => hmem u t hsrc) hbase
      rw [hsrc'] at hcsv
      exact hcsv
    · have hβ0 : βf t = 0 := image_eq_zero_of_notMem_tsupport ht
      have heqfun : (fun u : ℝ => Fξ u t) = (fun _ : ℝ => ξ t) := by
        funext u; exact hF_out u t ht
      rw [hβ0, zero_smul, map_zero, heqfun]
      rw [mfderiv_const]
      rfl
  have hFcentral : ∀ t, (fun u : ℝ => Fξ 0 u) t = ξ t := hF0
  have hUnit : ∀ t ∈ Set.Icc (0 : ℝ) len,
      g.inner (Fξ 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => Fξ 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => Fξ 0 u) t (1 : ℝ)) = 1 := by
    intro t ht
    have hslice_eq : (fun u : ℝ => Fξ 0 u) = ξ := funext hF0
    rw [hslice_eq, hF0 t]
    exact hξunit t ht
  have hfv := Comparison.Variation.FirstVariation.first_variation_of_arcLength_free_endpoints (I := I) g Fξ len hsmooth hlen hUnit
  have hslice_eq : (fun v : ℝ => Fξ 0 v) = ξ := funext hF0
  have hcov0 : ∀ t ∈ Set.Icc (0 : ℝ) len,
      covDerivAlong (I := I) g ξ
          (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I ξ v (1 : ℝ)) t = 0 := by
    intro t ht
    exact (ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt (I := I) g ξ t hξsmooth).mpr
      (hξgeo.hasGeodesicEquationAt ht)
  have hintzero :
      (∫ t in (0 : ℝ)..len,
        g.inner (Fξ 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => Fξ u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => Fξ 0 v)
            (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => Fξ 0 w) v (1 : ℝ)) t)) = 0 := by
    rw [show (∫ t in (0 : ℝ)..len,
        g.inner (Fξ 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => Fξ u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => Fξ 0 v)
            (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => Fξ 0 w) v (1 : ℝ)) t))
        = ∫ _t in (0 : ℝ)..len, (0 : ℝ) from ?_, intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hlen.le] at ht
    simp only
    have hcov : covDerivAlong (I := I) g (fun v : ℝ => Fξ 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => Fξ 0 w) v (1 : ℝ)) t = 0 := by
      rw [hslice_eq]; exact hcov0 t ht
    rw [hcov, map_zero]
  have hbdry : HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => Fξ s t) 0 len)
        (g.inner (ξ len)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (ξ len) (βf len • w))
            (mfderiv (𝓘(ℝ, ℝ)) I ξ len (1 : ℝ))
          - g.inner (ξ 0)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (ξ 0) (βf 0 • w))
            (mfderiv (𝓘(ℝ, ℝ)) I ξ 0 (1 : ℝ))) 0 := by
    convert hfv using 1
    rw [hintzero, sub_zero, hF0 len, hF0 0, hslice_eq]
    congr 1
    · congr 2
      exact (hV len).symm
    · congr 2
      exact (hV 0).symm
  refine ⟨hbdry, ?_, ?_⟩
  · rw [arcLength]
    have hcongr : (∫ t in (0 : ℝ)..len,
        Real.sqrt (g.inner (ξ t)
          (mfderiv (𝓘(ℝ, ℝ)) I ξ t (1 : ℝ)) (mfderiv (𝓘(ℝ, ℝ)) I ξ t (1 : ℝ))))
        = ∫ _t in (0 : ℝ)..len, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hlen.le] at ht
      simp only
      rw [hξunit t ht, Real.sqrt_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  · intro s
    have hslice_smooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun t : ℝ => Fξ s t) := by
      have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
          (fun t : ℝ => (s, t)) := contMDiff_const.prodMk contMDiff_id
      exact (hsmooth : ContMDiff _ _ _ _).comp hincl
    have hvelTM : Continuous (fun t : ℝ => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Fξ s t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ))) := by
      have := ParallelTransport.Derivative.continuous_tangentMap_unitLift (I := I) (M := M)
        (γ := fun t : ℝ => Fξ s t)
        (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) hslice_smooth
      simpa only [tangentMap] using this
    have hspeed_cont : ContinuousOn (fun t : ℝ => Real.sqrt
        (g.inner (Fξ s t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ)))) (Set.Icc 0 len) :=
      Real.continuous_sqrt.comp_continuousOn
        (Comparison.Variation.SecondVariation.continuousOn_g_inner_along_curve (I := I) g
          hvelTM.continuousOn hvelTM.continuousOn)
    set Fspeed : ℝ → ℝ := fun t : ℝ => Real.sqrt
      (g.inner (Fξ s t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ))) with hFspeed_def
    have hFspeed_nn : ∀ t, 0 ≤ Fspeed t := fun t => Real.sqrt_nonneg _
    have hFspeed_int : MeasureTheory.IntegrableOn Fspeed (Set.Icc 0 len) MeasureTheory.volume :=
      hspeed_cont.integrableOn_compact isCompact_Icc
    have hpath_eq : pathELength I (fun t : ℝ => Fξ s t) 0 len
        = ENNReal.ofReal (arcLength (I := I) g (fun t : ℝ => Fξ s t) 0 len) := by
      have harc_eq : arcLength (I := I) g (fun t : ℝ => Fξ s t) 0 len
          = ∫ t in Set.Icc 0 len, Fspeed t := by
        rw [arcLength, intervalIntegral.integral_of_le hlen.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, harc_eq,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFspeed_int
          (MeasureTheory.ae_of_all _ hFspeed_nn)]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun t _ht => ?_)
      rw [hFspeed_def]
      exact hEnorm (Fξ s t) (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Fξ s t) t (1 : ℝ))
    rw [← hpath_eq]
    have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => Fξ s t) (Set.Icc 0 len) :=
      (hslice_smooth.contMDiffOn).of_le (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8))
    exact riemannianEDist_le_pathELength (I := I) (γ := fun t : ℝ => Fξ s t)
      (a := 0) (b := len) hC1 rfl rfl hlen.le

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
private lemma exists_broken_bump
    (c : M) {ξ : ℝ → M} {jt fe : ℝ} (hjtfe : jt ≠ fe) (hjtc : ξ jt = c)
    (hξsmooth : ContMDiff (𝓘(ℝ, ℝ)) I ∞ ξ) :
    ∃ (βf : ℝ → ℝ) (W : Set ℝ) (r : ℝ),
      0 < r ∧ IsOpen W ∧ (∀ t ∈ W, ξ t ∈ (chartAt H c).source) ∧ tsupport βf ⊆ W
      ∧ ContDiff ℝ ∞ βf ∧ βf jt = 1 ∧ βf fe = 0 ∧ (∀ t, βf t ∈ Set.Icc (0 : ℝ) 1)
      ∧ fe ∉ tsupport βf
      ∧ (∀ t ∈ tsupport βf, extChartAt I c (ξ t) ∈ (extChartAt I c).target)
      ∧ (∀ t ∈ tsupport βf, ∀ z : E,
          ‖z - extChartAt I c (ξ t)‖ < r → z ∈ (extChartAt I c).target) := by
  classical
  set U : Set M := (chartAt H c).source with hU
  have hUopen : IsOpen U := (chartAt H c).open_source
  have hjtU : ξ jt ∈ U := by rw [hjtc]; exact mem_chart_source H c
  set W₀ : Set ℝ := ξ ⁻¹' U with hW₀
  have hW₀open : IsOpen W₀ := hUopen.preimage hξsmooth.continuous
  have hjtW₀ : jt ∈ W₀ := hjtU
  set W : Set ℝ := W₀ ∩ {fe}ᶜ with hWdef
  have hWopen : IsOpen W := hW₀open.inter isOpen_compl_singleton
  have hjtW : jt ∈ W := ⟨hjtW₀, hjtfe⟩
  have hWnhds : W ∈ nhds jt := hWopen.mem_nhds hjtW
  obtain ⟨βf, hβtsupp, hβcompact, hβsmooth0, hβrange, hβjt⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (x := jt) hWnhds
  have hβsmooth : ContDiff ℝ ∞ βf := by
    have : ((⊤ : ℕ∞) : WithTop ℕ∞) = (∞ : WithTop ℕ∞) := rfl
    rwa [this] at hβsmooth0
  have hWsub : ∀ t ∈ W, ξ t ∈ (chartAt H c).source := fun t ht => ht.1
  have hβfe : βf fe = 0 := by
    by_contra hne
    have : fe ∈ tsupport βf := subset_tsupport _ (by simpa [Function.mem_support] using hne)
    have : fe ∈ W := hβtsupp this
    exact this.2 rfl
  have hβIcc : ∀ t, βf t ∈ Set.Icc (0 : ℝ) 1 := fun t => hβrange ⟨t, rfl⟩
  have hξimage_compact : IsCompact (ξ '' tsupport βf) := hβcompact.image hξsmooth.continuous
  have hξimage_sub : ξ '' tsupport βf ⊆ (extChartAt I c).source := by
    rintro x ⟨t, ht, rfl⟩; rw [extChartAt_source]; exact hWsub t (hβtsupp ht)
  have hcompact_image : IsCompact (extChartAt I c '' (ξ '' tsupport βf)) :=
    hξimage_compact.image_of_continuousOn ((continuousOn_extChartAt c).mono hξimage_sub)
  have hsub_target : extChartAt I c '' (ξ '' tsupport βf) ⊆ (extChartAt I c).target := by
    rintro y ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    apply (extChartAt I c).map_source
    rw [extChartAt_source]; exact hWsub t (hβtsupp ht)
  have htarget_open : IsOpen (extChartAt I c).target := isOpen_extChartAt_target c
  obtain ⟨r, hr_pos, hr_thick⟩ :=
    hcompact_image.exists_thickening_subset_open htarget_open hsub_target
  refine ⟨βf, W, r, hr_pos, hWopen, hWsub, hβtsupp, hβsmooth, hβjt, hβfe, hβIcc, ?_, ?_, ?_⟩
  · intro hc; exact (hβtsupp hc).2 rfl
  · intro t ht
    apply (extChartAt I c).map_source
    rw [extChartAt_source]; exact hWsub t (hβtsupp ht)
  · intro t ht z hz
    apply hr_thick
    rw [Metric.mem_thickening_iff]
    refine ⟨extChartAt I c (ξ t), ⟨ξ t, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact hz

private lemma broken_minimizer_ofReal_length_bound
    {d d₁ d₂ : ENNReal} {L a b : ℝ}
    (hmin : d = ENNReal.ofReal L) (htri : d ≤ d₁ + d₂)
    (hd₁ : d₁ ≤ ENNReal.ofReal a) (hd₂ : d₂ ≤ ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : L ≤ a + b := by
  have hchain : ENNReal.ofReal L ≤ ENNReal.ofReal (a + b) := by
    rw [← hmin, ENNReal.ofReal_add ha hb]
    exact htri.trans (add_le_add hd₁ hd₂)
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp hchain

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
omit [IsManifold I ∞ M] in
private lemma chartGlue_eq_of_notMem_tsupport
    (c : M) (ξ : ℝ → M) (ηf βf : ℝ → ℝ) (w : E) (W : Set ℝ)
    (hWsub : ∀ t ∈ W, ξ t ∈ (chartAt H c).source) (Fξ : ℝ → ℝ → M)
    (hF_in : ∀ s t, t ∈ W → Fξ s t =
      (extChartAt I c).symm (extChartAt I c (ξ t) + ηf s • (βf t • w)))
    (hF_else : ∀ s t, t ∉ W → Fξ s t = ξ t)
    (s t : ℝ) (ht : t ∉ tsupport βf) : Fξ s t = ξ t := by
  have hβ0 : βf t = 0 := image_eq_zero_of_notMem_tsupport ht
  by_cases htW : t ∈ W
  · rw [hF_in s t htW, hβ0, zero_smul, smul_zero, add_zero]
    apply PartialEquiv.left_inv
    rw [extChartAt_source]
    exact hWsub t htW
  · exact hF_else s t htW

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
theorem broken_minimizer_velocity_match
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ σ : ℝ → M} {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (hγgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 ℓ₁))
    (hσgeo : IsGeodesicOn (I := I) g σ (Set.Icc 0 ℓ₂))
    (hγsmooth : ContMDiff (𝓘(ℝ, ℝ)) I ∞ γ)
    (hσsmooth : ContMDiff (𝓘(ℝ, ℝ)) I ∞ σ)
    (hγunit : ∀ t ∈ Set.Icc (0 : ℝ) ℓ₁,
      g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1)
    (hσunit : ∀ t ∈ Set.Icc (0 : ℝ) ℓ₂,
      g.inner (σ t) (mfderiv (𝓘(ℝ, ℝ)) I σ t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I σ t (1 : ℝ)) = 1)
    (hjunc : γ ℓ₁ = σ 0)
    (hmin : riemannianEDist I (γ 0) (σ ℓ₂) = ENNReal.ofReal (ℓ₁ + ℓ₂)) :
    mfderiv (𝓘(ℝ, ℝ)) I γ ℓ₁ (1 : ℝ) = mfderiv (𝓘(ℝ, ℝ)) I σ 0 (1 : ℝ) := by
  classical
  set c : M := γ ℓ₁ with hc_def
  set Tminus : E := (mfderiv (𝓘(ℝ, ℝ)) I γ ℓ₁ (1 : ℝ) : E) with hTminus_def
  set Tplus : E := (mfderiv (𝓘(ℝ, ℝ)) I σ 0 (1 : ℝ) : E) with hTplus_def
  set δ : E := Tplus - Tminus with hδ_def
  have hjump : g.inner c δ δ = 0 := by
    set w : E := (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ c δ with hw_def
    have hsymmLw : (trivializationAt E (TangentSpace I) c).symmL ℝ c w = δ :=
      (trivializationAt E (TangentSpace I) c).symmL_continuousLinearMapAt
        (FiberBundle.mem_baseSet_trivializationAt' c) δ
    have hσ0c : σ 0 = c := hjunc.symm
    obtain ⟨βγ, Wγ, rγ, hrγ, hWγopen, hWγsub, hβγsupport, hβγsmooth, hβγjt, hβγfe,
        hβγIcc, hβγfenot, hβγtarget, hβγmargin⟩ :=
      exists_broken_bump (I := I) c (ξ := γ) (jt := ℓ₁) (fe := 0)
        (ne_of_gt hℓ₁) hc_def.symm hγsmooth
    obtain ⟨βσ, Wσ, rσ, hrσ, hWσopen, hWσsub, hβσsupport, hβσsmooth, hβσjt, hβσfe,
        hβσIcc, hβσfenot, hβσtarget, hβσmargin⟩ :=
      exists_broken_bump (I := I) c (ξ := σ) (jt := 0) (fe := ℓ₂)
        (ne_of_lt hℓ₂) hσ0c hσsmooth
    set ρ : ℝ := min (rγ / (‖w‖ + 1)) (rσ / (‖w‖ + 1)) with hρ_def
    have hwpos : 0 < ‖w‖ + 1 :=
      add_pos_of_nonneg_of_pos (norm_nonneg w) zero_lt_one
    have hρ_pos : 0 < ρ := lt_min (div_pos hrγ hwpos) (div_pos hrσ hwpos)
    have hρrγ : ρ * ‖w‖ < rγ := by
      have h1 : ρ ≤ rγ / (‖w‖ + 1) := min_le_left _ _
      calc ρ * ‖w‖ ≤ (rγ / (‖w‖ + 1)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < rγ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hwpos, mul_add, mul_one]
            exact lt_add_of_pos_right _ hrγ
    have hρrσ : ρ * ‖w‖ < rσ := by
      have h1 : ρ ≤ rσ / (‖w‖ + 1) := min_le_right _ _
      calc ρ * ‖w‖ ≤ (rσ / (‖w‖ + 1)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < rσ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hwpos, mul_add, mul_one]
            exact lt_add_of_pos_right _ hrσ
    set ηf : ℝ → ℝ := fun s : ℝ => ρ * Real.sin (s / ρ) with hηf_def
    have hη_smooth : ContDiff ℝ ∞ ηf :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ρ))
    have hη0 : ηf 0 = 0 := by
      simp only [hηf_def, zero_div, Real.sin_zero, mul_zero]
    have hη'0 : HasDerivAt ηf 1 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s / ρ) (1 / ρ) 0 := by
        exact (hasDerivAt_id (0 : ℝ)).div_const ρ
      have h2 : HasDerivAt Real.sin (Real.cos (0 / ρ)) (0 / ρ) := Real.hasDerivAt_sin _
      have h4 := ((h2.comp 0 h1).const_mul ρ)
      simp only [Real.cos_zero, zero_div, one_mul] at h4
      have hρinv : ρ * (1 / ρ) = 1 := by
        rw [one_div, mul_inv_cancel₀ hρ_pos.ne']
      rw [hρinv] at h4
      simpa only [hηf_def, Function.comp_apply] using h4
    have hηbd : ∀ s, |ηf s| ≤ ρ := by
      intro s
      rw [hηf_def, abs_mul, abs_of_pos hρ_pos]
      calc ρ * |Real.sin (s / ρ)| ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρ_pos.le
        _ = ρ := mul_one ρ
    have hpert_bd : ∀ (βf : ℝ → ℝ) (s t : ℝ), (∀ t, βf t ∈ Set.Icc (0 : ℝ) 1) →
        ‖ηf s • (βf t • w)‖ ≤ ρ * ‖w‖ := by
      intro βf s t hβIcc
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |ηf s| ≤ ρ := hηbd s
      have h2 : |βf t| ≤ 1 := by
        rw [abs_of_nonneg (hβIcc t).1]; exact (hβIcc t).2
      calc |ηf s| * (|βf t| * ‖w‖) ≤ ρ * (1 * ‖w‖) := by
            apply mul_le_mul h1 _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hρ_pos.le
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ρ * ‖w‖ := by rw [one_mul]
    have hmemγ : ∀ s t, γ t ∈ (chartAt H c).source →
        extChartAt I c (γ t) + ηf s • (βγ t • w) ∈ (extChartAt I c).target := by
      intro s t hsrc
      by_cases ht : t ∈ tsupport βγ
      · apply hβγmargin t ht
        rw [add_sub_cancel_left]
        calc ‖ηf s • (βγ t • w)‖ ≤ ρ * ‖w‖ := hpert_bd βγ s t hβγIcc
          _ < rγ := hρrγ
      · have hβ0 : βγ t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [hβ0, zero_smul, smul_zero, add_zero]
        apply (extChartAt I c).map_source
        rw [extChartAt_source]; exact hsrc
    have hmemσ : ∀ s t, σ t ∈ (chartAt H c).source →
        extChartAt I c (σ t) + ηf s • (βσ t • w) ∈ (extChartAt I c).target := by
      intro s t hsrc
      by_cases ht : t ∈ tsupport βσ
      · apply hβσmargin t ht
        rw [add_sub_cancel_left]
        calc ‖ηf s • (βσ t • w)‖ ≤ ρ * ‖w‖ := hpert_bd βσ s t hβσIcc
          _ < rσ := hρrσ
      · have hβ0 : βσ t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [hβ0, zero_smul, smul_zero, add_zero]
        apply (extChartAt I c).map_source
        rw [extChartAt_source]; exact hsrc
    set Fγ : ℝ → ℝ → M := fun s t =>
      if t ∈ Wγ then (extChartAt I c).symm (extChartAt I c (γ t) + ηf s • (βγ t • w)) else γ t
      with hFγ_def
    set Fσ : ℝ → ℝ → M := fun s t =>
      if t ∈ Wσ then (extChartAt I c).symm (extChartAt I c (σ t) + ηf s • (βσ t • w)) else σ t
      with hFσ_def
    have hFγ_in : ∀ s t, t ∈ Wγ → Fγ s t
        = (extChartAt I c).symm (extChartAt I c (γ t) + ηf s • (βγ t • w)) := by
      intro s t ht; simp only [hFγ_def]; exact ite_eq_left ht
    have hFγ_out : ∀ s t, t ∉ tsupport βγ → Fγ s t = γ t := by
      intro s t ht
      exact chartGlue_eq_of_notMem_tsupport (I := I) c γ ηf βγ w Wγ hWγsub
        Fγ hFγ_in (fun s t htW => ite_eq_right htW) s t ht
    have hFσ_in : ∀ s t, t ∈ Wσ → Fσ s t
        = (extChartAt I c).symm (extChartAt I c (σ t) + ηf s • (βσ t • w)) := by
      intro s t ht; simp only [hFσ_def]; exact ite_eq_left ht
    have hFσ_out : ∀ s t, t ∉ tsupport βσ → Fσ s t = σ t := by
      intro s t ht
      exact chartGlue_eq_of_notMem_tsupport (I := I) c σ ηf βσ w Wσ hWσsub
        Fσ hFσ_in (fun s t htW => ite_eq_right htW) s t ht
    obtain ⟨hbdryγ, harcγ, hedistγ⟩ :=
      broken_piece_firstVariation (I := I) g hEnorm c w hℓ₁ hγsmooth hγgeo hγunit
        ηf βγ hη_smooth hη0 hη'0 hβγsmooth Wγ hWγopen hWγsub hβγsupport
        (fun s t hsrc => hmemγ s t hsrc) Fγ hFγ_in hFγ_out
    obtain ⟨hbdryσ, harcσ, hedistσ⟩ :=
      broken_piece_firstVariation (I := I) g hEnorm c w hℓ₂ hσsmooth hσgeo hσunit
        ηf βσ hη_smooth hη0 hη'0 hβσsmooth Wσ hWσopen hWσsub hβσsupport
        (fun s t hsrc => hmemσ s t hsrc) Fσ hFσ_in hFσ_out
    have hsymm1 : (trivializationAt E (TangentSpace I) c).symmL ℝ c (βγ ℓ₁ • w) = δ := by
      rw [hβγjt, one_smul]; exact hsymmLw
    have hsymm0γ : (trivializationAt E (TangentSpace I) c).symmL ℝ (γ 0) (βγ 0 • w) = 0 := by
      rw [hβγfe, zero_smul, map_zero]
    have hsymm1σ : (trivializationAt E (TangentSpace I) c).symmL ℝ c (βσ 0 • w) = δ := by
      rw [hβσjt, one_smul]; exact hsymmLw
    have hsymm0σ : (trivializationAt E (TangentSpace I) c).symmL ℝ (σ ℓ₂) (βσ ℓ₂ • w) = 0 := by
      rw [hβσfe, zero_smul, map_zero]
    have hbdryγ' : HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => Fγ s t) 0 ℓ₁)
        (g.inner c δ Tminus) 0 := by
      have heq : g.inner (γ ℓ₁)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (γ ℓ₁) (βγ ℓ₁ • w))
            (mfderiv (𝓘(ℝ, ℝ)) I γ ℓ₁ (1 : ℝ))
          - g.inner (γ 0)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (γ 0) (βγ 0 • w))
            (mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ))
          = g.inner c δ Tminus := by
        rw [← hc_def, hsymm1, hsymm0γ, map_zero, zero_apply, sub_zero]
      rw [← heq]; exact hbdryγ
    have hbdryσ' : HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => Fσ s t) 0 ℓ₂)
        (- g.inner c δ Tplus) 0 := by
      have heq : g.inner (σ ℓ₂)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (σ ℓ₂) (βσ ℓ₂ • w))
            (mfderiv (𝓘(ℝ, ℝ)) I σ ℓ₂ (1 : ℝ))
          - g.inner (σ 0)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ (σ 0) (βσ 0 • w))
            (mfderiv (𝓘(ℝ, ℝ)) I σ 0 (1 : ℝ))
          = - g.inner c δ Tplus := by
        rw [hσ0c, hsymm1σ, hsymm0σ, map_zero, zero_apply, zero_sub]
        rfl
      rw [← heq]; exact hbdryσ
    set Lfun : ℝ → ℝ := fun s : ℝ =>
      arcLength (I := I) g (fun t : ℝ => Fγ s t) 0 ℓ₁
        + arcLength (I := I) g (fun t : ℝ => Fσ s t) 0 ℓ₂ with hLfun_def
    have hLderiv0 : HasDerivAt Lfun (g.inner c δ Tminus + - g.inner c δ Tplus) 0 :=
      hbdryγ'.add hbdryσ'
    have hLval : g.inner c δ Tminus + - g.inner c δ Tplus = - g.inner c δ δ := by
      have hbil : g.inner c δ Tminus - g.inner c δ Tplus = g.inner c δ (Tminus - Tplus) :=
        (ContinuousLinearMap.map_sub (g.inner c δ) Tminus Tplus).symm
      have hsub : Tminus - Tplus = -δ := by rw [hδ_def, neg_sub]
      rw [show g.inner c δ Tminus + - g.inner c δ Tplus
          = g.inner c δ Tminus - g.inner c δ Tplus from rfl, hbil, hsub]
      exact ContinuousLinearMap.map_neg _ _
    have hLderiv : HasDerivAt Lfun (- g.inner c δ δ) 0 := hLval ▸ hLderiv0
    have hFγ0 : ∀ t, Fγ 0 t = γ t := by
      intro t
      by_cases ht : t ∈ Wγ
      · rw [hFγ_in 0 t ht, hη0, zero_smul, add_zero]
        apply PartialEquiv.left_inv
        rw [extChartAt_source]; exact hWγsub t ht
      · exact hFγ_out 0 t (fun hc => ht (hβγsupport hc))
    have hFσ0 : ∀ t, Fσ 0 t = σ t := by
      intro t
      by_cases ht : t ∈ Wσ
      · rw [hFσ_in 0 t ht, hη0, zero_smul, add_zero]
        apply PartialEquiv.left_inv
        rw [extChartAt_source]; exact hWσsub t ht
      · exact hFσ_out 0 t (fun hc => ht (hβσsupport hc))
    have hL0 : Lfun 0 = ℓ₁ + ℓ₂ := by
      rw [hLfun_def]
      simp only
      rw [show (fun t : ℝ => Fγ 0 t) = γ from funext hFγ0,
        show (fun t : ℝ => Fσ 0 t) = σ from funext hFσ0]
      rw [harcγ, harcσ]
    have hFγfix : ∀ s, Fγ s 0 = γ 0 := fun s => hFγ_out s 0 hβγfenot
    have hFσfix : ∀ s, Fσ s ℓ₂ = σ ℓ₂ := fun s => hFσ_out s ℓ₂ hβσfenot
    have hjunction : ∀ s, Fγ s ℓ₁ = Fσ s 0 := by
      intro s
      have hℓ₁W : ℓ₁ ∈ Wγ := hβγsupport (subset_tsupport _ (by
        simp only [Function.mem_support, hβγjt]; exact one_ne_zero))
      have h0W : (0 : ℝ) ∈ Wσ := hβσsupport (subset_tsupport _ (by
        simp only [Function.mem_support, hβσjt]; exact one_ne_zero))
      rw [hFγ_in s ℓ₁ hℓ₁W, hFσ_in s 0 h0W, hβγjt, hβσjt, ← hc_def, hσ0c]
    have hLmin : ∀ s, ℓ₁ + ℓ₂ ≤ Lfun s := by
      intro s
      have htri : riemannianEDist I (γ 0) (σ ℓ₂)
          ≤ riemannianEDist I (γ 0) (Fγ s ℓ₁) + riemannianEDist I (Fγ s ℓ₁) (σ ℓ₂) :=
        riemannianEDist_triangle
      have hd1 : riemannianEDist I (γ 0) (Fγ s ℓ₁)
          ≤ ENNReal.ofReal (arcLength (I := I) g (fun t : ℝ => Fγ s t) 0 ℓ₁) := by
        have := hedistγ s
        rwa [hFγfix s] at this
      have hd2 : riemannianEDist I (Fγ s ℓ₁) (σ ℓ₂)
          ≤ ENNReal.ofReal (arcLength (I := I) g (fun t : ℝ => Fσ s t) 0 ℓ₂) := by
        have := hedistσ s
        rwa [← hjunction s, hFσfix s] at this
      have harc1_nn : 0 ≤ arcLength (I := I) g (fun t : ℝ => Fγ s t) 0 ℓ₁ := by
        rw [arcLength, intervalIntegral.integral_of_le hℓ₁.le]
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun t _ => Real.sqrt_nonneg _)
      have harc2_nn : 0 ≤ arcLength (I := I) g (fun t : ℝ => Fσ s t) 0 ℓ₂ := by
        rw [arcLength, intervalIntegral.integral_of_le hℓ₂.le]
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun t _ => Real.sqrt_nonneg _)
      exact broken_minimizer_ofReal_length_bound hmin htri hd1 hd2 harc1_nn harc2_nn
    have hisMin : IsMinOn Lfun Set.univ 0 := by
      intro s _
      rw [hL0]; exact hLmin s
    have hLocalMin : IsLocalMin Lfun 0 :=
      hisMin.isLocalMin (Filter.univ_mem)
    have hLderiv_zero : - g.inner c δ δ = 0 := hLocalMin.hasDerivAt_eq_zero hLderiv
    exact neg_eq_zero.mp hLderiv_zero
  have hδ0 : δ = 0 := by
    by_contra hδ_ne
    exact absurd hjump (ne_of_gt (g.pos c δ hδ_ne))
  have hTeq : Tplus = Tminus := sub_eq_zero.mp hδ0
  change (mfderiv (𝓘(ℝ, ℝ)) I γ ℓ₁ (1 : ℝ) : E) = (mfderiv (𝓘(ℝ, ℝ)) I σ 0 (1 : ℝ) : E)
  rw [← hTminus_def, ← hTplus_def]; exact hTeq.symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
private lemma hasGeodesicEquationAt_comp_add_const
    (g : SmoothRiemannianMetric I M) {η : ℝ → M} (T t : ℝ)
    (h : DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt
      (I := I) g η (t + T)) :
    DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt
      (I := I) g (fun s => η (s + T)) t := by
  obtain ⟨hcont, v, a, hv, hev, ha, hgeo⟩ := h
  have hshift :
      DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
        (I := I) (fun s => η (s + T)) t =
      fun s => DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
        (I := I) η (t + T) (s + T) := by funext s; rfl
  refine ⟨ContinuousAt.comp (f := fun s => s + T) hcont
    (continuous_add_const T).continuousAt, v, a, ?_, ?_, ?_, ?_⟩
  · rw [hshift]; exact hv.comp_add_const t T
  · rw [hshift]
    have hderiv : ∀ s,
        deriv (fun s => DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
            (I := I) η (t + T) (s + T)) s =
          deriv (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
            (I := I) η (t + T)) (s + T) := fun s =>
      deriv_comp_add_const
        (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve (I := I) η (t + T)) T s
    have hev' : ∀ᶠ s in nhds t, HasDerivAt
        (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve (I := I) η (t + T))
        (deriv (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
          (I := I) η (t + T)) (s + T)) (s + T) :=
      ((continuous_id.add continuous_const).continuousAt).eventually hev
    filter_upwards [hev'] with s hs
    rw [hderiv s]; exact hs.comp_add_const s T
  · rw [hshift]
    have hd2 : (fun s => deriv
        (fun s => DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
          (I := I) η (t + T) (s + T)) s) =
        fun s => deriv (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve
          (I := I) η (t + T)) (s + T) := by
      funext s
      exact deriv_comp_add_const
        (DifferentialGeometry.Geometry.Geodesic.Equation.chartLocalCurve (I := I) η (t + T)) T s
    rw [hd2]; exact ha.comp_add_const t T
  · exact hgeo

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicGeodesic_continuation
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (t₀ : ℝ) :
    (fun s => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u (s + t₀))
      = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t₀)
          (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t₀ (1 : ℝ)) := by
  classical
  set γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u with hγ_def
  set c : M := γ t₀ with hc_def
  set w₂ : TangentSpace I c := mfderiv 𝓘(ℝ, ℝ) I γ t₀ (1 : ℝ) with hw₂_def
  set η : ℝ → M := fun s => γ (s + t₀) with hη_def
  have hγ_geo : Geodesic.Equation.IsGeodesic (I := I) g γ :=
    Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hγ_cont : Continuous γ := Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p u
  have hη_geo : Geodesic.Equation.IsGeodesic (I := I) g η := by
    intro t
    have := hasGeodesicEquationAt_comp_add_const (I := I) g t₀ t (hγ_geo (t + t₀))
    exact this
  have hη_cont : Continuous η := hγ_cont.comp (by fun_prop)
  have hη0 : η 0 = c := by rw [hη_def]; simp only [zero_add]; rfl
  have hψ_geo : Geodesic.Equation.IsGeodesic (I := I) g
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂) :=
    Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm c w₂
  have hψ_cont : Continuous (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂) :=
    Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm c w₂
  have hψ0 : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂ 0 = c :=
    Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm c w₂
  have hfoot : η 0 = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂ 0 := by rw [hη0, hψ0]
  have hmdiff_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t₀ :=
    ((Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
      (Filter.univ_mem)).mdifferentiableAt (by norm_num)
  have hη_velocity : (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E) = (w₂ : E) := by
    have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t₀)
        (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
      apply hasMFDerivAt_iff_hasFDerivAt.mpr
      exact (hasFDerivAt_id (0 : ℝ)).add_const t₀
    have hγ_at : HasMFDerivAt 𝓘(ℝ, ℝ) I γ ((0 : ℝ) + t₀) (mfderiv 𝓘(ℝ, ℝ) I γ ((0 : ℝ) + t₀)) := by
      rw [zero_add]; exact hmdiff_γ.hasMFDerivAt
    have hη_mfderiv : mfderiv 𝓘(ℝ, ℝ) I η 0
        = (mfderiv 𝓘(ℝ, ℝ) I γ ((0 : ℝ) + t₀)).comp (ContinuousLinearMap.id ℝ ℝ) :=
      (hγ_at.comp 0 hshift).mfderiv
    have happ : mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I γ t₀ (1 : ℝ) := by
      have h1 : mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ)
          = (mfderiv 𝓘(ℝ, ℝ) I γ ((0 : ℝ) + t₀)) ((ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) := by
        rw [hη_mfderiv]; rfl
      rw [h1, ContinuousLinearMap.id_apply, zero_add]
    rw [happ]
  have hψ_velocity : (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂) 0 (1 : ℝ) : E)
      = (w₂ : E) :=
    Intrinsic.Geodesic.intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm c w₂
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E)
      = (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂) 0 (1 : ℝ) : E) := by
    rw [hη_velocity, hψ_velocity]
  exact Intrinsic.Geodesic.isGeodesic_eq_of_initial (I := I) g hη_geo hψ_geo hη_cont hψ_cont hfoot hvel

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem minExp_of_ne_top
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hfin : riemannianEDist I p q ≠ ⊤) :
    ∃ v : TangentSpace I p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v = q ∧
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal := by
  classical
  set r : ℝ := (riemannianEDist I p q).toReal with hr_def
  rcases eq_or_ne (riemannianEDist I p q) 0 with hpq0 | hpq_pos
  · have hpq : p = q := riemannianEDist_eq_zero_imp_eq (I := I) p q hpq0
    refine ⟨0, ?_, ?_⟩
    · have hexp0 : Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p 0 = p :=
        expMapIntrinsic_zero (I := I) g hEnorm p
      rw [hexp0, hpq]
    · have h0 : g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 0 := by simp
      rw [h0, Real.sqrt_zero, hr_def, hpq0, ENNReal.toReal_zero]
  · have hr_ne_top : riemannianEDist I p q ≠ ⊤ := hfin
    have hr_pos : 0 < r := by
      rw [hr_def]
      exact ENNReal.toReal_pos hpq_pos hr_ne_top
    have hpq_eq : riemannianEDist I p q = ENNReal.ofReal r := by
      rw [hr_def, ENNReal.ofReal_toReal hr_ne_top]
    obtain ⟨Rp, hRp_pos, hbase⟩ := exists_radial_intermediate_point (I := I) g hEnorm p q hr_pos hpq_eq
    set δ₀ : ℝ := min (Rp / 2) (r / 2) with hδ₀_def
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
    have hδ₀_Rp : δ₀ < Rp := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ₀_r : δ₀ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨yb, u, hu_unit, hyb_eq, hyb_dxy, hyb_dyq⟩ := hbase hδ₀_pos hδ₀_Rp hδ₀_r
    set γ : ℝ → M := fun t => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u) with hγ_def
    set A : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) r ∧
      (riemannianEDist I (γ t) q).toReal = r - t} with hA_def
    have hA_closed : IsClosed A := by
      rw [hA_def, hγ_def]
      exact propSet_closed_ne (I := I) g hEnorm p q u r hfin
    have hγ0 : γ 0 = p := by
      rw [hγ_def]; simp only [zero_smul]
      exact expMapIntrinsic_zero (I := I) g hEnorm p
    have h0A : (0 : ℝ) ∈ A := by
      rw [hA_def]
      refine ⟨⟨le_refl 0, hr_pos.le⟩, ?_⟩
      rw [hγ0, sub_zero, hr_def]
    have hγδ₀ : γ δ₀ = yb := by rw [hγ_def]; exact hyb_eq.symm
    have hδ₀A : δ₀ ∈ A := by
      rw [hA_def]
      refine ⟨⟨hδ₀_pos.le, hδ₀_r.le⟩, ?_⟩
      rw [hγδ₀, hyb_dyq, ENNReal.toReal_ofReal (by linarith)]
    have hA_ne : A.Nonempty := ⟨0, h0A⟩
    have hA_sub : A ⊆ Set.Icc (0 : ℝ) r := fun t ht => ht.1
    have hA_bdd : BddAbove A := ⟨r, fun t ht => (hA_sub ht).2⟩
    set t₀ : ℝ := sSup A with ht₀_def
    have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) r := hA_sub ht₀_mem
    have ht₀_nn : 0 ≤ t₀ := ht₀_Icc.1
    have initial_le_maxTime : t₀ ≤ r := ht₀_Icc.2
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ₀_pos (le_csSup hA_bdd hδ₀A)
    have ht₀_dist : (riemannianEDist I (γ t₀) q).toReal = r - t₀ := ht₀_mem.2
    set Γu : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u with hΓu_def
    have hγ_eq : γ = Γu := by
      funext t
      rw [hΓu_def]
      change Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (t • u) = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t
      rw [Intrinsic.Geodesic.expMapIntrinsic_def, Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u t]
    have hΓu_geo : Geodesic.Equation.IsGeodesic (I := I) g Γu :=
      Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
    have hΓu_cont : Continuous Γu := Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p u
    have hΓu_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ Γu := isGeodesic_contMDiff (I := I) g hΓu_geo hΓu_cont
    have hΓu_unit : ∀ t : ℝ,
        g.inner (Γu t) (mfderiv 𝓘(ℝ, ℝ) I Γu t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I Γu t (1 : ℝ)) = 1 := by
      intro t
      have hsp := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      rw [hu_unit] at hsp
      exact hsp
    have ht₀_eq_r : t₀ = r := by
      by_contra hne'
      have ht₀_lt : t₀ < r := lt_of_le_of_ne initial_le_maxTime hne'
      set c : M := Γu t₀ with hc_def
      set ρc : ℝ := r - t₀ with hρc_def
      have hρc_pos : 0 < ρc := by rw [hρc_def]; linarith
      have hcq_fin : riemannianEDist I c q ≠ ⊤ := by
        rw [hc_def, ← hγ_eq, hγ_def]
        exact radial_dist_ne_top (I := I) g hEnorm p q u hfin t₀
      have hcq_eq : riemannianEDist I c q = ENNReal.ofReal ρc := by
        rw [← ENNReal.ofReal_toReal hcq_fin]
        congr 1
        rw [hc_def, ← hγ_eq, hρc_def]; exact ht₀_dist
      have hpc_le : riemannianEDist I p c ≤ ENNReal.ofReal t₀ := by
        have hb := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u
          (s := 0) (t := t₀) ht₀_nn
        rw [Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p u, hu_unit, Real.sqrt_one, one_mul,
          sub_zero] at hb
        rw [hc_def, hΓu_def]; exact hb
      have hpc_ge : ENNReal.ofReal t₀ ≤ riemannianEDist I p c := by
        have htri : riemannianEDist I p q ≤ riemannianEDist I p c + riemannianEDist I c q :=
          riemannianEDist_triangle
        rw [hpq_eq, hcq_eq] at htri
        have hsplit : ENNReal.ofReal r = ENNReal.ofReal t₀ + ENNReal.ofReal ρc := by
          rw [← ENNReal.ofReal_add ht₀_nn hρc_pos.le]; congr 1; rw [hρc_def]; ring
        rw [hsplit] at htri
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri
      have hpc_eq : riemannianEDist I p c = ENNReal.ofReal t₀ := le_antisymm hpc_le hpc_ge
      obtain ⟨Rc, hRc_pos, hcjump⟩ := exists_radial_intermediate_point (I := I) g hEnorm c q hρc_pos hcq_eq
      set δ' : ℝ := min (Rc / 2) (ρc / 2) with hδ'_def
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
      have hδ'_Rc : δ' < Rc := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ'_ρc : δ' < ρc := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨y₁, w₂, hw₂_unit, hy₁_eq, hy₁_dcy, hy₁_dyq⟩ := hcjump hδ'_pos hδ'_Rc hδ'_ρc
      have hpy₁_le : riemannianEDist I p y₁ ≤ ENNReal.ofReal (t₀ + δ') := by
        have htri : riemannianEDist I p y₁ ≤ riemannianEDist I p c + riemannianEDist I c y₁ :=
          riemannianEDist_triangle
        rw [hpc_eq, hy₁_dcy, ← ENNReal.ofReal_add ht₀_nn hδ'_pos.le] at htri
        exact htri
      have hpy₁_ge : ENNReal.ofReal (t₀ + δ') ≤ riemannianEDist I p y₁ := by
        have htri : riemannianEDist I p q ≤ riemannianEDist I p y₁ + riemannianEDist I y₁ q :=
          riemannianEDist_triangle
        rw [hpq_eq, hy₁_dyq] at htri
        have hsplit : ENNReal.ofReal r
            = ENNReal.ofReal (t₀ + δ') + ENNReal.ofReal (ρc - δ') := by
          rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
          congr 1; rw [hρc_def]; ring
        rw [hsplit] at htri
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri
      have hpy₁_eq : riemannianEDist I p y₁ = ENNReal.ofReal (t₀ + δ') :=
        le_antisymm hpy₁_le hpy₁_ge
      set σ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm c w₂ with hσ_def
      have hσ_geo : Geodesic.Equation.IsGeodesic (I := I) g σ :=
        Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm c w₂
      have hσ_cont : Continuous σ := Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm c w₂
      have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := isGeodesic_contMDiff (I := I) g hσ_geo hσ_cont
      have hσ0 : σ 0 = c := Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm c w₂
      have hσ_unit : ∀ t : ℝ,
          g.inner (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I σ t (1 : ℝ)) = 1 := by
        intro t
        have hsp := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm c w₂ t
        rw [hw₂_unit] at hsp
        exact hsp
      have hy₁_σ : y₁ = σ δ' := by
        rw [hy₁_eq, hσ_def, Intrinsic.Geodesic.expMapIntrinsic_def, Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm c w₂ δ']
      have hjunc : Γu t₀ = σ 0 := by rw [hσ0, hc_def]
      have hΓu0 : Γu 0 = p := Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p u
      have hmin : riemannianEDist I (Γu 0) (σ δ') = ENNReal.ofReal (t₀ + δ') := by
        rw [hΓu0, ← hy₁_σ]; exact hpy₁_eq
      have hvmatch : mfderiv 𝓘(ℝ, ℝ) I Γu t₀ (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ) :=
        broken_minimizer_velocity_match (I := I) g hEnorm ht₀_pos hδ'_pos
          (hΓu_geo.isGeodesicOn (Set.Icc 0 t₀)) (hσ_geo.isGeodesicOn (Set.Icc 0 δ'))
          hΓu_smooth hσ_smooth (fun t _ => hΓu_unit t) (fun t _ => hσ_unit t) hjunc hmin
      have hσ_velocity : mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ) = w₂ := by
        have : (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ) : E) = (w₂ : E) :=
          Intrinsic.Geodesic.intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm c w₂
        exact this
      have hvel_w₂ : mfderiv 𝓘(ℝ, ℝ) I Γu t₀ (1 : ℝ) = w₂ := by rw [hvmatch, hσ_velocity]
      have hcont' : (fun s => Γu (s + t₀)) = σ := by
        have hcont := intrinsicGeodesic_continuation (I := I) g hEnorm p u t₀
        rw [hvel_w₂] at hcont
        rw [hσ_def]; exact hcont
      have hΓu_t₀δ' : Γu (t₀ + δ') = y₁ := by
        have h1 : Γu (δ' + t₀) = σ δ' := congrFun hcont' δ'
        rw [add_comm] at h1
        rw [h1, ← hy₁_σ]
      have hmem_new : t₀ + δ' ∈ A := by
        rw [hA_def]
        refine ⟨⟨by linarith, by rw [hρc_def] at hδ'_ρc; linarith⟩, ?_⟩
        rw [show γ (t₀ + δ') = y₁ by rw [hγ_eq]; exact hΓu_t₀δ', hy₁_dyq,
          ENNReal.toReal_ofReal (by linarith)]
        rw [hρc_def]; ring
      have hle_sup : t₀ + δ' ≤ t₀ := le_csSup hA_bdd hmem_new
      linarith
    have hr_dist : (riemannianEDist I (γ r) q).toReal = 0 := by
      have hd := ht₀_dist; rw [ht₀_eq_r] at hd; rw [hd, sub_self]
    have hr_dist0 : riemannianEDist I (γ r) q = 0 := by
      have hne_top : riemannianEDist I (γ r) q ≠ ⊤ := by
        rw [hγ_def]
        exact radial_dist_ne_top (I := I) g hEnorm p q u hfin r
      exact ((ENNReal.toReal_eq_zero_iff _).mp hr_dist).resolve_right hne_top
    have hγr_eq_q : γ r = q := riemannianEDist_eq_zero_imp_eq (I := I) (γ r) q hr_dist0
    refine ⟨r • u, ?_, ?_⟩
    · rw [hγ_def] at hγr_eq_q; exact hγr_eq_q
    · rw [sqrt_gInner_smul_self (I := I) g p hr_pos.le u, hu_unit, Real.sqrt_one, mul_one]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_minimizing_geodesic_of_finite_distance
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hfin : riemannianEDist I p q ≠ ⊤) :
    ∃ (γ : ℝ → M) (c : ℝ), 0 ≤ c ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ = ENNReal.ofReal c) ∧
      (∀ l r : ℝ, l ≤ r → pathELength I γ l r = ENNReal.ofReal (c * (r - l))) ∧
      (∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
        riemannianEDist I (γ l) (γ r) = ENNReal.ofReal (c * (r - l))) := by
  obtain ⟨v, hv_exp, hv_speed⟩ := minExp_of_ne_top (I := I) g hEnorm p q hfin
  let γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v
  let c : ℝ := Real.sqrt (g.inner p v v)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm p v
  have hγ0 : γ 0 = p := Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hγ1 : γ 1 = q := hv_exp
  have hspeed (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ = ENNReal.ofReal c := by
    have hsq : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = g.inner p v v :=
      intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t
    calc ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ
        = ENNReal.ofReal (Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))) := hEnorm _ _
      _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by rw [hsq]
      _ = ENNReal.ofReal c := rfl
  have hlen (l r : ℝ) (hlr : l ≤ r) :
      pathELength I γ l r = ENNReal.ofReal (c * (r - l)) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hcongr : ∫⁻ t in Set.Icc l r, ‖(mfderiv% γ t) 1‖ₑ =
        ∫⁻ _ in Set.Icc l r, ENNReal.ofReal c := by
      apply MeasureTheory.lintegral_congr
      intro t
      exact hspeed t
    rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc]
  have hdist_le (l r : ℝ) (hlr : l ≤ r) :
      riemannianEDist I (γ l) (γ r) ≤ ENNReal.ofReal (c * (r - l)) :=
    intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hlr
  have hfinite (l r : ℝ) (hlr : l ≤ r) : riemannianEDist I (γ l) (γ r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdist_le l r hlr)
  have hdist_le_real (l r : ℝ) (hlr : l ≤ r) :
      (riemannianEDist I (γ l) (γ r)).toReal ≤ c * (r - l) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist_le l r hlr)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hlr))] using h
  have htri (a b d : M) (hab : riemannianEDist I a b ≠ ⊤) (hbd : riemannianEDist I b d ≠ ⊤) :
      (riemannianEDist I a d).toReal ≤
        (riemannianEDist I a b).toReal + (riemannianEDist I b d).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab, hbd⟩)
      (riemannianEDist_triangle (I := I) (x := a) (y := b) (z := d))
    rw [ENNReal.toReal_add hab hbd] at h
    exact h
  have h01 : (riemannianEDist I (γ 0) (γ 1)).toReal = c := by
    rw [hγ0, hγ1]
    exact hv_speed.symm
  refine ⟨γ, c, hc, hγ, hγ0, hγ1, hspeed, hlen, ?_⟩
  intro l r hl hlr hr
  apply (ENNReal.toReal_eq_toReal_iff' (hfinite l r hlr) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hlr))]
  refine le_antisymm (hdist_le_real l r hlr) ?_
  have hA := htri (γ 0) (γ l) (γ r) (hfinite 0 l hl) (hfinite l r hlr)
  have hB := htri (γ 0) (γ r) (γ 1) (hfinite 0 r (hl.trans hlr)) (hfinite r 1 hr)
  rw [h01] at hB
  have ha := hdist_le_real 0 l hl
  have hb := hdist_le_real r 1 hr
  nlinarith

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem hopf_rinow_expMapIntrinsic_surjective_minimizing
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) :
    ∃ v : TangentSpace I p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v = q ∧
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal :=
  minExp_of_ne_top
    (I := I) g hEnorm p q (riemannianEDist_ne_top (I := I) p q)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_continuous_path_realizing_riemannianEDist
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) :
    ∃ γ : ℝ → M,
      Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
        pathELength I γ 0 1 = riemannianEDist I p q := by
  classical
  have hfin : riemannianEDist I p q ≠ ⊤ :=
    riemannianEDist_ne_top (I := I) p q
  obtain ⟨v, hv_exp, hv_speed⟩ :=
    minExp_of_ne_top (I := I) g hEnorm p q hfin
  let γ : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · change Continuous (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v)
    exact Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p v
  · exact Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p v
  · change Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 1 = q
    rw [← Intrinsic.Geodesic.expMapIntrinsic_def]
    exact hv_exp
  · change pathELength I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) 0 1 =
      riemannianEDist I p q
    have hc_eq : ENNReal.ofReal (Real.sqrt (g.inner p v v)) = riemannianEDist I p q := by
      rw [hv_speed]
      exact ENNReal.ofReal_toReal hfin
    have hpath_le : pathELength I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) 0 1 ≤
        ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
      let : MeasurableSpace M := borel M
      have : BorelSpace M := ⟨rfl⟩
      have hγ_C1 : ContMDiffOn 𝓘(ℝ,
        ℝ) I 1 (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) (Set.Icc (0 : ℝ) (1 : ℝ)) :=
        (Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v).mono (Set.subset_univ _)
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      have hc_nn : (0 : ℝ) ≤ Real.sqrt (g.inner p v v) := Real.sqrt_nonneg _
      have h_le :
          ∫⁻ τ in Set.Icc (0 : ℝ) (1 : ℝ), ‖mfderiv 𝓘(ℝ,
            ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) τ 1‖ₑ
            ≤ ∫⁻ _ in Set.Icc (0 : ℝ) (1 : ℝ), ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Icc (fun τ _ => ?_)
        exact intrinsicGeodesic_velocity_enorm_le (I := I) g hEnorm p v τ
      have h_const :
          (∫⁻ _ in Set.Icc (0 : ℝ) (1 : ℝ), ENNReal.ofReal (Real.sqrt (g.inner p v v)))
            = ENNReal.ofReal (Real.sqrt (g.inner p v v)) * MeasureTheory.volume (Set.Icc (0 : ℝ)
              (1 : ℝ)) :=
        MeasureTheory.setLIntegral_const (Set.Icc (0 : ℝ) (1 : ℝ)) (ENNReal.ofReal (Real.sqrt
          (g.inner p v v)))
      have h_vol : MeasureTheory.volume (Set.Icc (0 : ℝ) (1 : ℝ)) = ENNReal.ofReal (1 - 0) :=
        Real.volume_Icc
      have h_mul :
          ENNReal.ofReal (Real.sqrt (g.inner p v v)) * ENNReal.ofReal (1 - 0)
            = ENNReal.ofReal (Real.sqrt (g.inner p v v) * (1 - 0)) :=
        (ENNReal.ofReal_mul hc_nn).symm
      calc
        ∫⁻ τ in Set.Icc (0 : ℝ) (1 : ℝ), ‖mfderiv 𝓘(ℝ,
          ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) τ 1‖ₑ
            ≤ ∫⁻ _ in Set.Icc (0 : ℝ) (1 : ℝ), ENNReal.ofReal (Real.sqrt (g.inner p v v)) := h_le
        _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) * MeasureTheory.volume (Set.Icc (0 : ℝ)
          (1 : ℝ)) := h_const
        _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) * ENNReal.ofReal (1 - 0) := by rw [h_vol]
        _ = ENNReal.ofReal (Real.sqrt (g.inner p v v) * (1 - 0)) := h_mul
        _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by rw [sub_zero, mul_one]
    have hpath_ge : ENNReal.ofReal (Real.sqrt (g.inner p v v)) ≤
        pathELength I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) 0 1 := by
      have hγ0 : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 0 = p :=
        Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p v
      have hγ1 : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 1 = q := by
        rw [← Intrinsic.Geodesic.expMapIntrinsic_def]
        exact hv_exp
      have hγ_C1 : ContMDiffOn 𝓘(ℝ,
        ℝ) I 1 (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) (Set.Icc (0 : ℝ) (1 : ℝ)) :=
        (Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v).mono (Set.subset_univ _)
      have hdist_le := riemannianEDist_le_pathELength (I := I) (γ := Intrinsic.Geodesic.intrinsicGeodesic
        (I := I) g hEnorm p v)
        (a := (0 : ℝ)) (b := (1 : ℝ)) hγ_C1 hγ0 hγ1 zero_le_one
      rw [← hc_eq] at hdist_le
      exact hdist_le
    have hpath_eq : pathELength I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) 0 1 =
        ENNReal.ofReal (Real.sqrt (g.inner p v v)) :=
      le_antisymm hpath_le hpath_ge
    exact hpath_eq.trans hc_eq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_unit_speed_minimizing_geodesic_between_points
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) :
    ∃ (γ : ℝ → M) (L : ℝ),
      0 ≤ L ∧ γ 0 = p ∧ γ L = q ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 L) ∧
        IsGeodesicOn (I := I) g γ (Set.Icc 0 L) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) L,
          (g.inner (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1) ∧
        riemannianEDist I p q = ENNReal.ofReal L := by
  classical
  have hfin : riemannianEDist I p q ≠ ⊤ := riemannianEDist_ne_top (I := I) p q
  obtain ⟨v, hv_exp, hv_speed⟩ := minExp_of_ne_top (I := I) g hEnorm p q hfin
  set d : ℝ := (riemannianEDist I p q).toReal with hd_def
  have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
  by_cases hd0 : d = 0
  · have hxy : riemannianEDist I p q = 0 ∨ riemannianEDist I p q = ⊤ :=
      (ENNReal.toReal_eq_zero_iff (riemannianEDist I p q)).mp hd0
    have hd_eq : riemannianEDist I p q = 0 := hxy.resolve_right hfin
    have hpq : p = q := riemannianEDist_eq_zero_imp_eq (I := I) p q hd_eq
    let η : ℝ → M := fun _ => p
    refine ⟨η, 0, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact hpq
    · exact contMDiffOn_const
    · exact (isGeodesic_const g p).isGeodesicOn (Set.Icc (0 : ℝ) 0)
    · intro t ht
      exact (lt_asymm ht.1 ht.2).elim
    · rw [hd_eq, ENNReal.ofReal_zero]
  · have hL_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    let L : ℝ := d
    let w : TangentSpace I p := d⁻¹ • v
    let η : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w
    have hinner_v : g.inner p v v = d ^ 2 := by
      rw [← Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p v)]
      rw [hv_speed]
    have hinner_w : g.inner p w w = 1 := by
      dsimp [w]
      rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p d⁻¹ v, hinner_v]
      have hpow : (d⁻¹) ^ 2 * d ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd0, one_pow]
      exact hpow
    have hsmul : L • w = v := by
      dsimp [w]
      rw [smul_smul]
      have hmul : L * d⁻¹ = 1 := by
        dsimp [L]
        exact mul_inv_cancel₀ hd0
      rw [hmul, one_smul]
    have hη0_eq : η 0 = p :=
      Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p w
    have hηL_eq : η L = q := by
      change Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w L = q
      have hηL' : Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w L =
          Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (L • w) := by
        rw [Intrinsic.Geodesic.expMapIntrinsic_def]
        exact (Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p w L).symm
      rw [hηL', hsmul]
      exact hv_exp
    have hspeed : ∀ t, g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) I η t 1)
        (mfderiv 𝓘(ℝ, ℝ) I η t 1) = 1 := by
      intro t
      change g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w t)
          (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w) t 1)
          (mfderiv 𝓘(ℝ, ℝ) I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w) t 1) = 1
      exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p w t).trans hinner_w
    have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc (0 : ℝ) L) :=
      (Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p w).mono (Set.subset_univ _)
    have hgeod : IsGeodesicOn (I := I) g η (Set.Icc (0 : ℝ) L) :=
      (Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p w).isGeodesicOn
        (Set.Icc (0 : ℝ) L)
    have hdist_eq : riemannianEDist I p q = ENNReal.ofReal L := by
      dsimp [L]
      exact (ENNReal.ofReal_toReal hfin).symm
    refine ⟨η, L, le_of_lt hL_pos, hη0_eq, hηL_eq, hC1, hgeod, ?_, hdist_eq⟩
    · intro t ht
      exact hspeed t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne
    [ConnectedSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hpq : p ≠ q) :
    ∃ (gamma : Real → M) (L : Real),
      0 < L ∧ gamma 0 = p ∧ gamma L = q ∧
        ContMDiff 𝓘(Real, Real) I ∞ gamma ∧
        IsGeodesic (I := I) g gamma ∧
        (∀ t : Real,
          g.inner (gamma t)
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1) ∧
        (∀ eta : Real → M,
          ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
          eta 0 = gamma 0 → eta L = gamma L →
          arcLength (I := I) g gamma 0 L ≤
            arcLength (I := I) g eta 0 L) ∧
        riemannianEDist I p q = ENNReal.ofReal L := by
  classical
  have hfin : riemannianEDist I p q ≠ (∞ : ENNReal) :=
    riemannianEDist_ne_top (I := I) p q
  have hdist_ne : riemannianEDist I p q ≠ 0 := by
    intro hzero
    exact hpq (riemannianEDist_eq_zero_imp_eq (I := I) p q hzero)
  let L : Real := (riemannianEDist I p q).toReal
  have hL : 0 < L := ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hv_exp, hv_speed⟩ :=
    minExp_of_ne_top (I := I) g hEnorm p q hfin
  let w : TangentSpace I p := L⁻¹ • v
  let gamma : Real → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w
  have hv_inner : g.inner p v v = L ^ 2 := by
    rw [← Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p v), hv_speed]
  have hw_inner : g.inner p w w = 1 := by
    dsimp only [w]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p L⁻¹ v, hv_inner]
    rw [← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
  have hLw : L • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hgamma_zero : gamma 0 = p := by
    exact Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p w
  have hgamma_end : gamma L = q := by
    change Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p w L = q
    rw [← Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p w L,
      ← Intrinsic.Geodesic.expMapIntrinsic_def, hLw]
    exact hv_exp
  have hgamma_geo : IsGeodesic (I := I) g gamma :=
    Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p w
  have hgamma_cont : Continuous gamma :=
    Intrinsic.Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p w
  have hgamma_smooth : ContMDiff 𝓘(Real, Real) I ∞ gamma :=
    isGeodesic_contMDiff (I := I) g hgamma_geo hgamma_cont
  have hgamma_unit (t : Real) :
      g.inner (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1 := by
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p w t).trans hw_inner
  have hdist : riemannianEDist I p q = ENNReal.ofReal L := by
    exact (ENNReal.ofReal_toReal hfin).symm
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤
        arcLength (I := I) g eta 0 L := by
    intro eta heta heta_zero heta_end
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 L := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg hL.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed : riemannianEDist I (eta 0) (eta L) ≤
        ENNReal.ofReal (arcLength (I := I) g eta 0 L) :=
      riemannianEDist_le_arcLength (I := I) g hL.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hL_le : L ≤ arcLength (I := I) g eta 0 L := by
      rw [heta_zero, heta_end, hgamma_zero, hgamma_end, hdist,
        ENNReal.toReal_ofReal hL.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    have hgamma_length : arcLength (I := I) g gamma 0 L = L := by
      unfold arcLength
      calc
        (∫ t in (0 : Real)..L,
            Real.sqrt (g.inner (gamma t)
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)))) =
            ∫ _t in (0 : Real)..L, (1 : Real) := by
          apply intervalIntegral.integral_congr
          intro t _
          change Real.sqrt (g.inner (gamma t)
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) = 1
          rw [hgamma_unit t, Real.sqrt_one]
        _ = L := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hgamma_length]
    exact hL_le
  exact ⟨gamma, L, hL, hgamma_zero, hgamma_end, hgamma_smooth,
    hgamma_geo, hgamma_unit, hmin, hdist⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem hopf_rinow_expMapIntrinsic_surjective_of_complete_metric
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p q : M) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M :=
      (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
    letI : CompleteSpace M := hcomplete.complete
    let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
      fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    ∃ v : TangentSpace I p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v = q ∧
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) (M := M) g hEnorm p q

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem minExp_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p q : M) (hfin : riemannianEDistOf (I := I) g p q ≠ (⊤ : ENNReal)) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M :=
      (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
    letI : CompleteSpace M := hcomplete.complete
    let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
      fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    ∃ v : TangentSpace I p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v = q ∧
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hfin' : riemannianEDist I p q ≠ (⊤ : ENNReal) := by
    simpa only [riemannianEDistOf] using hfin
  exact minExp_of_ne_top (I := I) (M := M) g hEnorm p q hfin'




end DifferentialGeometry.Geometry.Exponential

namespace DifferentialGeometry.Geometry.Exponential

open DifferentialGeometry

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_constant_speed_path_of_compact {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M)
    (t t' : M) :
    ∃ (γ : ℝ → M) (L s : ℝ), 0 < L ∧ 0 ≤ s ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      γ 0 = t ∧ γ L = t' ∧
      (∀ r ∈ Ioo 0 L, g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r 1) (mfderiv 𝓘(ℝ, ℝ) I γ r 1) = s ^ 2) ∧
      s * L = (riemannianEDistOf g t t').toReal := by
  by_cases htt : t = t'
  · subst htt
    refine ⟨fun _ => t, 1, 0, one_pos, le_rfl, contMDiff_const, rfl, rfl, fun r _ => ?_, ?_⟩
    · rw [mfderiv_const]
      simp
    · simp [riemannianEDistOf_self]
  · let := inducedMetricSpace g
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian g
    have := hRM
    have := hcont
    have : CompleteSpace M := complete_of_compact
    obtain ⟨γ, L, hL, hγ0, hγL, hγsm, -, hunit, -, hdist⟩ :=
      DifferentialGeometry.Geometry.Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne
        g hEnorm t t' htt
    refine ⟨γ, L, 1, hL, zero_le_one, hγsm.of_le (by simp), hγ0, hγL,
      fun r _ => by rw [one_pow]; exact hunit r, ?_⟩
    change 1 * L = (riemannianEDist I t t').toReal
    rw [hdist, ENNReal.toReal_ofReal hL.le, one_mul]

end DifferentialGeometry.Geometry.Exponential

end
