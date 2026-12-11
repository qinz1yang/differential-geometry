module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.Smoothness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.Weights.Bump

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH uι

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Partition


open Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]

noncomputable def normalBump (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) : M → Real :=
  (normalChartAt (I := I) g p).source.indicator
    (fun q => f (normalChartAt (I := I) g p q))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source) :
    normalBump g p f q = f (normalChartAt (I := I) g p q) := by
  unfold normalBump
  exact indicator_of_mem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_of_notMem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∉ (normalChartAt (I := I) g p).source) :
    normalBump g p f q = 0 := by
  unfold normalBump
  exact indicator_of_notMem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_mem_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) (q : M) : normalBump g p f q ∈ Set.Icc (0 : Real) 1 := by
  by_cases hq : q ∈ (normalChartAt (I := I) g p).source
  · rw [normalBump_of_mem g p f hq]
    exact ⟨f.nonneg, f.le_one⟩
  · rw [normalBump_of_notMem g p f hq]
    exact ⟨le_rfl, zero_le_one⟩

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_one (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source)
    (hinner : normalChartAt (I := I) g p q ∈ Metric.closedBall (0 : E) f.rIn) :
    normalBump g p f q = 1 := by
  rw [normalBump_of_mem g p f hq]
  exact f.one_of_mem_closedBall hinner

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_tsupport (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    tsupport (normalBump g p f) ⊆
      (normalChartAt (I := I) g p).symm '' Metric.closedBall (0 : E) f.rOut := by
  let ψ := normalChartAt (I := I) g p
  have hball_target : Metric.closedBall (0 : E) f.rOut ⊆ ψ.target := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact ball_subset_normalChartAt_target (I := I) g p (hv.trans_lt hr)
  have hcompact : IsCompact (ψ.symm '' Metric.closedBall (0 : E) f.rOut) := by
    refine (isCompact_closedBall (0 : E) f.rOut).image_of_continuousOn ?_
    have hcont : ContinuousOn ψ.symm ψ.target := by
      simpa only [ψ] using
        (normalChartAt_symm_contMDiffOn (I := I) g p).continuousOn
    exact hcont.mono hball_target
  apply closure_minimal ?_ hcompact.isClosed
  intro q hq
  rw [Function.mem_support] at hq
  have hqsrc : q ∈ ψ.source := by
    by_contra hnot
    have hnot' : q ∉ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hnot
    exact hq (normalBump_of_notMem g p f hnot')
  have hfne : f (ψ q) ≠ 0 := by
    have hqsrc' : q ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hqsrc
    rw [normalBump_of_mem g p f hqsrc'] at hq
    simpa only [ψ] using hq
  have hvball : ψ q ∈ Metric.closedBall (0 : E) f.rOut := by
    have hv : ψ q ∈ Function.support f := by
      simpa only [Function.mem_support] using hfne
    rw [f.support_eq] at hv
    exact Metric.ball_subset_closedBall hv
  refine ⟨ψ q, hvball, ?_⟩
  exact ψ.toPartialEquiv.left_inv hqsrc

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_source (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    tsupport (normalBump g p f) ⊆ (normalChartAt (I := I) g p).source := by
  let ψ := normalChartAt (I := I) g p
  intro q hq
  obtain ⟨v, hv, rfl⟩ := normalBump_tsupport g p f hr hq
  apply ψ.map_target
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact ball_subset_normalChartAt_target (I := I) g p (hv.trans_lt hr)

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_contMDiff (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    ContMDiff I 𝓘(Real) ∞ (normalBump g p f) := by
  let ψ := normalChartAt (I := I) g p
  refine contMDiff_of_tsupport fun q hq => ?_
  have hqsrc : q ∈ ψ.source := normalBump_source g p f hr hq
  have heq : Set.EqOn (normalBump g p f) (fun y => f (ψ y)) ψ.source := by
    intro y hy
    have hy' : y ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hy
    simpa only [ψ] using normalBump_of_mem g p f hy'
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (heq.eventuallyEq_of_mem (ψ.open_source.mem_nhds hqsrc))
  obtain ⟨v, hv, hqv⟩ := normalBump_tsupport g p f hr hq
  have hvnorm : ‖v‖ < expMapC2Radius (I := I) g p := by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact hv.trans_lt hr
  have hvtgt : v ∈ ψ.target := by
    exact ball_subset_normalChartAt_target (I := I) g p hvnorm
  have hsymm : ψ.symm v =
      expMap (I := I) g p (show TangentSpace I p from v) := by
    simpa only [ψ] using normalChartAt_symm_apply (I := I) g p hvtgt
  have hqexp : q = expMap (I := I) g p (show TangentSpace I p from v) :=
    hqv.symm.trans hsymm
  have hchart := normal_chart_at_cont_mdiff_at_infty (I := I) g p hvnorm
  rw [← hqexp] at hchart
  exact f.contDiffAt.contMDiffAt.comp q hchart

noncomputable def quadNormal (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) : M → Real :=
  (normalChartAt (I := I) g p).source.indicator fun q =>
    f (g.inner p (normalChartAt (I := I) g p q)
      (normalChartAt (I := I) g p q))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source) :
    quadNormal g p f q =
      f (g.inner p (normalChartAt (I := I) g p q)
        (normalChartAt (I := I) g p q)) := by
  unfold quadNormal
  exact indicator_of_mem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_of_notMem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∉ (normalChartAt (I := I) g p).source) :
    quadNormal g p f q = 0 := by
  unfold quadNormal
  exact indicator_of_notMem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_mem_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) (q : M) :
    quadNormal g p f q ∈ Set.Icc (0 : Real) 1 := by
  by_cases hq : q ∈ (normalChartAt (I := I) g p).source
  · rw [quadNormal_of_mem g p f hq]
    exact ⟨f.nonneg, f.le_one⟩
  · rw [quadNormal_of_notMem g p f hq]
    exact ⟨le_rfl, zero_le_one⟩

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_one (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source)
    (hinner : g.inner p (normalChartAt (I := I) g p q)
      (normalChartAt (I := I) g p q) ∈ Metric.closedBall (0 : Real) f.rIn) :
    quadNormal g p f q = 1 := by
  rw [quadNormal_of_mem g p f hq]
  exact f.one_of_mem_closedBall hinner

theorem quadNormal_tsupport (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real))
    (hr : Real.sqrt f.rOut < metricCoerciveExpRadius (I := I) g p) :
    tsupport (quadNormal g p f) ⊆
      (normalChartAt (I := I) g p).symm ''
        {v : E | g.inner p v v ≤ f.rOut} := by
  let ψ := normalChartAt (I := I) g p
  let K : Set E := {v : E | g.inner p v v ≤ f.rOut}
  change tsupport (quadNormal g p f) ⊆ ψ.symm '' K
  have hquad : Continuous (fun v : E => g.inner p v v) :=
    (g.inner p).continuous.clm_apply continuous_id
  have hKclosed : IsClosed K := by
    exact isClosed_le hquad continuous_const
  have hnorm : ∀ v ∈ K, ‖v‖ < expMapC2Radius (I := I) g p := by
    intro v hv
    exact norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p
      ((Real.sqrt_le_sqrt hv).trans_lt hr)
  have hKtgt : K ⊆ ψ.target := by
    intro v hv
    exact ball_subset_normalChartAt_target (I := I) g p (hnorm v hv)
  have hKbounded : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨expMapC2Radius (I := I) g p, fun v hv => (hnorm v hv).le⟩
  have hKcompact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  have himage : IsCompact (ψ.symm '' K) := by
    refine hKcompact.image_of_continuousOn ?_
    have hcont : ContinuousOn ψ.symm ψ.target := by
      exact (normalChartAt_symm_contMDiffOn (I := I) g p).continuousOn
    exact hcont.mono hKtgt
  apply closure_minimal ?_ himage.isClosed
  intro q hq
  rw [Function.mem_support] at hq
  have hqsrc : q ∈ ψ.source := by
    by_contra hnot
    exact hq (quadNormal_of_notMem g p f hnot)
  have hfne : f (g.inner p (ψ q) (ψ q)) ≠ 0 := by
    rwa [quadNormal_of_mem g p f hqsrc] at hq
  have hvK : ψ q ∈ K := by
    have hv : g.inner p (ψ q) (ψ q) ∈ Function.support f := hfne
    rw [f.support_eq] at hv
    have hv' := Metric.ball_subset_closedBall hv
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hv'
    exact (le_abs_self _).trans hv'
  refine ⟨ψ q, hvK, ?_⟩
  exact ψ.toPartialEquiv.left_inv hqsrc

theorem quadNormal_contMDiff (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real))
    (hr : Real.sqrt f.rOut < metricCoerciveExpRadius (I := I) g p) :
    ContMDiff I (modelWithCornersSelf Real Real) ∞ (quadNormal g p f) := by
  let ψ := normalChartAt (I := I) g p
  refine contMDiff_of_tsupport fun q hq => ?_
  obtain ⟨v, hv, hqv⟩ := quadNormal_tsupport g p f hr hq
  have hsqrt : Real.sqrt (g.inner p v v) < metricCoerciveExpRadius (I := I) g p :=
    (Real.sqrt_le_sqrt hv).trans_lt hr
  have hvnorm : ‖v‖ < expMapC2Radius (I := I) g p :=
    norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hsqrt
  have hvtgt : v ∈ ψ.target := by
    simpa only [ψ] using ball_subset_normalChartAt_target (I := I) g p hvnorm
  have hqsrc : q ∈ ψ.source := by
    rw [← hqv]
    exact ψ.map_target hvtgt
  have heq : Set.EqOn (quadNormal g p f)
      (fun y => f (g.inner p (ψ y) (ψ y))) ψ.source := by
    intro y hy
    have hy' : y ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hy
    simpa only [ψ] using quadNormal_of_mem g p f hy'
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (heq.eventuallyEq_of_mem (ψ.open_source.mem_nhds hqsrc))
  have hsymm : ψ.symm v =
      expMap (I := I) g p (show TangentSpace I p from v) := by
    simpa only [ψ] using normalChartAt_symm_apply (I := I) g p hvtgt
  have hqexp : q = expMap (I := I) g p (show TangentSpace I p from v) :=
    hqv.symm.trans hsymm
  have hchart := normal_chart_at_cont_mdiff_at_infty (I := I) g p hvnorm
  rw [← hqexp] at hchart
  have hscalar : ContDiff Real ∞ (fun w : E => f (g.inner p w w)) :=
    f.contDiff.comp ((g.inner p).contDiff.clm_apply contDiff_id)
  exact hscalar.contDiffAt.contMDiffAt.comp q hchart

section NormalRaw

variable {ι : Type*} [DecidableEq ι]

noncomputable def normalRaw (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) (q : M) : Real :=
  if i = i0 then normalBump g (p i0) (f i0) q
  else (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
@[simp] theorem normalRaw_same (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 : ι) :
    normalRaw g p cut f i0 i0 = normalBump g (p i0) (f i0) := by
  funext q
  rw [normalRaw, ite_eq_left rfl]

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_of_ne (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 i : ι)
    (hi : i ≠ i0) :
    normalRaw g p cut f i0 i = fun q =>
      (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q := by
  funext q
  rw [normalRaw, ite_eq_right hi]

omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_contMDiff (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 i : ι)
    (hcut : cut.rOut < expMapC2Radius (I := I) g (p i0))
    (hf : ∀ j, (f j).rOut < expMapC2Radius (I := I) g (p j)) :
    ContMDiff I 𝓘(Real) ∞ (normalRaw g p cut f i0 i) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw_same]
    exact normalBump_contMDiff g (p i0) (f i0) (hf i0)
  · rw [normalRaw_of_ne g p cut f i0 i hi]
    exact (contMDiff_const.sub (normalBump_contMDiff g (p i0) cut hcut)).mul
      (normalBump_contMDiff g (p i) (f i) (hf i))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_nonneg (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) (q : M) : 0 ≤ normalRaw g p cut f i0 i q := by
  by_cases hi : i = i0
  · subst i
    simpa only [normalRaw, ite_eq_left] using (normalBump_mem_Icc g (p i0) (f i0) q).1
  · rw [normalRaw, ite_eq_right hi]
    exact mul_nonneg (sub_nonneg.mpr (normalBump_mem_Icc g (p i0) cut q).2)
      (normalBump_mem_Icc g (p i) (f i) q).1

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_tsupport (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) :
    tsupport (normalRaw g p cut f i0 i) ⊆ tsupport (normalBump g (p i) (f i)) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw_same]
  · rw [normalRaw_of_ne g p cut f i0 i hi]
    exact (tsupport_mul_subset_right :
      tsupport (fun q : M =>
        (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q) ⊆
      tsupport (normalBump g (p i) (f i)))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_normalChart_apply (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 β i : ι) {z : E}
    (hsrc : ∀ j, (normalChartAt (I := I) g (p β)).symm z ∈
      (normalChartAt (I := I) g (p j)).source) :
    normalRaw g p cut f i0 i ((normalChartAt (I := I) g (p β)).symm z) =
      if i = i0 then
        f i0 (normalChartAt (I := I) g (p i0)
          ((normalChartAt (I := I) g (p β)).symm z))
      else
        (1 - cut (normalChartAt (I := I) g (p i0)
          ((normalChartAt (I := I) g (p β)).symm z))) *
        f i (normalChartAt (I := I) g (p i)
          ((normalChartAt (I := I) g (p β)).symm z)) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw, ite_eq_left rfl, ite_eq_left rfl,
      normalBump_of_mem g (p i0) (f i0) (hsrc i0)]
  · rw [normalRaw, ite_eq_right hi, ite_eq_right hi,
      normalBump_of_mem g (p i0) cut (hsrc i0),
      normalBump_of_mem g (p i) (f i) (hsrc i)]

end NormalRaw

section AlgebraCompat

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace Real E']

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
theorem raw_eq_normWeights {ι : Type uι} [Fintype ι]
    (num : ι → E' → Real) (z : E') (i : ι) :
    CenterOfMass.Average.Weights.rawWeights num z i = CenterOfMass.Average.Weights.normWeights num i z := by
  rfl

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
theorem cutRaw_eq_bumpNum {ι : Type uι} [DecidableEq ι]
    (χ : E' → Real) (ψ : ι → E' → Real) (J : ι → E' → E')
    (i0 i : ι) (z : E') :
    CenterOfMass.Average.Weights.cutRaw (fun x => 1 - χ (J i0 x)) (fun j x => ψ j (J j x)) i0 i z =
      CenterOfMass.Average.Weights.bumpNum χ ψ J i0 i z := by
  by_cases hi : i = i0
  · subst i
    simp [CenterOfMass.Average.Weights.cutRaw, CenterOfMass.Average.Weights.bumpNum]
  · simp [CenterOfMass.Average.Weights.cutRaw, CenterOfMass.Average.Weights.bumpNum, hi]

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
theorem rawBump_eq_weight {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (χ : E' → Real) (ψ : ι → E' → Real) (J : ι → E' → E')
    (i0 i : ι) (z : E') :
    CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (fun x => 1 - χ (J i0 x)) (fun j x => ψ j (J j x)) i0) z i =
      CenterOfMass.Average.Weights.normWeights (CenterOfMass.Average.Weights.bumpNum χ ψ J i0) i z := by
  rw [raw_eq_normWeights]
  have hnum :
      CenterOfMass.Average.Weights.cutRaw (fun x => 1 - χ (J i0 x)) (fun j x => ψ j (J j x)) i0 =
        CenterOfMass.Average.Weights.bumpNum χ ψ J i0 := by
    funext j x
    exact cutRaw_eq_bumpNum χ ψ J i0 j x
  rw [hnum]

end AlgebraCompat

section NormalRawBridge

variable {E0 : Type uE} [NormedAddCommGroup E0] [NormedSpace Real E0]
variable [FiniteDimensional Real E0] [NeZero (Module.finrank Real E0)] [CompleteSpace E0]
variable {H0 : Type uH} [TopologicalSpace H0]
variable {I0 : ModelWithCorners Real E0 H0} [I0.Boundaryless]
variable {M0 : Type u} [TopologicalSpace M0] [ChartedSpace H0 M0]
variable [IsManifold I0 ∞ M0] [T2Space M0] [T2Space (TangentBundle I0 M0)]

omit [T2Space M0] in
omit [NeZero (Module.finrank ℝ E0)] in
theorem normalRaw_eq_bump {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric I0 M0) (p : ι → M0)
    (cut : ContDiffBump (0 : E0)) (f : ι → ContDiffBump (0 : E0))
    (i0 β i : ι) {z : E0}
    (hsrc : ∀ j, (normalChartAt (I := I0) g (p β)).symm z ∈
      (normalChartAt (I := I0) g (p j)).source) :
    normalRaw g p cut f i0 i ((normalChartAt (I := I0) g (p β)).symm z) =
      CenterOfMass.Average.Weights.bumpNum (fun v : E0 => 1 - cut v) (fun j v => f j v)
        (fun j v => normalChartAt (I := I0) g (p j)
          ((normalChartAt (I := I0) g (p β)).symm v)) i0 i z := by
  simpa only [CenterOfMass.Average.Weights.bumpNum] using
    (normalRaw_normalChart_apply (I := I0) (z := z) g p cut f i0 β i hsrc)

omit [T2Space M0] in
omit [NeZero (Module.finrank ℝ E0)] in
theorem normalWeight_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I0 M0) (p : ι → M0)
    (cut : ContDiffBump (0 : E0)) (f : ι → ContDiffBump (0 : E0))
    (i0 β i : ι) {z : E0}
    (hsrc : ∀ j, (normalChartAt (I := I0) g (p β)).symm z ∈
      (normalChartAt (I := I0) g (p j)).source) :
    CenterOfMass.Average.Weights.rawWeights
        (fun j v => normalRaw g p cut f i0 j
          ((normalChartAt (I := I0) g (p β)).symm v)) z i =
      CenterOfMass.Average.Weights.normWeights
        (CenterOfMass.Average.Weights.bumpNum (fun v : E0 => 1 - cut v) (fun j v => f j v)
          (fun j v => normalChartAt (I := I0) g (p j)
            ((normalChartAt (I := I0) g (p β)).symm v)) i0) i z := by
  simp only [CenterOfMass.Average.Weights.rawWeights, CenterOfMass.Average.Weights.normWeights]
  rw [normalRaw_eq_bump g p cut f i0 β i hsrc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  exact normalRaw_eq_bump g p cut f i0 β j hsrc

end NormalRawBridge




end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Partition
