module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Basic
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SlopeEstimateReduction
public import DifferentialGeometry.Geometry.Metric.CompactConvexSourceLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem CurveMap.continuous_sweptAnnulus (c : CurveMap M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    Continuous (fun p : DifferentialGeometry.Geometry.Measure.Annulus => c p.2 (s + (t - s) * (p.1 : ℝ))) := by
  have hmem (r : Icc (0 : ℝ) 1) : s + (t - s) * (r : ℝ) ∈ Icc a b := by
    constructor
    · nlinarith [r.property.1, hs.1, ht.1]
    · nlinarith [r.property.2, ht.1, ht.2]
  have hreindex : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
      (p.2, s + (t - s) * (p.1 : ℝ))) := by fun_prop
  have hval : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
      c.lift p.2 (s + (t - s) * (p.1 : ℝ))) :=
    hc.continuousOn.comp_continuous hreindex
      (fun p => ⟨mem_univ _, hmem p.1⟩)
  exact (IsOpenQuotientMap.id.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp hval

theorem CurveMap.isLipschitz_sweptAnnulus (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    ∃ C : ℝ≥0, ∀ p q : DifferentialGeometry.Geometry.Measure.Annulus,
      riemannianEDistOf g (c p.2 (s + (t - s) * (p.1 : ℝ)))
        (c q.2 (s + (t - s) * (q.1 : ℝ))) ≤ (C : ℝ≥0∞) * edist p q := by
  let f : ℝ × ℝ → M := fun p => c.lift p.2 (s + (t - s) * p.1)
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (univ ×ˢ Icc a b) := by
    intro p hp
    refine ⟨mem_univ _, ?_, ?_⟩
    · nlinarith [hp.1.1, hs.1, ht.1]
    · nlinarith [hp.1.2, ht.1, ht.2]
  have hreindex : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1)) := by
    fun_prop
  have hreindexM : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hreindex.contMDiff.contMDiffOn
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (hc.comp hreindexM hmap).of_le (by simp)
  have huniq : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    rw [uniqueMDiffOn_iff_uniqueDiffOn]
    exact (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  obtain ⟨C, hC⟩ := Geometry.exists_compact_convex_source_riemannian_lipschitz g hf huniq
    (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 2))
    (Set.prod_mono Subset.rfl (subset_univ (Icc (-1 : ℝ) 2)))
  refine ⟨C, fun p q => ?_⟩
  obtain ⟨x, d, hx0, hx1, hd0, hd1, hxp, hxdq, hdist⟩ :=
    DifferentialGeometry.Topology.exists_short_circle_lifts q.2 p.2
  have hx : x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hxd : x + d ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hed : edist x (x + d) = edist p.2 q.2 := by
    rw [edist_dist, edist_dist, Real.dist_eq, show x - (x + d) = -d by ring,
      abs_neg, dist_comm p.2 q.2, hdist]
  have hpq : edist ((p.1 : ℝ), x) ((q.1 : ℝ), x + d) = edist p q := by
    rw [Prod.edist_eq, Prod.edist_eq, hed]
    rfl
  have hbound := hC ((p.1 : ℝ), x) ⟨p.1.property, hx⟩
    ((q.1 : ℝ), x + d) ⟨q.1.property, hxd⟩
  simpa only [f, lift, hxp, hxdq, hpq] using hbound

noncomputable def CurveMap.sweptAnnulus (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) : DifferentialGeometry.Geometry.Measure.LipschitzAnnulus g where
  map := ⟨fun p => c p.2 (s + (t - s) * (p.1 : ℝ)), c.continuous_sweptAnnulus hc hs ht⟩
  isLipschitz := c.isLipschitz_sweptAnnulus g hc hs ht

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CurveMap.riemannianAreaDensity_sweptAnnulus_le (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t)
    (z : ℂ) (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    Geometry.riemannianAreaDensity g
        (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z ≤
      (t - s) * Real.sqrt (c.normSq (fun _ => g) (c.velocity (I := I) (Icc a b))
        z.im (s + (t - s) * z.re)) *
          c.speed (fun _ => g) z.im (s + (t - s) * z.re) := by
  let tau := s + (t - s) * z.re
  let F : ℝ × ℝ → M := fun p => c.lift p.1 p.2
  let P : ℂ → ℝ × ℝ := fun w => (w.im, s + (t - s) * w.re)
  have htau : tau ∈ Ioo a b := by
    dsimp only [tau]
    constructor
    · nlinarith [hs.1, hz.1]
    · nlinarith [ht.2, hz.2]
  have hnhds : (univ : Set ℝ) ×ˢ Icc a b ∈ 𝓝 (z.im, tau) :=
    prod_mem_nhds (Filter.univ_mem) (Icc_mem_nhds htau.1 htau.2)
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) :=
    ((hc (z.im, tau) ⟨mem_univ _, Ioo_subset_Icc_self htau⟩).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hP : HasFDerivAt P (Complex.imCLM.prod ((t - s) • Complex.reCLM)) z := by
    simpa only [P, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using!
      Complex.imCLM.hasFDerivAt.prodMk
        (((Complex.reCLM.hasFDerivAt).const_mul (t - s)).const_add s)
  have hchain : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau)).comp
        (Complex.imCLM.prod ((t - s) • Complex.reCLM)) := by
    rw [mfderiv_comp z hF hP.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hP.fderiv]
    rfl
  have htime : mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (0, 1) =
      c.velocity (I := I) (Icc a b) z.im tau := by
    have hin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun u : ℝ => (z.im, u)) tau := by
      exact (differentiableAt_const z.im).prodMk differentiableAt_id |>.mdifferentiableAt
    have heq := mfderiv_comp_apply tau hF hin (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right z.im tau).fderiv] at heq
    rw [CurveMap.velocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds htau.1 htau.2)]
    exact heq.symm
  have hspace : mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (1, 0) =
      c.X (I := I) z.im tau := by
    have hin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun u : ℝ => (u, tau)) z.im := by
      exact differentiableAt_id.prodMk (differentiableAt_const tau) |>.mdifferentiableAt
    have heq := mfderiv_comp_apply z.im hF hin (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left z.im tau).fderiv] at heq
    exact heq.symm
  have hre : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z (1 : ℂ) =
      (t - s) • c.velocity (I := I) (Icc a b) z.im tau := by
    rw [hchain]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (0, (t - s) * 1) = _
    rw [mul_one]
    let Df : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau)
    change Df (0, t - s) = _
    rw [show ((0, t - s) : ℝ × ℝ) = (t - s) • ((0, 1) : ℝ × ℝ) by simp,
      map_smul]
    exact congrArg (fun v : E => (t - s) • v) htime
  have him : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z Complex.I = c.X (I := I) z.im tau := by
    rw [hchain]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (1, (t - s) * 0) = _
    rw [mul_zero]
    exact hspace
  have hle := Geometry.riemannianAreaDensity_le_mfderiv_speeds g (F ∘ P) z
  rw [hre, him] at hle
  have hscale : Real.sqrt (g.inner (c.lift z.im tau)
      ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)
      ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)) =
      (t - s) * Real.sqrt (g.inner (c.lift z.im tau)
        (c.velocity (I := I) (Icc a b) z.im tau)
        (c.velocity (I := I) (Icc a b) z.im tau)) := by
    have hmul : g.inner (c.lift z.im tau)
        ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)
        ((t - s) • c.velocity (I := I) (Icc a b) z.im tau) =
        (t - s) ^ 2 * g.inner (c.lift z.im tau)
          (c.velocity (I := I) (Icc a b) z.im tau)
          (c.velocity (I := I) (Icc a b) z.im tau) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_pos (sub_pos.mpr hst)]
  exact hle.trans_eq (congrArg
    (fun x => x * c.speed (fun _ => g) z.im tau) hscale)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CurveMap.annulusArea_sweptAnnulus_self (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b)) (hs : s ∈ Icc a b) :
    DifferentialGeometry.Geometry.Measure.annulusArea g (c.sweptAnnulus g hc hs ⟨le_rfl, hs.2⟩).map = 0 := by
  let A := c.sweptAnnulus g hc hs ⟨le_rfl, hs.2⟩
  let U : ℂ → M := fun z => c.lift z.im s
  have hconv : Convex ℝ Analysis.unitSquare :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hext : EqOn (DifferentialGeometry.Geometry.Measure.annulusExtension A.map) U Analysis.unitSquare := by
    intro z hz
    rw [DifferentialGeometry.Geometry.Measure.annulusExtension_agrees _ hz]
    simp [A, CurveMap.sweptAnnulus, U, CurveMap.lift]
  have hzero (z : ℂ) : Geometry.riemannianAreaDensity g U z = 0 := by
    let f : ℝ → M := fun x => c.lift x s
    let phase : ℂ → ℝ := Complex.im
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (phase z) :=
      (c.smooth_slice hc hs).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase z :=
      Complex.imCLM.mdifferentiableAt
    have hcomp : U = f ∘ phase := by rfl
    have hd := mfderiv_comp z hf hp
    let A : ℝ →L[ℝ] TangentSpace I (f (phase z)) := mfderiv 𝓘(ℝ, ℝ) I f (phase z)
    let B : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase z
    have hcol (w : ℂ) :
        mfderiv 𝓘(ℝ, ℂ) I (f ∘ phase) z w = B w • A 1 := by
      have he := congrArg (fun L : ℂ →L[ℝ] TangentSpace I (f (phase z)) => L w) hd
      change mfderiv 𝓘(ℝ, ℂ) I (f ∘ phase) z w = A (B w) at he
      calc
        _ = A (B w) := he
        _ = A (B w • (1 : ℝ)) := congrArg A (by simp)
        _ = B w • A 1 := A.map_smul _ _
    rw [hcomp]
    unfold Geometry.riemannianAreaDensity Geometry.tangentTwoJacobian
    rw [hcol, hcol]
    simp only [map_smul, smul_apply, smul_eq_mul]
    apply Real.sqrt_eq_zero_of_nonpos
    exact le_of_eq (by ring)
  unfold DifferentialGeometry.Geometry.Measure.annulusArea
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet Analysis.unitSquare by
      unfold Analysis.unitSquare; measurability),
    DifferentialGeometry.Geometry.Measure.parametricJacobian_ae_eq_riemannianAreaDensity_of_convex g U hconv]
    with z hz hzdensity
  exact ((DifferentialGeometry.Geometry.Measure.parametricJacobian_congr_on g hext hz).trans hzdensity).trans (hzero z)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem loopFamily_homotopic_of_smoothOn
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M) {a b s t : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) : (γ s).Homotopic (γ t) := by
  refine ⟨{
    toFun := fun p => γ (s + (t - s) * (p.1 : ℝ)) p.2
    continuous_toFun := (curveOfLoopFamily γ).continuous_sweptAnnulus hγ hs ht
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro θ
    simp
  · intro θ
    simp

theorem loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M)
    (t : ℝ) (hγ : ¬ DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (γ t)) :
    AreaEvolution.Basic.loopFamilyLeastArea g γ t = 0 := by
  rw [AreaEvolution.Basic.loopFamilyLeastArea, DifferentialGeometry.Geometry.Measure.Area.competitorAreas_eq_empty_of_not_isContractibleLoop _ _ hγ,
    Real.sInf_empty]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem loopFamilyLeastArea_le_add_annulusArea
    (g : SmoothRiemannianMetric I M)
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M) {s t : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    AreaEvolution.Basic.loopFamilyLeastArea (fun _ => g) γ t ≤ AreaEvolution.Basic.loopFamilyLeastArea (fun _ => g) γ s +
      DifferentialGeometry.Geometry.Measure.annulusArea g ((curveOfLoopFamily γ).sweptAnnulus g hγ hs ht).map := by
  by_cases hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (γ s)
  · have htt : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    have hctr' : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (γ t) := by
      obtain ⟨q, hq⟩ := hctr
      exact ⟨q, (loopFamily_homotopic_of_smoothOn γ hγ hs ht).symm.trans hq⟩
    let A := (curveOfLoopFamily γ).sweptAnnulus g hγ hs ht
    refine DifferentialGeometry.Geometry.Measure.Area.leastArea_le_add_of_disk_attachment g (γ s) (γ t) hctr
      ((AreaEvolution.Basic.regularLoopSlice γ hγ s hs).isLipschitz g) A ?_
    intro u
    refine DifferentialGeometry.Geometry.Measure.disk_annulus_gluing g (γ s) (γ t) u A ?_ ?_
    · intro θ
      simp [A, CurveMap.sweptAnnulus, curveOfLoopFamily]
    · intro θ
      simp [A, CurveMap.sweptAnnulus, curveOfLoopFamily]
  · have hctr' : ¬ DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (γ t) := by
      rintro ⟨q, hq⟩
      exact hctr ⟨q, (loopFamily_homotopic_of_smoothOn γ hγ hs ht).trans hq⟩
    rw [loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr,
      loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ t hctr', zero_add]
    exact DifferentialGeometry.Geometry.Measure.annulusArea_nonneg g _

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end

end DifferentialGeometry.Geometry.Flow.CurveShortening
