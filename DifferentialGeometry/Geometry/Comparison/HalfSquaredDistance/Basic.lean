module

public import DifferentialGeometry.Geometry.CenterOfMass.Basic

public section


noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance



open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Curve
open DifferentialGeometry.Geometry.Geodesic.Equation

theorem hasDerivAt_eq_of_le {f h : ℝ → ℝ} {f' h' c : ℝ}
    (hle : ∀ᶠ s in nhds c, f s ≤ h s) (heq : f c = h c)
    (hf : HasDerivAt f f' c) (hh : HasDerivAt h h' c) : f' = h' := by
  have hmin : IsLocalMin (fun s => h s - f s) c := by
    refine hle.mono fun s hs => ?_
    have h0 : h c - f c = 0 := by rw [heq]; ring
    change h c - f c ≤ h s - f s
    rw [h0]; linarith
  have hd : HasDerivAt (fun s => h s - f s) (h' - f') c := hh.sub hf
  have hzero : h' - f' = 0 := hmin.hasDerivAt_eq_zero hd
  linarith

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

omit [ConnectedSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem arcLength_radial
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (a b : ℝ) :
    arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v) a b
      = (b - a) * Real.sqrt (g.inner p v v) := by
  have hI : arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v) a b
      = ∫ _t in a..b, Real.sqrt (g.inner p v v) := by
    unfold arcLength
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 1
    exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t
  rw [hI, intervalIntegral.integral_const, smul_eq_mul]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_dist_eq_sqrt
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [T3Space M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I q},
      Real.sqrt (g.inner q v v) < ρ →
        dist q (expMapIntrinsic (I := I) g hEnorm q v) = Real.sqrt (g.inner q v v) := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  obtain ⟨ρ, hρ, hradial⟩ := Exponential.riemannianEDist_expMapIntrinsic_eq_norm_of_small (I := I) g hEnorm q
  refine ⟨ρ, hρ, ?_⟩
  intro v hv
  rw [HopfRinow.riemMetric_dist_eq (I := I) q (expMapIntrinsic (I := I) g hEnorm q v),
    hradial hv]
  exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_expMapIntrinsic_normalChart
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {pt : M},
      pt ∈ (NormalCoordinates.normalChartAt (I := I) g q).source →
      Real.sqrt (g.inner q (NormalCoordinates.normalChartAt (I := I) g q pt : E)
        (NormalCoordinates.normalChartAt (I := I) g q pt : E)) < ρ →
      expMapIntrinsic (I := I) g hEnorm q
        (show TangentSpace I q from NormalCoordinates.normalChartAt (I := I) g q pt) = pt := by
  obtain ⟨ρ, hρ, hagree⟩ := Exponential.exists_expMapIntrinsic_eq_expMap_radius (I := I) g hEnorm q
  refine ⟨ρ, hρ, ?_⟩
  intro pt hpt_source hsmall
  set ψ := NormalCoordinates.normalChartAt (I := I) g q with hψ
  set w : E := ψ pt with hw
  have hw_target : w ∈ ψ.target := ψ.map_source hpt_source
  have hexp_eq : Exponential.expMap (I := I) g q (show TangentSpace I q from w) = pt := by
    have hround : ψ.symm (ψ pt) = pt :=
      NormalCoordinates.normalChartAt_left_inv (I := I) g q hpt_source
    have hsymm : ψ.symm w = Exponential.expMap (I := I) g q (show TangentSpace I q from w) :=
      NormalCoordinates.normalChartAt_symm_apply (I := I) g q
        (show w ∈ ψ.symm.source from hw_target)
    rw [← hsymm, hw, hround]
  rw [hagree hsmall]
  exact hexp_eq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_central_geodesic
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [T3Space M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {pt : M},
      pt ∈ (NormalCoordinates.normalChartAt (I := I) g q).source → pt ≠ q →
      Real.sqrt (g.inner q (NormalCoordinates.normalChartAt (I := I) g q pt : E)
        (NormalCoordinates.normalChartAt (I := I) g q pt : E)) < ρ →
      ∃ (u : TangentSpace I q) (L : ℝ), 0 < L ∧ L = dist q pt ∧
        g.inner q u u = 1 ∧
        intrinsicGeodesic (I := I) g hEnorm q u L = pt ∧
        (L • u : TangentSpace I q) =
          (show TangentSpace I q from NormalCoordinates.normalChartAt (I := I) g q pt) ∧
        IsGeodesicOn (I := I) g (intrinsicGeodesic (I := I) g hEnorm q u) (Set.Icc 0 L) ∧
        (mfderiv (𝓘(ℝ, ℝ)) I (intrinsicGeodesic (I := I) g hEnorm q u) 0 (1 : ℝ) : E) = (u : E) ∧
        arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm q u) 0 L = L := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  obtain ⟨ρ₄, hρ₄, hround⟩ := exists_expMapIntrinsic_normalChart (I := I) g hEnorm q
  obtain ⟨ρ₃, hρ₃, hdistlem⟩ := exists_dist_eq_sqrt (I := I) g hEnorm q
  refine ⟨min ρ₃ ρ₄, lt_min hρ₃ hρ₄, ?_⟩
  intro pt hpt_source hpt_ne hsmall
  set v₀ : TangentSpace I q :=
    (show TangentSpace I q from NormalCoordinates.normalChartAt (I := I) g q pt) with hv₀
  have hs3 : Real.sqrt (g.inner q v₀ v₀) < ρ₃ := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hs4 : Real.sqrt (g.inner q v₀ v₀) < ρ₄ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hexp : expMapIntrinsic (I := I) g hEnorm q v₀ = pt := hround hpt_source hs4
  set L : ℝ := dist q pt with hL
  have hdist_eq : L = Real.sqrt (g.inner q v₀ v₀) := by
    rw [hL, ← hexp]; exact hdistlem hs3
  have hLpos : 0 < L := dist_pos.mpr (fun h => hpt_ne h.symm)
  have hgpos : 0 < g.inner q v₀ v₀ := Real.sqrt_pos.mp (hdist_eq ▸ hLpos)
  have hLsq : L ^ 2 = g.inner q v₀ v₀ := by rw [hdist_eq]; exact Real.sq_sqrt hgpos.le
  have hLne : L ≠ 0 := ne_of_gt hLpos
  set u : TangentSpace I q := L⁻¹ • v₀ with hu
  have hu_unit : g.inner q u u = 1 := by
    rw [hu, SmoothRiemannianMetric.metric_inner_smul_self (I := I) g q L⁻¹ v₀, ← hLsq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hLne)
  have hLu : (L • u : TangentSpace I q) = v₀ := by
    rw [hu, smul_smul, mul_inv_cancel₀ hLne, one_smul]
  have hgL : intrinsicGeodesic (I := I) g hEnorm q u L = pt := by
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm q u L, hLu, ← expMapIntrinsic_def]
    exact hexp
  refine ⟨u, L, hLpos, hL, hu_unit, hgL, hLu, ?_, ?_, ?_⟩
  · exact (intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u).isGeodesicOn _
  · exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q u
  · rw [arcLength_radial (I := I) g hEnorm q u 0 L, hu_unit, Real.sqrt_one]; ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_halfSqDist_md
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [T3Space M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (pt : M) :
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {q : M},
      q ∈ (NormalCoordinates.normalChartAt (I := I) g pt).source →
      Real.sqrt
          (g.inner pt
            (NormalCoordinates.normalChartAt (I := I) g pt q)
            (NormalCoordinates.normalChartAt (I := I) g pt q)) < ρ →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (CenterOfMass.halfSqDist pt) q := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  obtain ⟨ρd, hρd, hdist⟩ := exists_dist_eq_sqrt (I := I) g hEnorm pt
  obtain ⟨ρe, hρe, hexp⟩ := exists_expMapIntrinsic_normalChart (I := I) g hEnorm pt
  refine ⟨min ρd ρe, lt_min hρd hρe, ?_⟩
  intro q hqsrc hsmall
  let ψ := NormalCoordinates.normalChartAt (I := I) g pt
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner pt
  have hψ : ContMDiffAt I 𝓘(ℝ, E) 1 ψ q :=
    (((NormalCoordinates.normalChartAt (I := I) g pt).contMDiffOn_toFun) q hqsrc).contMDiffAt
      ((NormalCoordinates.normalChartAt (I := I) g pt).open_source.mem_nhds hqsrc)
  have hquad : ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun y : M ↦ (1 / 2 : ℝ) * g.inner pt (ψ y) (ψ y)) q := by
    have hquadB : ContMDiffAt I 𝓘(ℝ, ℝ) 1
        (fun y : M ↦ (1 / 2 : ℝ) * B (ψ y) (ψ y)) q :=
      contMDiffAt_const.mul
        (((contMDiffAt_const (c := B)).clm_apply hψ).clm_apply hψ)
    have hfun :
        (fun y : M ↦ (1 / 2 : ℝ) * g.inner pt (ψ y) (ψ y)) =
          fun y : M ↦ (1 / 2 : ℝ) * B (ψ y) (ψ y) := by
      funext y
      rfl
    rw [hfun]
    exact hquadB
  have hrad : ContinuousAt
      (fun y : M ↦ Real.sqrt (g.inner pt (ψ y) (ψ y))) q :=
    (Exponential.continuous_sqrt_gInner_self (I := I) g pt).continuousAt.comp hψ.continuousAt
  have hsmall_ev : ∀ᶠ y in nhds q,
      Real.sqrt (g.inner pt (ψ y) (ψ y)) < min ρd ρe :=
    hrad (isOpen_Iio.mem_nhds hsmall)
  have hsrc_ev : ∀ᶠ y in nhds q, y ∈ ψ.source :=
    ψ.open_source.mem_nhds hqsrc
  have heq : CenterOfMass.halfSqDist pt =ᶠ[nhds q]
      fun y : M ↦ (1 / 2 : ℝ) * g.inner pt (ψ y) (ψ y) := by
    filter_upwards [hsrc_ev, hsmall_ev] with y hysrc hysmall
    have hsd : Real.sqrt (g.inner pt (ψ y) (ψ y)) < ρd :=
      lt_of_lt_of_le hysmall (min_le_left _ _)
    have hse : Real.sqrt (g.inner pt (ψ y) (ψ y)) < ρe :=
      lt_of_lt_of_le hysmall (min_le_right _ _)
    have hexpy : expMapIntrinsic (I := I) g hEnorm pt
        (show TangentSpace I pt from ψ y) = y :=
      hexp hysrc hse
    have hdisty : dist pt y = Real.sqrt (g.inner pt (ψ y) (ψ y)) := by
      calc
        dist pt y = dist pt (expMapIntrinsic (I := I) g hEnorm pt
            (show TangentSpace I pt from ψ y)) :=
          congrArg (fun z : M ↦ dist pt z) hexpy.symm
        _ = Real.sqrt (g.inner pt (ψ y) (ψ y)) := hdist hsd
    unfold CenterOfMass.halfSqDist
    rw [dist_comm y pt, hdisty,
      Real.sq_sqrt (metric_inner_self_nonneg (I := I) g pt (ψ y))]
  exact (hquad.congr_of_eventuallyEq heq).mdifferentiableAt one_ne_zero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem exists_halfSqDist_md_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (pt : M) :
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
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {q : M},
      q ∈ (NormalCoordinates.normalChartAt (I := I) g pt).source →
      Real.sqrt
          (g.inner pt
            (NormalCoordinates.normalChartAt (I := I) g pt q)
            (NormalCoordinates.normalChartAt (I := I) g pt q)) < ρ →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (CenterOfMass.halfSqDist pt) q := by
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
  exact exists_halfSqDist_md (I := I) (M := M) g hEnorm pt

end Radial



end DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance

end
