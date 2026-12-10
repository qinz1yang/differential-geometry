module

public import DifferentialGeometry.Analysis.Heat.Parametrix.CoordinateCoefficient
public import DifferentialGeometry.Geometry.Comparison.Volume.ExponentialDensity
public import DifferentialGeometry.Geometry.Exponential.BranchTrivialization
public import DifferentialGeometry.Analysis.Heat.Parametrix.CoordinateCompatibility
public import DifferentialGeometry.Geometry.Exponential.BranchEnergyBounds
public import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity

@[expose] public section
section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch

open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def heatParametrixCoefficientInTrivialization
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ) (p q : M) : ℝ :=
  heatParametrixCoefficientInCoordinates g
    (fun v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (fun y => (e (B.inv (p, y))).2)
    (fun v => paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) v /
      paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) 0) k q

theorem exists_contMDiffOn_heatParametrixCoefficientInTrivialization_prod
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (hc : c ∈ e.baseSet) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : M × M => B.heatParametrixCoefficientInTrivialization e k z.1 z.2) V := by
  let Φ : M → E → M := fun p v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)
  let Ψ : M → M → E := fun p q => (e (B.inv (p, q))).2
  let J : M → E → ℝ := fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0
  obtain ⟨W, hW, _, hWzero, hJpos, hJ⟩ :=
    Comparison.Volume.exists_contMDiffOn_paramDensity_ratio_expMapIntrinsic_trivialization g hEnorm e
  obtain ⟨S, hS, hcS, r, hr, V, hV, hcV, hVB, hT, hTB, hRe,
      hF, hR, hFV, hRT, hleft, hright⟩ :=
    B.exists_ball_trivialization_domain e hc hW (hWzero c hc)
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro k
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ)
      (S ×ˢ Metric.ball (0 : E) r) := contMDiff_snd.comp_contMDiffOn hF
  have hΨ : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) V := by
    have hRs := contMDiff_snd.comp_contMDiffOn hR
    exact hRs
  have hJW : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
      (S ×ˢ Metric.ball (0 : E) r) := hJ.mono (fun z hz => (hT hz).1)
  exact contMDiffOn_heatParametrixCoefficientInCoordinates_prod (IP := I) g
    hV hS Metric.isOpen_ball ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr))
    hΦ hΨ hJW (fun z hz => hJpos z (hT hz).1) hFV hRT k

theorem exists_contMDiffOn_laplacian_heatParametrixCoefficientInTrivialization_prod
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (hc : c ∈ e.baseSet) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : M × M => laplacian (leviCivitaConnection g) g
          (B.heatParametrixCoefficientInTrivialization e k z.1) z.2) V := by
  obtain ⟨V, hV, hcV, hVB, ha⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInTrivialization_prod e hc
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro k
  exact contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := I) g hV (ha k)

theorem exists_heatParametrixCoefficientInTrivialization_compact_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (hc : c ∈ e.baseSet) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, ∀ K : Set (M × M), IsCompact K → K ⊆ V →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
          |B.heatParametrixCoefficientInTrivialization e k z.1 z.2| ≤ C ∧
          |laplacian (leviCivitaConnection g) g
            (B.heatParametrixCoefficientInTrivialization e k z.1) z.2| ≤ C := by
  obtain ⟨V, hV, hcV, hVB, ha⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInTrivialization_prod e hc
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro k K hK hKV
  have hΔ := contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := I)
    (f := B.heatParametrixCoefficientInTrivialization e k) g hV (ha k)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn ((ha k).continuousOn.mono hKV)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hΔ.continuousOn.mono hKV)
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
  intro z hz
  constructor
  · exact (show |B.heatParametrixCoefficientInTrivialization e k z.1 z.2| ≤ C₀ by
      simpa only [Real.norm_eq_abs] using hC₀ z hz).trans
        ((le_max_left C₀ C₁).trans (le_max_right 0 (max C₀ C₁)))
  · exact (show |laplacian (leviCivitaConnection g) g
        (B.heatParametrixCoefficientInTrivialization e k z.1) z.2| ≤ C₁ by
      simpa only [Real.norm_eq_abs] using hC₁ z hz).trans
        ((le_max_right C₀ C₁).trans (le_max_right 0 (max C₀ C₁)))

end DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch
end
end

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch

open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem heatParametrixCoefficientInCoordinates_eventuallyEq_of_inverse_eventuallyEq
    {g : SmoothRiemannianMetric I M} {p : M}
    {Φ : E → M} {Ψ ψ : M → E} {J : E → ℝ}
    (hψ : ψ =ᶠ[𝓝 p] Ψ) (hψzero : Tendsto ψ (𝓝 p) (𝓝 (0 : E)))
    (hforw : Tendsto Φ (𝓝 (0 : E)) (𝓝 p))
    (hraw : ∀ j : ℕ, heatParametrixCoefficientInCoordinates g Φ Ψ J j =ᶠ[𝓝 p]
      heatParametrixCoefficient g p j) (k : ℕ) :
    heatParametrixCoefficientInCoordinates g Φ ψ J k =ᶠ[𝓝 p]
      heatParametrixCoefficientInCoordinates g Φ Ψ J k := by
  let a : ℕ → M → ℝ := heatParametrixCoefficientInCoordinates g Φ ψ J
  let b : ℕ → M → ℝ := heatParametrixCoefficientInCoordinates g Φ Ψ J
  let V : Set M := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (GaussLemma.expMapC2Radius g p)
  have hV : IsOpen V :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (GaussLemma.expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (GaussLemma.expMapC2Radius_pos g p)
  have hab : ∀ j : ℕ, a j =ᶠ[𝓝 p] b j := by
    intro j
    induction j with
    | zero =>
      filter_upwards [hψ] with q hq
      change (Real.sqrt (J (ψ q)))⁻¹ = (Real.sqrt (J (Ψ q)))⁻¹
      rw [hq]
    | succ j ih =>
      have hΔ : laplacian (leviCivitaConnection g) g (a j) =ᶠ[𝓝 p]
          laplacian (leviCivitaConnection g) g (b j) := by
        filter_upwards [ih.eventuallyEq_nhds, (hraw j).eventuallyEq_nhds,
          hV.mem_nhds hpV] with q hq hr hqV
        have hs := ((contMDiffOn_heatParametrixCoefficient g p j q hqV).contMDiffAt
          (hV.mem_nhds hqV)).congr_of_eventuallyEq hr
        exact laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g
          (hs.congr_of_eventuallyEq hq) hs hq
      have hin : (fun v : E => Real.sqrt (J v) *
          laplacian (leviCivitaConnection g) g (a j) (Φ v)) =ᶠ[𝓝 (0 : E)]
          fun v : E => Real.sqrt (J v) *
            laplacian (leviCivitaConnection g) g (b j) (Φ v) := by
        filter_upwards [hΔ.comp_tendsto hforw] with v hv
        exact congrArg (fun z => Real.sqrt (J v) * z) hv
      have hrad := (radialIntegral_eventuallyEq j hin).comp_tendsto hψzero
      filter_upwards [hψ, hrad] with q hq hr
      change (Real.sqrt (J (ψ q)))⁻¹ *
          radialIntegral j (fun v => Real.sqrt (J v) *
            laplacian (leviCivitaConnection g) g (a j) (Φ v)) (ψ q) =
        (Real.sqrt (J (Ψ q)))⁻¹ *
          radialIntegral j (fun v => Real.sqrt (J v) *
            laplacian (leviCivitaConnection g) g (b j) (Φ v)) (Ψ q)
      simp only [Function.comp_apply] at hr hq
      rw [hr, hq]
  exact hab k

theorem heatParametrixCoefficientInTrivialization_eventuallyEq
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c p : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    (h0 : (0 : E) ∈ (B.fixed p).hom.source) (k : ℕ) :
    B.heatParametrixCoefficientInTrivialization e k p =ᶠ[𝓝 p]
      heatParametrixCoefficient g p k := by
  let L : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ p hp).symm
  let Φ : E → M := (B.fixed p).hom
  let Ψ : M → E := (B.fixed p).inv
  let J : E → ℝ := fun v => paramDensity g Φ v / paramDensity g Φ 0
  let ψ : M → E := fun q => (e (B.inv (p, q))).2
  let a : ℕ → M → ℝ := fun j =>
    heatParametrixCoefficientInCoordinates g (Φ ∘ L) ψ (J ∘ L) j
  let b : ℕ → M → ℝ := fun j =>
    heatParametrixCoefficientInCoordinates g (Φ ∘ L) (L.symm ∘ Ψ) (J ∘ L) j
  have hΦ : (fun v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) = Φ ∘ L := by
    funext v
    exact congrArg (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p)
      ((congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hp) v).symm)
  have hΦdiff (v : E) : MDifferentiableAt 𝓘(ℝ, E) I Φ v :=
    (Intrinsic.intrinsicFiber_smooth g hEnorm p).contMDiffAt.mdifferentiableAt (by simp)
  have hJ : (fun v => paramDensity g (Φ ∘ L) v / paramDensity g (Φ ∘ L) 0) = J ∘ L := by
    funext v
    exact Analysis.Integration.Measure.paramDensity_ratio_comp_continuousLinearEquiv g L (hΦdiff _) (hΦdiff 0)
  have ha (j : ℕ) : B.heatParametrixCoefficientInTrivialization e j p = a j := by
    unfold heatParametrixCoefficientInTrivialization
    rw [hΦ, hJ]
  have hb (j : ℕ) : b j = heatParametrixCoefficientInCoordinates g Φ Ψ J j :=
    heatParametrixCoefficientInCoordinates_comp_linearEquiv g Φ Ψ J L.toLinearEquiv j
  have hraw (j : ℕ) : b j =ᶠ[𝓝 p] heatParametrixCoefficient g p j := by
    rw [hb]
    exact (B.fixed p).heatParametrixCoefficientInCoordinates_eventuallyEq h0 j
  have hΦzero : Φ 0 = p := expMapIntrinsic_zero g hEnorm p
  have hpdom : p ∈ (B.fixed p).dom := by
    have h := (B.fixed p).hom.map_source h0
    change Φ 0 ∈ (B.fixed p).dom at h
    rwa [hΦzero] at h
  have hΨzero : Ψ p = 0 := by
    rw [← hΦzero]
    exact (B.fixed p).hom.left_inv h0
  have hΨ : Tendsto Ψ (𝓝 p) (𝓝 (0 : E)) := by
    rw [← hΨzero]
    exact (B.fixed p).inv_contMDiffOn.continuousOn.continuousAt
      ((B.fixed p).hom.open_target.mem_nhds hpdom)
  have hψ : ψ =ᶠ[𝓝 p] L.symm ∘ Ψ := by
    filter_upwards [(B.fixed p).hom.open_target.mem_nhds hpdom] with q hq
    have htotal : B.inv (p, q) =
        (⟨p, show TangentSpace I p from (B.inv (p, q)).snd⟩ : TangentBundle I M) := by
      apply TotalSpace.ext (B.proj_eq hq)
      exact heq_of_eq rfl
    change (e (B.inv (p, q))).2 = L.symm (Ψ q)
    rw [htotal, e.apply_eq_prod_continuousLinearEquivAt ℝ p hp]
    rfl
  have hψzero : Tendsto ψ (𝓝 p) (𝓝 (0 : E)) := by
    have h := L.symm.continuous.continuousAt.tendsto.comp hΨ
    simpa only [map_zero] using h.congr' hψ.symm
  have hforw : Tendsto (Φ ∘ L) (𝓝 (0 : E)) (𝓝 p) := by
    have hcont : Continuous Φ := (Intrinsic.intrinsicFiber_smooth g hEnorm p).continuous
    have h : Tendsto (Φ ∘ L) (𝓝 (0 : E)) (𝓝 (Φ (L 0))) :=
      (hcont.comp L.continuous).continuousAt
    simpa only [map_zero, hΦzero] using h
  have hab (j : ℕ) : a j =ᶠ[𝓝 p] b j :=
    heatParametrixCoefficientInCoordinates_eventuallyEq_of_inverse_eventuallyEq
      hψ hψzero hforw hraw j
  rw [ha]
  exact (hab k).trans (hraw k)

theorem gradientFun_heatParametrixCoefficientInTrivialization_eventuallyEq
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c p : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    (h0 : (0 : E) ∈ (B.fixed p).hom.source) (k : ℕ) :
    (fun q => gradientFun g (B.heatParametrixCoefficientInTrivialization e k p) q) =ᶠ[𝓝 p]
      fun q => gradientFun g (heatParametrixCoefficient g p k) q := by
  have h := B.heatParametrixCoefficientInTrivialization_eventuallyEq e hp h0 k
  filter_upwards [h.eventuallyEq_nhds] with q hq
  have hD := hq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  unfold gradientFun DifferentialGeometry.Geometry.Metric.metricSharp mvfderiv
  rw [hD, hq.eq_of_nhds]
  rfl

theorem laplacian_heatParametrixCoefficientInTrivialization_eventuallyEq
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c p : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    (h0 : (0 : E) ∈ (B.fixed p).hom.source) (k : ℕ) :
    laplacian (leviCivitaConnection g) g (B.heatParametrixCoefficientInTrivialization e k p) =ᶠ[𝓝 p]
      laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k) := by
  let V : Set M := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (GaussLemma.expMapC2Radius g p)
  have hV : IsOpen V :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (GaussLemma.expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (GaussLemma.expMapC2Radius_pos g p)
  have h := B.heatParametrixCoefficientInTrivialization_eventuallyEq e hp h0 k
  filter_upwards [h.eventuallyEq_nhds, hV.mem_nhds hpV] with q hq hqV
  have hs := (contMDiffOn_heatParametrixCoefficient g p k q hqV).contMDiffAt (hV.mem_nhds hqV)
  exact laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g (hs.congr_of_eventuallyEq hq) hs hq

theorem heatParametrixCoefficientInTrivialization_succ_centre
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c p : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    (h0 : (0 : E) ∈ (B.fixed p).hom.source) (k : ℕ) :
    B.heatParametrixCoefficientInTrivialization e (k + 1) p p =
      laplacian (leviCivitaConnection g) g (B.heatParametrixCoefficientInTrivialization e k p) p /
        (k + 1 : ℝ) := by
  rw [(B.heatParametrixCoefficientInTrivialization_eventuallyEq e hp h0 (k + 1)).eq_of_nhds,
    (B.laplacian_heatParametrixCoefficientInTrivialization_eventuallyEq e hp h0 k).eq_of_nhds]
  exact heatParametrixCoefficient_succ_centre g p k

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
private theorem heatParametrixCoefficientInTrivialization_eqOn_fixed_of_domain
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c p : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    {U : Set E} {Q : Set M} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hQ : IsOpen Q) (hQB : ∀ q ∈ Q, (p, q) ∈ B.dom)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I ∞
      (fun v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) U)
    (hΨ : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun q => (e (B.inv (p, q))).2) Q)
    (hJ : ContDiffOn ℝ ∞ (fun v =>
      paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) v /
        paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) 0) U)
    (hJpos : ∀ v ∈ U, 0 <
      paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) v /
        paramDensity g (fun w => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p w)) 0)
    (hΦQ : MapsTo (fun v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) U Q)
    (hΨU : MapsTo (fun q => (e (B.inv (p, q))).2) Q U) (k : ℕ) :
    EqOn (B.heatParametrixCoefficientInTrivialization e k p)
      (heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
        (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k) Q := by
  let L : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ p hp).symm
  let Φ : E → M := fun v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)
  let Ψ : M → E := fun q => (e (B.inv (p, q))).2
  let J : E → ℝ := fun v => paramDensity g Φ v / paramDensity g Φ 0
  let Φ₀ : E → M := (B.fixed p).hom
  let Ψ₀ : M → E := (B.fixed p).inv
  let J₀ : E → ℝ := fun v => paramDensity g Φ₀ v / paramDensity g Φ₀ 0
  have hΦeq : Φ = Φ₀ ∘ L := by
    funext v
    exact congrArg (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p)
      ((congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hp) v).symm)
  have hΦ₀diff (v : E) : MDifferentiableAt 𝓘(ℝ, E) I Φ₀ v :=
    (Intrinsic.intrinsicFiber_smooth g hEnorm p).contMDiffAt.mdifferentiableAt (by simp)
  have hJeq : J = J₀ ∘ L := by
    funext v
    change paramDensity g Φ v / paramDensity g Φ 0 = _
    rw [hΦeq]
    exact Analysis.Integration.Measure.paramDensity_ratio_comp_continuousLinearEquiv g L (hΦ₀diff _) (hΦ₀diff 0)
  have hΨeq : EqOn Ψ (L.symm ∘ Ψ₀) Q := by
    intro q hq
    have htotal : B.inv (p, q) =
        (⟨p, show TangentSpace I p from (B.inv (p, q)).snd⟩ : TangentBundle I M) := by
      apply TotalSpace.ext (B.proj_eq (hQB q hq))
      exact heq_of_eq rfl
    change (e (B.inv (p, q))).2 = L.symm (Ψ₀ q)
    rw [htotal, e.apply_eq_prod_continuousLinearEquivAt ℝ p hp]
    rfl
  have heq := heatParametrixCoefficientInCoordinates_congrOn g hU hstar hQ
    hΦ hΨ hΦQ hΨU hJ hJpos (fun _ _ => rfl) hΨeq (fun _ _ => rfl) k
  intro q hq
  change heatParametrixCoefficientInCoordinates g Φ Ψ J k q = _
  rw [heq hq]
  change heatParametrixCoefficientInCoordinates g Φ (L.symm ∘ Ψ₀) J k q = _
  rw [hΦeq, hJeq]
  exact congrFun (heatParametrixCoefficientInCoordinates_comp_linearEquiv g
    Φ₀ Ψ₀ J₀ L.toLinearEquiv k) q

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem exists_heatParametrixCoefficientInTrivialization_eqOn_fixed
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hc : c ∈ e.baseSet) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, EqOn (fun z : M × M => B.heatParametrixCoefficientInTrivialization e k z.1 z.2)
        (fun z : M × M => heatParametrixCoefficientInCoordinates g
          (B.fixed z.1).hom (B.fixed z.1).inv
          (fun v => paramDensity g (B.fixed z.1).hom v /
            paramDensity g (B.fixed z.1).hom 0) k z.2) V := by
  let Φ : M → E → M := fun p v => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (e.symmL ℝ p v)
  let Ψ : M → M → E := fun p q => (e (B.inv (p, q))).2
  let J : M → E → ℝ := fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0
  obtain ⟨W, hW, _, hWzero, hJpos, hJ⟩ :=
    Comparison.Volume.exists_contMDiffOn_paramDensity_ratio_expMapIntrinsic_trivialization g hEnorm e
  change ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) W at hJ
  obtain ⟨S, hS, hcS, r, hr, V, hV, hcV, hVB, hT, hTB, hRe,
      hF, hR, hFV, hRT, hleft, hright⟩ :=
    B.exists_ball_trivialization_domain e hc hW (hWzero c hc)
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro k z hz
  let p := z.1
  let Q : Set M := (fun q => (p, q)) ⁻¹' V
  have hQ : IsOpen Q := hV.preimage (continuous_const.prodMk continuous_id)
  have hpS : p ∈ S := (hRT hz).1
  have hp : p ∈ e.baseSet :=
    e.mem_target.mp (hT (show (p, (0 : E)) ∈ S ×ˢ Metric.ball (0 : E) r from
      ⟨hpS, Metric.mem_ball_self hr⟩)).2
  have hΦp : ContMDiffOn 𝓘(ℝ, E) I ∞ (Φ p) (Metric.ball (0 : E) r) := by
    exact contMDiff_snd.comp_contMDiffOn
      (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun v hv => ⟨hpS, hv⟩))
  have hΨp : ContMDiffOn I 𝓘(ℝ, E) ∞ (Ψ p) Q := by
    have hpair : ContMDiffOn I (I.prod I) ∞ (fun q : M => (p, q)) Q :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    have hread : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun q => (p, Ψ p q)) Q :=
      hR.comp hpair (fun _ hq => hq)
    have h := contMDiff_snd.comp_contMDiffOn hread
    exact h
  have hJp : ContDiffOn ℝ ∞ (J p) (Metric.ball (0 : E) r) := by
    have hpair : ContMDiffOn 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) ∞
        (fun v : E => (p, v)) (Metric.ball (0 : E) r) :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (J p) (Metric.ball (0 : E) r) :=
      hJ.comp (s := Metric.ball (0 : E) r) (f := fun v : E => (p, v)) hpair
        (fun v hv => (hT ⟨hpS, hv⟩).1)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  exact heatParametrixCoefficientInTrivialization_eqOn_fixed_of_domain B e hp
    Metric.isOpen_ball ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) hQ
    (fun _ hq => hVB hq) hΦp hΨp hJp (fun v hv => hJpos (p, v) (hT ⟨hpS, hv⟩).1)
    (fun v hv => hFV (x := (p, v)) ⟨hpS, hv⟩)
    (fun q hq => (hRT (x := (p, q)) hq).2) k hz

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem exists_contMDiffOn_heatParametrixCoefficientInCoordinates_fixed_prod
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : M × M => heatParametrixCoefficientInCoordinates g
          (B.fixed z.1).hom (B.fixed z.1).inv
          (fun v => paramDensity g (B.fixed z.1).hom v /
            paramDensity g (B.fixed z.1).hom 0) k z.2) V := by
  let e := trivializationAt E (TangentSpace I) c
  have hc : c ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) c
  obtain ⟨V, hV, hcV, hVB, heq⟩ :=
    B.exists_heatParametrixCoefficientInTrivialization_eqOn_fixed e hc
  obtain ⟨W, hW, hcW, _, hs⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInTrivialization_prod e hc
  refine ⟨V ∩ W, hV.inter hW, ⟨hcV, hcW⟩, inter_subset_left.trans hVB, ?_⟩
  intro k
  exact ((hs k).mono inter_subset_right).congr (fun z hz => (heq k hz.1).symm)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem exists_contMDiffOn_laplacian_heatParametrixCoefficientInCoordinates_fixed_prod
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ k : ℕ, ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : M × M => laplacian (leviCivitaConnection g) g
          (heatParametrixCoefficientInCoordinates g (B.fixed z.1).hom (B.fixed z.1).inv
            (fun v => paramDensity g (B.fixed z.1).hom v /
              paramDensity g (B.fixed z.1).hom 0) k) z.2) V := by
  obtain ⟨V, hV, hcV, hVB, hs⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInCoordinates_fixed_prod
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro k
  let a : M → M → ℝ := fun p q => heatParametrixCoefficientInCoordinates g
    (B.fixed p).hom (B.fixed p).inv
    (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k q
  have ha : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry a) V := hs k
  exact contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := I) (f := a) g hV ha

end DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch
end
end

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch

open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem exists_heatParametrixCoefficientInCoordinates_fixed_compact_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) :
    ∃ V : Set (M × M), IsOpen V ∧ (c, c) ∈ V ∧ V ⊆ B.dom ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ χ →
      ∀ k : ℕ, ∀ K : Set (M × M), IsCompact K → K ⊆ V →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
          |heatParametrixCoefficientInCoordinates g (B.fixed z.1).hom (B.fixed z.1).inv
            (fun v => paramDensity g (B.fixed z.1).hom v /
              paramDensity g (B.fixed z.1).hom 0) k z.2| ≤ C ∧
          |laplacian (leviCivitaConnection g) g
            (heatParametrixCoefficientInCoordinates g (B.fixed z.1).hom (B.fixed z.1).inv
              (fun v => paramDensity g (B.fixed z.1).hom v /
                paramDensity g (B.fixed z.1).hom 0) k) z.2| ≤ C ∧
          |g.inner z.2 (gradientFun g χ z.2)
            (gradientFun g (heatParametrixCoefficientInCoordinates g
              (B.fixed z.1).hom (B.fixed z.1).inv
              (fun v => paramDensity g (B.fixed z.1).hom v /
                paramDensity g (B.fixed z.1).hom 0) k) z.2)| ≤ C ∧
          |g.inner z.2 (gradientFun g χ z.2)
            (gradientFun g (Inverse.branchEnergy g (B.fixed z.1)) z.2)| ≤ C := by
  obtain ⟨V, hV, hcV, hVB, ha⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInCoordinates_fixed_prod
  refine ⟨V, hV, hcV, hVB, ?_⟩
  intro χ hχ k K hK hKV
  let a : M → M → ℝ := fun p q => heatParametrixCoefficientInCoordinates g
    (B.fixed p).hom (B.fixed p).inv
    (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k q
  let l : M × M → ℝ := fun z => laplacian (leviCivitaConnection g) g (a z.1) z.2
  let b : M × M → ℝ := fun z =>
    g.inner z.2 (gradientFun g χ z.2) (gradientFun g (a z.1) z.2)
  let d : M × M → ℝ := fun z =>
    g.inner z.2 (gradientFun g χ z.2) (gradientFun g (Inverse.branchEnergy g (B.fixed z.1)) z.2)
  have has : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry a) V := ha k
  have hls : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ l V :=
    contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := I) (f := a) g hV has
  have hχs : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M => χ z.2) V :=
    hχ.comp_contMDiffOn contMDiffOn_snd
  have hbs : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ b V :=
    contMDiffOn_inner_gradient_prod_of_isOpen (IP := I) (f := fun _ => χ) (h := a)
      g hV hχs has
  have hds : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ d V :=
    contMDiffOn_inner_gradient_prod_of_isOpen (IP := I) (f := fun _ => χ)
      (h := fun p => Inverse.branchEnergy g (B.fixed p)) g hV hχs
      (B.contMDiffOn_branchEnergy_fixed.mono hVB)
  let F : M × M → ℝ := fun z => |a z.1 z.2| + |l z| + |b z| + |d z|
  have hF : ContinuousOn F K :=
    (((has.continuousOn.abs.add hls.continuousOn.abs).add hbs.continuousOn.abs).add
      hds.continuousOn.abs).mono hKV
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz
  have hCF : |F z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z hz
  have hb : F z ≤ max C 0 := (le_abs_self (F z)).trans
    (hCF.trans (le_max_left C 0))
  change |a z.1 z.2| ≤ _ ∧ |l z| ≤ _ ∧ |b z| ≤ _ ∧ |d z| ≤ _
  dsimp only [F] at hb
  have h0 := abs_nonneg (a z.1 z.2)
  have h1 := abs_nonneg (l z)
  have h2 := abs_nonneg (b z)
  have h3 := abs_nonneg (d z)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch
