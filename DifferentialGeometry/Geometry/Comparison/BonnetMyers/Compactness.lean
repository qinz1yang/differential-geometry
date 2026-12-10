module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Basic.Finite.Defs
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
public import DifferentialGeometry.Topology.Covering.Fiber.Equivalence

public section


noncomputable section

open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers





open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem isCompact_image_closedBall_under_expMapIntrinsic
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [PseudoEMetricSpace M]
    (g : SmoothRiemannianMetric I M)
    [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ} :
    IsCompact ((fun v => expMapIntrinsic (I := I) g hEnorm p v) ''
      Metric.closedBall (0 : TangentSpace I p) R) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : ProperSpace (TangentSpace I p) := FiniteDimensional.proper_real (TangentSpace I p)
  have hcompact : IsCompact (Metric.closedBall (0 : TangentSpace I p) R) :=
    isCompact_closedBall (0 : TangentSpace I p) R
  exact hcompact.image (expMapIntrinsic_continuous (I := I) g hEnorm p)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expMapIntrinsic_surjective_on_closedBall_of_ediam_le
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    [PseudoEMetricSpace M]
    (g : SmoothRiemannianMetric I M)
    [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : Metric.ediam (Set.univ : Set M) ≤ ENNReal.ofReal R) :
    (Set.univ : Set M) ⊆ (fun v => expMapIntrinsic (I := I) g hEnorm p v) ''
      Metric.closedBall (0 : TangentSpace I p) R := by
  intro y _
  obtain ⟨v, hv_exp, hv_len⟩ :=
    Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) g hEnorm p y
  refine ⟨v, ?_, hv_exp⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖v‖ = Real.sqrt (g.inner p v v) := by
    have hz := hEnorm p v
    rw [← ofReal_norm] at hz
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).mp hz
  have hedist : edist p y ≤ ENNReal.ofReal R :=
    le_trans
      (@Metric.edist_le_ediam_of_mem M Set.univ p y
        PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance
        (Set.mem_univ p) (Set.mem_univ y)) hdiam
  have hre : riemannianEDist I p y = edist p y := (IsRiemannianManifold.out (I := I) p y).symm
  rw [hnorm, hv_len, hre]
  calc (edist p y).toReal
      ≤ (ENNReal.ofReal R).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist
    _ = R := ENNReal.toReal_ofReal hR

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
protected theorem isCompact_univ
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    [PseudoEMetricSpace M]
    (g : SmoothRiemannianMetric I M)
    [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (hRic : RicciBoundedBelow (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * K))
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g) :
    IsCompact (Set.univ : Set M) := by
  let p : M := Classical.arbitrary M
  set R : ℝ := Real.pi / Real.sqrt K with hR_def
  have hR_nn : 0 ≤ R := by
    have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
    have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt K := Real.sqrt_nonneg K
    exact div_nonneg hpi_nn hsqrt_nn
  have hdiam : Metric.ediam (Set.univ : Set M) ≤ ENNReal.ofReal R :=
    bonnet_myers_diameter_of_ricci_bound (E := E) g hdim hK hRic hEnorm
  have hsurj :=
    expMapIntrinsic_surjective_on_closedBall_of_ediam_le (I := I) (E := E) g hEnorm p hR_nn hdiam
  have himg :=
    isCompact_image_closedBall_under_expMapIntrinsic (I := I) (E := E) g hEnorm p (R := R)
  exact himg.of_isClosed_subset isClosed_univ hsurj

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem bonnet_myers_compactSpace_of_ricci_bound
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    [PseudoEMetricSpace M]
    (g : SmoothRiemannianMetric I M)
    [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (hRic : RicciBoundedBelow (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * K))
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g) :
    CompactSpace M :=
  isCompact_univ_iff.mp (BonnetMyers.isCompact_univ (E := E) g hdim hK hRic hEnorm)
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem bonnet_myers_compactSpace_of_complete_metric
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (hRic : RicciBoundedBelow (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * K)) :
    CompactSpace M := by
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
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact bonnet_myers_compactSpace_of_ricci_bound (I := I) (M := M) g
    hdim hK hRic hEnorm



end DifferentialGeometry.Geometry.Comparison.BonnetMyers

section


noncomputable section

open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem bonnet_myers_finite_fundamentalGroup_of_ricci_bound
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
    [PseudoEMetricSpace M] [Inhabited M]
    [T2Space (TangentBundle I
      (DifferentialGeometry.Topology.Covering.UniversalCover M))]
    (g : SmoothRiemannianMetric I M)
    [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (hRic : RicciBoundedBelow (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * K))
    (hEnormBase : ∀ (xb : M) (v : TangentSpace I xb),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner xb v v)))
    (x : M) :
    Finite (FundamentalGroup M x) := by
  set UC := DifferentialGeometry.Topology.Covering.UniversalCover M
  set p :
      DifferentialGeometry.Topology.Covering.UniversalCover M → M :=
    DifferentialGeometry.Topology.Covering.UniversalCover.proj
  have hcov :
      IsCoveringMap
        (DifferentialGeometry.Topology.Covering.UniversalCover.proj :
          DifferentialGeometry.Topology.Covering.UniversalCover M → M) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.proj_isCoveringMap
  have hpcM : PathConnectedSpace M :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let gLift :
      SmoothRiemannianMetric I
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
      (I := I) g
  let hRB :
      Bundle.RiemannianBundle
        (fun (xt :
            DifferentialGeometry.Topology.Covering.UniversalCover M) ↦
          TangentSpace I xt) :=
    ⟨gLift.toRiemannianMetric⟩
  have hSCH : SecondCountableTopology H :=
    ModelWithCorners.secondCountableTopology I
  have hSCM : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  have hBasisLift : ∀ x' : DifferentialGeometry.Topology.Covering.UniversalCover M,
      DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity
        (I := I) gLift x' :=
    fun x' =>
      DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
        (I := I) gLift x'
  have hBasisBase : ∀ x : M,
      DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity
        (I := I) g x :=
    fun x =>
      DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
        (I := I) g x
  have hRicLift :
      RicciBoundedBelow (I := I) gLift (((Module.finrank ℝ E : ℝ) - 1) * K) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.ricciBoundedBelow_liftedMetric_of_base
      (I := I) (g := g) hRic hBasisLift hBasisBase
  have hRegularityUC :
      RegularSpace
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.uc_regularSpace
      (M := M) I
  have hEnormCover :
      ∀ (x' : DifferentialGeometry.Topology.Covering.UniversalCover M)
        (v : TangentSpace I x'),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gLift.inner x' v v)) := by
    intro x' v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    have hinner : (inner ℝ v v : ℝ) = gLift.inner x' v v := rfl
    rw [hinner]
  let hUCem :
      PseudoEMetricSpace
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.ucPseudoEMetricSpace
      (I := I) (M := M) gLift
  have hCRBcover :
      IsContinuousRiemannianBundle E
        (fun (x' :
            DifferentialGeometry.Topology.Covering.UniversalCover M) ↦
          TangentSpace I x') :=
    ⟨gLift.inner, gLift.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hRiemUC :
      IsRiemannianManifold I
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    instIsRiemannianManifold I
  have hCompUC :
      CompleteSpace
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.completeSpace_of_complete
      (I := I) (M := M) g hEnormBase hEnormCover
  have hT2TanCover :
      T2Space (TangentBundle I
        (DifferentialGeometry.Topology.Covering.UniversalCover M)) :=
    inferInstance
  have hCompactUC :
      CompactSpace
        (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
    bonnet_myers_compactSpace_of_ricci_bound (E := E) gLift hdim hK hRicLift hEnormCover
  have hFinFibre :
      Finite
        ((DifferentialGeometry.Topology.Covering.UniversalCover.proj :
            DifferentialGeometry.Topology.Covering.UniversalCover M → M)
          ⁻¹' {x}) :=
    DifferentialGeometry.Topology.Covering.UniversalCover.isCoveringMap_fibre_finite_of_compact
      hcov x
  obtain ⟨γ⟩ := PathConnectedSpace.joined (default : M) x
  let e' :
      ((DifferentialGeometry.Topology.Covering.UniversalCover.proj :
          DifferentialGeometry.Topology.Covering.UniversalCover M → M)
        ⁻¹' {x}) :=
    ⟨⟨x, Path.Homotopic.Quotient.mk γ⟩,
      by
        change
          (DifferentialGeometry.Topology.Covering.UniversalCover.proj
              (X := M)
              (⟨x, Path.Homotopic.Quotient.mk γ⟩ :
                DifferentialGeometry.Topology.Covering.UniversalCover M))
            = x
        rfl⟩
  have hEquiv :
      ((DifferentialGeometry.Topology.Covering.UniversalCover.proj :
          DifferentialGeometry.Topology.Covering.UniversalCover M → M)
        ⁻¹' {x})
        ≃ FundamentalGroup M x :=
    DifferentialGeometry.Topology.Covering.UniversalCover.fibreEquivFundamentalGroup
      hcov x e'
  exact Finite.of_equiv _ hEquiv
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem bonnet_myers_finite_fundamentalGroup_of_complete_metric
    {M : Type*}
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
    [Inhabited M]
    [T2Space (TangentBundle I
      (DifferentialGeometry.Topology.Covering.UniversalCover M))]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (hRic : RicciBoundedBelow (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * K))
    (x : M) :
    Finite (FundamentalGroup M x) := by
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
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact bonnet_myers_finite_fundamentalGroup_of_ricci_bound (I := I) (M := M) g
    hdim hK hRic hEnorm x




end DifferentialGeometry.Geometry.Comparison.BonnetMyers

end

end

end
