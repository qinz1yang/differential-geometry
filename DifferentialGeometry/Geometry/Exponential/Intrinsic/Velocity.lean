module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.CompactTrajectory
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Continuity

open DifferentialGeometry.Geometry.Geodesic.Equation

@[expose] public section


noncomputable section

open Set Filter Topology Metric Bundle Manifold Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic




open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
def intrinsicVelocityLift
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (s : ℝ) : TangentBundle I M :=
  ⟨Geodesic.intrinsicGeodesic (I := I) g hEnorm p v s,
    (mfderiv 𝓘(ℝ, ℝ) I (Geodesic.intrinsicGeodesic (I := I) g hEnorm p v) s :
      ℝ →L[ℝ] TangentSpace I (Geodesic.intrinsicGeodesic (I := I) g hEnorm p v s)) 1⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[simp] theorem velocityLift_proj
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (s : ℝ) :
    (intrinsicVelocityLift (I := I) g hEnorm p v s).proj =
      Geodesic.intrinsicGeodesic (I := I) g hEnorm p v s := rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[simp] theorem velocityLift_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    intrinsicVelocityLift (I := I) g hEnorm p v 0 =
      (⟨p, v⟩ : TangentBundle I M) := by
  apply TotalSpace.ext
  · exact Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p v
  · apply heq_of_eq
    exact Geodesic.intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem lift_isIntegral
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    IsMIntegralCurve (intrinsicVelocityLift (I := I) g hEnorm p v)
      (geodesicVectorField (I := I) g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveAt]
  intro t
  let gamma : ℝ → M := Geodesic.intrinsicGeodesic (I := I) g hEnorm p v
  obtain ⟨f, hfproj_t, hf, hproj⟩ :=
    Geodesic.intrinsicGeodesic_hasGeodesicEquationAt_to_lift (I := I) g
      (Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v)
      (Geodesic.intrinsicGeodesic_continuous (I := I) g hEnorm p v) t
  let alpha : M := gamma t
  have ht_source : (f t).proj ∈ (chartAt H alpha).source := by
    rw [hfproj_t]
    exact mem_chart_source H alpha
  have hproj_cont : ContinuousAt (fun s => (f s).proj) t :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hf.continuousAt
  have hsrc : ∀ᶠ s in nhds t, (f s).proj ∈ (chartAt H alpha).source :=
    hproj_cont.preimage_mem_nhds ((chartAt H alpha).open_source.mem_nhds ht_source)
  obtain ⟨S, hS, hfS⟩ := isMIntegralCurveAt_iff.mp hf
  obtain ⟨O, hOS, hOopen, htO⟩ := _root_.mem_nhds_iff.mp hS
  have hO : O ∈ nhds t := hOopen.mem_nhds htO
  have hf_eq_lift : f =ᶠ[nhds t]
      intrinsicVelocityLift (I := I) g hEnorm p v := by
    filter_upwards [hO, hproj, hsrc, hproj.eventually_nhds]
      with s hsO hsproj hfsrc hsproj_nhds
    have hf_at_s : IsMIntegralCurveAt f
        (geodesicVectorFieldChart (I := I) g alpha) s :=
      (hfS.mono hOS).isMIntegralCurveAt (hOopen.mem_nhds hsO)
    have hvel := hf_at_s.mfderiv_proj_one (I := I) hfsrc
    have hmf := Filter.EventuallyEq.mfderiv_eq
      (I := 𝓘(ℝ, ℝ)) (I' := I) hsproj_nhds
    rw [intrinsicVelocityLift]
    apply TotalSpace.ext hsproj.symm
    apply heq_of_eq
    rw [← hvel]
    exact congrArg (fun L => L 1) hmf.symm
  have hf_global : IsMIntegralCurveAt f (geodesicVectorField (I := I) g) t := by
    rw [IsMIntegralCurveAt] at hf ⊢
    filter_upwards [hf, hsrc] with s hs hfsrc
    rw [Geodesic.Flow.geodesicVectorFieldChart_eq_geodesicVectorField (I := I) g alpha hfsrc] at hs
    exact hs
  rw [IsMIntegralCurveAt] at hf_global ⊢
  filter_upwards [hf_global, hf_eq_lift, hf_eq_lift.eventually_nhds]
    with s hs_int hs_eq hs_eq_nhds
  rw [← hs_eq]
  refine hs_int.congr_of_eventuallyEq ?_
  filter_upwards [hs_eq_nhds] with u hu
  exact hu.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem velocityLift_one
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g) :
    ContMDiff I.tangent I.tangent ∞
      (fun u : TangentBundle I M =>
        intrinsicVelocityLift (I := I) g hEnorm u.proj u.snd 1) := by
  have hslice :=
    DifferentialGeometry.Analysis.ODE.flow_slice_smooth
      (I := I.tangent) (v := geodesicVectorField (I := I) g)
      (Geodesic.Flow.contMDiff_geodesicVectorField (I := I) g)
      (D := Set.univ) isOpen_univ (a := (-1 : ℝ)) (b := 2) (t₀ := 0)
      (by norm_num)
      (F := fun u t => intrinsicVelocityLift (I := I) g hEnorm u.proj u.snd t)
      (by
        intro u _
        simp)
      (by
        intro u _
        exact (lift_isIntegral (I := I) g hEnorm u.proj u.snd).continuous.continuousOn)
      (by
        intro u _ t _
        exact lift_isIntegral (I := I) g hEnorm u.proj u.snd t)
  exact contMDiffOn_univ.mp (hslice 1 (by norm_num))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicExp_smooth
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g) :
    ContMDiff I.tangent I ∞
      (fun u : TangentBundle I M =>
        Geodesic.expMapIntrinsic (I := I) g hEnorm u.proj u.snd) := by
  have hproj : ContMDiff I.tangent I ∞
      (fun u : TangentBundle I M =>
        (intrinsicVelocityLift (I := I) g hEnorm u.proj u.snd 1).proj) :=
    (contMDiff_proj (TangentSpace I)).comp (velocityLift_one (I := I) g hEnorm)
  simpa only [velocityLift_proj, Geodesic.expMapIntrinsic_def] using hproj

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicFiber_smooth
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ContMDiff 𝓘(ℝ, E) I ∞
      (fun v : E => Geodesic.expMapIntrinsic (I := I) g hEnorm p
        (show TangentSpace I p from v)) := by
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := by
    change p ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have hpair : ContMDiff 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) ∞
      (fun v : E => (p, v)) := contMDiff_const.prodMk contMDiff_id
  have hmaps : ∀ v : E, (p, v) ∈ e.target := by
    intro v
    rw [Bundle.Trivialization.target_eq]
    exact ⟨hp, Set.mem_univ _⟩
  have hsymm : ContMDiff 𝓘(ℝ, E) I.tangent ∞
      (fun v : E => e.toOpenPartialHomeomorph.symm (p, v)) := by
    apply contMDiffOn_univ.mp
    exact e.contMDiffOn_symm.comp hpair.contMDiffOn (fun v _ => hmaps v)
  have heq : (fun v : E => e.toOpenPartialHomeomorph.symm (p, v)) =
      (fun v : E => (⟨p, v⟩ : TangentBundle I M)) := by
    funext v
    have hsrc : (⟨p, v⟩ : TangentBundle I M) ∈ e.source := by
      rw [e.mem_source]
      exact hp
    have heval : e.toOpenPartialHomeomorph (⟨p, v⟩ : TangentBundle I M) = (p, v) := by
      apply Prod.ext
      · rfl
      · exact Geodesic.Maximal.chartFiberCoord_mk_self (I := I) p v
    rw [← heval]
    exact e.left_inv hsrc
  have htotal : ContMDiff 𝓘(ℝ, E) I.tangent ∞
      (fun v : E => (⟨p, v⟩ : TangentBundle I M)) := by
    rw [← heq]
    exact hsymm
  with_unfolding_all exact (intrinsicExp_smooth (I := I) g hEnorm).comp htotal

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicVar_smooth
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (x w : E) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ =>
        Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from x + q.1 • w) q.2) := by
  let launch : ℝ × ℝ → E := fun q => q.2 • (x + q.1 • w)
  have hlaunch : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ launch :=
    contMDiff_snd.smul (contMDiff_const.add (contMDiff_fst.smul contMDiff_const))
  have htotal : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : ℝ × ℝ =>
        (⟨p, launch q⟩ : TangentBundle I M)) := by
    let e := trivializationAt E (TangentSpace I) p
    have hp : p ∈ e.baseSet := by
      change p ∈ (trivializationAt E (TangentSpace I) p).baseSet
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H p
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, E)) ∞ (fun q : ℝ × ℝ => (p, launch q)) :=
      contMDiff_const.prodMk hlaunch
    have hmaps : ∀ q : ℝ × ℝ, (p, launch q) ∈ e.target := by
      intro q
      rw [Bundle.Trivialization.target_eq]
      exact ⟨hp, Set.mem_univ _⟩
    have hsymm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
        (fun q : ℝ × ℝ => e.toOpenPartialHomeomorph.symm (p, launch q)) := by
      apply contMDiffOn_univ.mp
      exact e.contMDiffOn_symm.comp hpair.contMDiffOn (fun q _ => hmaps q)
    have heq : (fun q : ℝ × ℝ => e.toOpenPartialHomeomorph.symm (p, launch q)) =
        (fun q : ℝ × ℝ => (⟨p, launch q⟩ : TangentBundle I M)) := by
      funext q
      have hsrc : (⟨p, launch q⟩ : TangentBundle I M) ∈ e.source := by
        rw [e.mem_source]
        exact hp
      have heval : e.toOpenPartialHomeomorph (⟨p, launch q⟩ : TangentBundle I M) =
          (p, launch q) := by
        apply Prod.ext
        · rfl
        · exact Geodesic.Maximal.chartFiberCoord_mk_self (I := I) p (launch q)
      rw [← heval]
      exact e.left_inv hsrc
    rw [← heq]
    exact hsymm
  have hcomp := (intrinsicExp_smooth (I := I) g hEnorm).comp htotal
  have heq :
      ((fun u : TangentBundle I M => Geodesic.expMapIntrinsic (I := I) g hEnorm u.proj u.snd) ∘
          (fun q : ℝ × ℝ => (⟨p, launch q⟩ : TangentBundle I M))) =
        (fun q : ℝ × ℝ =>
          Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from x + q.1 • w) q.2) := by
    funext q
    change Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from launch q) 1 =
      Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from x + q.1 • w) q.2
    with_unfolding_all
      exact Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
        (show TangentSpace I p from x + q.1 • w) q.2
  rw [heq] at hcomp
  exact hcomp




end DifferentialGeometry.Geometry.Exponential.Intrinsic

end
