module

public import DifferentialGeometry.Topology.Covering.PathLiftingCriterion
public import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.Framed
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
  DifferentialGeometry.Geometry.Exponential.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] in
theorem framedExpMap_isLocalDiffeomorph_of_nonpos (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (hR : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (leviCivitaConnection (I := I) g)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x v Y Y) v ≤ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (framedExpMap (I := I) g p) := by
  have hdom : ∀ z : E, normalFrame (I := I) g p z ∈ expDomain (I := I) g p := fun z => by
    rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  rw [isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ]
  refine Smoothness.isLocalDiffeomorphOn_framedExpMap (I := I) g p isOpen_univ (fun z _ => hdom z) ?_
  intro z _
  rw [Smoothness.mfderiv_framedExpMap (I := I) g p (hdom z)]
  have hinj := ConjugatePoint.injective_mfderiv_expMap_of_curvature_upper_bound (I := I) g p
    (normalFrame (I := I) g p z) (hdom z) (κ := 0) (by positivity)
    (fun t _ v => by rw [zero_mul]; exact hR _ v _)
  exact hinj.comp (normalFrame (I := I) g p).injective

theorem framedExpMap_surjective [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    Surjective (framedExpMap (I := I) g p) := by
  intro q
  obtain ⟨v, hv, -⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing g hEnorm p q
  refine ⟨(normalFrame (I := I) g p).symm v, ?_⟩
  rw [framedExpMap_apply, ContinuousLinearEquiv.apply_symm_apply,
    Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
  exact hv

theorem framedExpMap_isCoveringMap_of_nonpos [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (hR : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (leviCivitaConnection (I := I) g)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x v Y Y) v ≤ 0) :
    IsCoveringMap (framedExpMap (I := I) g p) := by
  let F := framedExpMap (I := I) g p
  have hloc := framedExpMap_isLocalDiffeomorph_of_nonpos g hEnorm p hR
  have hlocU : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F univ :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mp hloc
  have hdom : ∀ z : E, normalFrame (I := I) g p z ∈ expDomain (I := I) g p := fun z => by
    rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  refine isCoveringMap_of_forall_smooth_path_lift (I := I) hloc.isLocalHomeomorph
    (framedExpMap_surjective g hEnorm p) ?_
  intro γ hγ z hz
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) := hγ.of_le (by simp)
  have hfin : Manifold.pathELength I γ 0 1 ≠ ⊤ := by
    rw [Comparison.Variation.Curve.pathELength_eq_arcLength_of_enorm_eq (I := I) g zero_le_one
      ((Comparison.Variation.Curve.integrableOn_sqrt_gInner_velocity_on_Icc_of_contMDiffOn (I := I) g zero_le_one hγ1).mono_set
        Ioo_subset_Icc_self) (fun t _ => hEnorm _ _)]
    exact ENNReal.ofReal_ne_top
  let L : ℝ := (Manifold.pathELength I γ 0 1).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hfence : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {η : ℝ → E},
      isLiftOn F γ univ z 0 t η → η t ∈ Metric.closedBall (0 : E) (‖z‖ + L) := by
    intro t ht η hη
    have hηcd : ContDiffOn ℝ 1 η (Icc 0 t) :=
      hη.contDiffOn hlocU (hγ1.mono (Icc_subset_Icc le_rfl ht.2))
    have hlen := GaussLemma.norm_sub_le_pathELength_framedExpMap g hEnorm p ht.1 hηcd
      (fun s _ => hdom (η s))
    have hcongr : Manifold.pathELength I (framedExpMap (I := I) g p ∘ η) 0 t =
        Manifold.pathELength I γ 0 t := by
      apply Manifold.pathELength_congr
      intro s hs
      exact (hη.2.2 s hs).2
    have hmono : Manifold.pathELength I γ 0 t ≤ Manifold.pathELength I γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    rw [hcongr, hη.2.1] at hlen
    have hle : ENNReal.ofReal (‖η t‖ - ‖z‖) ≤ ENNReal.ofReal L := by
      rw [ENNReal.ofReal_toReal hfin]
      exact hlen.trans hmono
    rw [ENNReal.ofReal_le_ofReal_iff hL] at hle
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  obtain ⟨η, hη⟩ := isLiftOn.exists_of_compact (F := F) (γ := γ) (U := univ) (e₀ := z)
    zero_le_one isOpen_univ hlocU hγ.continuousOn (mem_univ z) hz
    (isCompact_closedBall _ _) (subset_univ _) hfence
  exact ⟨η, hη.1, hη.2.1, fun t ht => (hη.2.2 t ht).2⟩

end DifferentialGeometry.Geometry.Exponential
