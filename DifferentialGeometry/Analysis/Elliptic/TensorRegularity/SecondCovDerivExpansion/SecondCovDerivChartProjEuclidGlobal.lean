module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.LocalCongruence
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Chart

private def secondCovDerivChartGlobalGradCorrectionCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (if m = l then
      CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
     else 0) +
    (if m = k then
      CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
     else 0)

private def secondCovDerivChartGlobalValueCorrectionCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l Idx I' Jdx J' y +
    ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
      CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
        CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 I' p.2 J' y

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma GlobalCorrection_eu_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold secondCovDerivChartGlobalGradCorrectionCoeff
  have h1 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        if m = l then
          CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
        else 0)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    by_cases h : m = l
    · simp only [h, ite_true]
      exact CovDeriv.secondCovDerivLowerOrderGradCoeff_contDiffOn
        (I := I) (M := M) g r s α k Idx I' Jdx J'
    · simp only [h, ite_false]
      exact contDiffOn_const
  have h2 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        if m = k then
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
        else 0)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    by_cases h : m = k
    · simp only [h, ite_true]
      exact CovDeriv.covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α l Idx I' Jdx J'
    · simp only [h, ite_false]
      exact contDiffOn_const
  exact h1.add h2

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma GlobalCorrection0_eu_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J')
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold secondCovDerivChartGlobalValueCorrectionCoeff
  have h1 : ContDiffOn ℝ ∞
      (CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l Idx I' Jdx J')
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    CovDeriv.secondCovDerivLowerOrderValueCoeff_contDiffOn
      (I := I) (M := M) g r s α k l Idx I' Jdx J'
  have h2 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 I' p.2 J' y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    refine ContDiffOn.sum (fun p _ => ?_)
    exact (CovDeriv.covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α l Idx p.1 Jdx p.2).mul
      (CovDeriv.covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α k p.1 I' p.2 J')
  exact h1.add h2

private def packageAsCcG
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    SmoothCcTensor g r s where
  toSection := S
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma packageAsCcG_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    (packageAsCcG (I := I) (M := M) g r s S).toSection = S := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chartPushedRaw_S_k_packed_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                       fun b : M => TensorRSSpace r s I b⟯,
    ∃ V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen V ∧
      V ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α ∧
      (toEuclidean (E := E)) ((extChartAt I α) b₀) ∈ V ∧
      (∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        Set.EqOn
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (packageAsCcG (I := I) (M := M) g r s S_k_ext) α Idx Jdx))
          (CovDeriv.covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx) V) ∧
      ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b₀ =
        (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (fun y : M =>
          (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) b₀) := by
  classical
  let _ : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  obtain ⟨S_k_ext, U, hU_open, hb₀_U, hU_sub_good, hU_eq⟩ :=
    covApply_covRS_chartBasis_globalSmoothExtension
      (I := I) (M := M) g r s α T₀ k (b₀ := b₀) hb₀
  set V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α ∩
      {y | (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ U} with hV_def
  have hchartT_open : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcont_te : Continuous
      ((toEuclidean (E := E)).symm :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E) :=
    (toEuclidean (E := E)).symm.continuous
  have hcont_extsymm :
      ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
    continuousOn_extChartAt_symm α
  have hmap_target : MapsTo
      ((toEuclidean (E := E)).symm)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have hyz : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply _
    rw [hyz]; exact hz_target
  have hcont_comp :
      ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    hcont_extsymm.comp hcont_te.continuousOn hmap_target
  have hV_open : IsOpen V := hcont_comp.isOpen_inter_preimage hchartT_open hU_open
  have hV_sub : V ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := fun y hy => hy.1
  have hb₀_good : b₀ ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb₀_U
  have hb₀_source : b₀ ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb₀_good
  have hb₀_target : (extChartAt I α) b₀ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb₀_source
  have hb₀_V : (toEuclidean (E := E)) ((extChartAt I α) b₀) ∈ V := by
    refine ⟨⟨(extChartAt I α) b₀, hb₀_target, rfl⟩, ?_⟩
    change (extChartAt I α).symm
        ((toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) ((extChartAt I α) b₀))) ∈ U
    rw [(toEuclidean (E := E)).symm_apply_apply, (extChartAt I α).left_inv hb₀_source]
    exact hb₀_U
  refine ⟨S_k_ext, V, hV_open, hV_sub, hb₀_V, ?_, ?_⟩
  · intro Idx Jdx y hy
    have hy_target : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := hy.1
    set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
    have hb_U : b ∈ U := hy.2
    have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb_U
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_target]
    rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
    rw [CovDeriv.covDerivComponentEuclid_def]
    change tensorChartComponentProjection (E := E) r s Idx Jdx
        (tensorTrivProj (I := I) (M := M) g r s
          (packageAsCcG (I := I) (M := M) g r s S_k_ext) α b) =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          (chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b))
    change tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection b)) =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          (chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b))
    apply congrArg (tensorChartComponentProjection (E := E) r s Idx Jdx)
    apply congrArg
      ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b)
    rw [packageAsCcG_toSection]
    have hStep_BTCi :
        (S_k_ext : Π b' : M, TensorRSSpace r s I b') b =
        covApply
          (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection b := hU_eq b hb_U
    change (S_k_ext : Π b' : M, TensorRSSpace r s I b') b =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b
    rw [hStep_BTCi, covApply_apply]
    have hCovDerivAt :
        (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun T₀.toSection b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b) =
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T₀ b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)) := by
      rw [CovariantGradient.tensorCovDerivAt_def]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [hCovDerivAt]
    exact CovDeriv.tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s T₀ α k (b := b) hb_good
  · set cov := TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
      (leviCivitaConnection (I := I) g) with hcov_def
    set σ : Π y : M, TensorRSSpace r s I y :=
      covApply cov (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection with hσ_def
    set σ' : Π y : M, TensorRSSpace r s I y :=
      fun y : M => (S_k_ext : Π y' : M, TensorRSSpace r s I y') y with hσ'_def
    have hagree : ∀ᶠ y in 𝓝 b₀, σ y = σ' y := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hb₀_U) (fun y hy_U => ?_)
      have hSk_y :
          (S_k_ext : Π y' : M, TensorRSSpace r s I y') y =
            covApply cov (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection y :=
        hU_eq y hy_U
      change covApply cov (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection y =
          (S_k_ext : Π y' : M, TensorRSSpace r s I y') y
      exact hSk_y.symm
    have hσ'_total_smooth :
        ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) :=
      S_k_ext.contMDiff
    have hσ'_total_mdiff :
        MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) b₀ :=
      (hσ'_total_smooth b₀).mdifferentiableAt (by simp)
    have htotal_agree :
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ y)) =ᶠ[𝓝 b₀]
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) := by
      exact hagree.mono (fun y hy =>
        congrArg (TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y) hy)
    have hσ_total_mdiff :
        MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ y)) b₀ :=
      (htotal_agree.mdifferentiableAt_iff (𝕜 := ℝ) (I := I)
        (I' := I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))).mpr hσ'_total_mdiff
    have hcov_local : cov.toFun σ b₀ = cov.toFun σ' b₀ :=
      tensorRSCovariantDerivative_congr_of_eventuallyEq
        (I := I) (M := M) g r s
        (σ := σ) (σ' := σ') (x := b₀) hagree hσ_total_mdiff hσ'_total_mdiff
    have hσ'_eq_packed :
        σ' = (fun y : M => (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) := rfl
    rw [hσ'_eq_packed] at hcov_local
    exact hcov_local

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma LHS_eq_covDerivComponentEuclid_S_k_packed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                     fun b : M => TensorRSSpace r s I b⟯)
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hcov_agree :
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
      (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b =
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
      (fun y : M =>
        (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) b) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b))) =
      CovDeriv.covDerivComponentEuclid (I := I) (M := M) g r s α
          (packageAsCcG (I := I) (M := M) g r s S_k_ext) l Idx Jdx
          ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  let _ : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  set S_k_packed : SmoothCcTensor g r s :=
    packageAsCcG (I := I) (M := M) g r s S_k_ext with hS_k_packed_def
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hcov_local_at_v :
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) =
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) := by
    rw [hcov_agree]
  rw [hcov_local_at_v]
  have hcov_tensor :
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)) := by
    rw [CovariantGradient.tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcov_tensor]
  have hcov_chart :
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)) =
      chartTensorRSCovariantDerivative (I := I) r s g α S_k_packed.toSection
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l) b :=
    CovDeriv.tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s S_k_packed α l (b := b) hb_good
  rw [hcov_chart]
  rw [CovDeriv.covDerivComponentEuclid_def]
  have hsymm_te :
      (toEuclidean (E := E)).symm
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
        (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  rw [hsymm_te, hleft_inv]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E)) :
    ∃ (GlobalCorrection : (Fin r → Fin (Module.finrank ℝ E)) →
                     (Fin s → Fin (Module.finrank ℝ E)) →
                     Fin (Module.finrank ℝ E) →
                     EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (GlobalCorrection0 : (Fin r → Fin (Module.finrank ℝ E)) →
                      (Fin s → Fin (Module.finrank ℝ E)) →
                      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' m, ContDiffOn ℝ ∞ (GlobalCorrection I' J' m)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (GlobalCorrection0 I' J')
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M}, b ∈ chartLeviCivitaGoodSet (I := I) α →
        tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g)).toFun
                (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g))
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b))) =
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
            ((toEuclidean (E := E)) ((extChartAt I α) b)) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
            GlobalCorrection I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            GlobalCorrection0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
              Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  refine ⟨secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx,
          secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx,
          ?_, ?_, ?_⟩
  · intro I' J' m
    exact GlobalCorrection_eu_contDiffOn (I := I) (M := M) g r s α k l Idx Jdx I' J' m
  · intro I' J'
    exact GlobalCorrection0_eu_contDiffOn (I := I) (M := M) g r s α k l Idx Jdx I' J'
  · intro T₀ b hb_good
    set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
    have hb_source : b ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
    have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hb_source
    have hy_target : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
      ⟨(extChartAt I α) b, hb_target, rfl⟩
    obtain ⟨S_k_ext, V, hV_open, hV_sub, hb_V, hVeqOn, hcov_agree⟩ :=
      chartPushedRaw_S_k_packed_eqOn (I := I) (M := M) g r s α T₀ k
        (b₀ := b) hb_good
    set S_k_packed : SmoothCcTensor g r s :=
      packageAsCcG (I := I) (M := M) g r s S_k_ext with hS_k_packed_def
    have hy_V : y ∈ V := hb_V
    rw [LHS_eq_covDerivComponentEuclid_S_k_packed
      (I := I) (M := M) g r s α T₀ k l Idx Jdx S_k_ext hb_good hcov_agree]
    rw [CovDeriv.covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α S_k_packed l Idx Jdx
      hy_target]
    dsimp only
    rw [CovDeriv.euclidPartial_eqOn_of_eqOn_open (E := E) V hV_open _ _
      (hVeqOn Idx Jdx) l hy_V]
    rw [CovDeriv.covDerivComponent_second_eq_iteratedFDeriv_add_lowerOrder
      (I := I) (M := M) g r s α T₀ k l Idx Jdx hy_target]
    have hLOterm_expand :
        CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s S_k_packed α l Idx Jdx y =
          ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) := by
      rw [CovDeriv.covDerivLowerOrderTerm_def]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α p.1 p.2) hy_target]
      have hS_eq_T₀ := hVeqOn p.1 p.2 hy_V
      rw [hS_eq_T₀]
      rw [CovDeriv.covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α T₀ k p.1 p.2 hy_target]
    rw [hLOterm_expand]
    have hExpand :
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y
              + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) =
          (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y)
          + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact mul_add _ _ _
    rw [hExpand]
    have hInnerLO :
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y *
                Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [CovDeriv.covDerivLowerOrderTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [← Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) hy_target]
    rw [hInnerLO]
    have hraw_eq : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) ×
                          (Fin s → Fin (Module.finrank ℝ E))),
        CovDeriv.rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2 y =
          Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y := by
      intro p
      exact CovDeriv.rawComponentEuclid_eqOn_chartPushed
        (I := I) (M := M) g r s α T₀ p.1 p.2 hy_target
    have hraw_partial_eq : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) ×
                                  (Fin s → Fin (Module.finrank ℝ E))),
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (CovDeriv.rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2) y =
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y := by
      intro p
      exact CovDeriv.euclidPartial_rawComponentEuclid_eqOn
        (I := I) (M := M) g r s α T₀ l p.1 p.2 hy_target
    have hSecVal_rewrite :
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l
              Idx p.1 Jdx p.2 y *
            CovDeriv.rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2 y) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l
              Idx p.1 Jdx p.2 y *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hraw_eq p]
    have hSecGrad_rewrite :
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k
              Idx p.1 Jdx p.2 y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (CovDeriv.rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2) y) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k
              Idx p.1 Jdx p.2 y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hraw_partial_eq p]
    rw [hSecVal_rewrite, hSecGrad_rewrite]
    have hMSum : ∀ (I' : Fin r → Fin (Module.finrank ℝ E))
                  (J' : Fin s → Fin (Module.finrank ℝ E)),
        (∑ m : Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
      intro I' J'
      have hunfold : ∀ m,
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y =
          (if m = l then
            CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
          else 0) *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
          + (if m = k then
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
          else 0) *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        intro m
        unfold secondCovDerivChartGlobalGradCorrectionCoeff
        exact add_mul _ _ _
      rw [Finset.sum_congr rfl (fun m _ => hunfold m)]
      rw [Finset.sum_add_distrib]
      have hFirstSum :
          (∑ m : Fin (Module.finrank ℝ E),
            (if m = l then
              CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
            else 0) *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        rw [Finset.sum_eq_single (l : Fin (Module.finrank ℝ E))]
        · rw [ite_eq_left rfl]
        · intro m _ hml
          rw [ite_eq_right hml, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ l) h
      have hSecondSum :
          (∑ m : Fin (Module.finrank ℝ E),
            (if m = k then
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
            else 0) *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        rw [Finset.sum_eq_single (k : Fin (Module.finrank ℝ E))]
        · rw [ite_eq_left rfl]
        · intro m _ hmk
          rw [ite_eq_right hmk, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ k) h
      rw [hFirstSum, hSecondSum]
    have hMSum_total :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y)) := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      exact hMSum I' J'
    rw [hMSum_total]
    have hDoubleSum_to_pair :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y)) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y +
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y) := by
      rw [← Finset.sum_product']
      rfl
    rw [hDoubleSum_to_pair]
    rw [Finset.sum_add_distrib]
    have hGC0_total :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J'
            y *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y) =
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl (fun q _ => ?_)
      unfold secondCovDerivChartGlobalValueCorrectionCoeff
      rfl
    rw [hGC0_total]
    have hGC0_split :
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y =
        (∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y)
        + ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      exact add_mul _ _ _
    rw [hGC0_split]
    have hInnerLO_reindex :
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
            (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y *
                Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      exact mul_assoc _ _ _
    rw [hInnerLO_reindex]
    have hReassoc (d v g c w : ℝ) :
        d + v + g + (c + w) = d + (g + c) + (v + w) := by ring
    exact hReassoc _ _ _ _ _




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion

end
