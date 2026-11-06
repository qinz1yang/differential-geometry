module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JointRegularity
public import DifferentialGeometry.Geometry.TensorField.Multilinear.BundleComp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
    [I.Boundaryless] in
theorem CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    (ι : V x ≃L[ℝ] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (S.base.rm04 t x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
  change IsAlgCurvForm (fun a b c d => S.base.rm04 t x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

theorem traceNormalizedCurvatureEndomorphism_pullback_contMDiffOnSpacetimeEndomorphism
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞)
      (fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
        (CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S t x (ι t x))) (J ×ˢ (Set.univ : Set M)) := by
  apply Bundle.ExteriorPower.contMDiffOnSpacetimeEndomorphism_traceNormalizedCurvatureEndomorphism F V _
    (fun t x => CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S t x (ι t x))
  exact ((contMDiffOn_regular_of_solution S hS).mono
    (Set.prod_mono hJD Set.Subset.rfl)).multilinear_bundle_comp (fun _ => hι)

omit [I.Boundaryless] in
theorem traceNormalizedCurvatureEndomorphism_pullback_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.carrier)
    (hι : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
        (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2
        (exteriorPower.traceNormalizedCurvatureEndomorphism
          ((S.base.rm04 p.1 p.2).compContinuousLinearMap
            (fun _ => (ι p.1 p.2).toContinuousLinearMap))
          (CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S p.1 p.2 (ι p.1 p.2))))
      (J ×ˢ (Set.univ : Set M)) := by
  have hTzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)) 0
      (fun p : ℝ × M => (⟨p.2, S.base.rm04 p.1 p.2⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I : M → Type _))))
      (J ×ˢ (Set.univ : Set M)) :=
    contMDiffOn_zero_iff.mpr ((continuousOn_carrier_of_solution S hS).mono
      (Set.prod_mono hJD Set.Subset.rfl))
  have hιzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) 0
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) :=
    contMDiffOn_zero_iff.mpr hι
  have hTpull := hTzero.multilinear_bundle_comp (fun _ => hιzero)
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  intro p hp
  exact (Bundle.ExteriorPower.contMDiffWithinAt_traceNormalizedCurvatureEndomorphism
    (I := I) F V 0 (by simp)
    (fun q : ℝ × M => (S.base.rm04 q.1 q.2).compContinuousLinearMap
      (fun _ => (ι q.1 q.2).toContinuousLinearMap))
    (fun q => CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S q.1 q.2 (ι q.1 q.2))
    (hTpull p hp)).continuousWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem exists_symmetric_endomorphism_sections_of_slices
    (R : ℝ → ∀ x, V x →L[ℝ] V x)
    {J K : Set ℝ} (hKJ : K ⊆ J)
    (hRslice : ∀ t ∈ J, ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (R t x)))
    (hRsym : ∀ t x, (R t x).toLinearMap.IsSymmetric)
    (hRspace : ContMDiffOnSpacetimeEndomorphism (I := I) (F := F) (V := V) (n := ∞)
      R (K ×ˢ (Set.univ : Set M)))
    (hRcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) (E := fun x => V x →L[ℝ] V x) p.2 (R p.1 p.2))
      (J ×ˢ (Set.univ : Set M))) :
    ∃ A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯,
      (∀ t ∈ J, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := F) (V := V) (n := ∞)
        (fun t x => A t x) (K ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' (F →L[ℝ] F) (E := fun x => V x →L[ℝ] V x) p.2 (A p.1 p.2))
        (J ×ˢ (Set.univ : Set M)) := by
  classical
  let A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯ :=
    fun t => if ht : t ∈ J then ⟨R t, hRslice t ht⟩ else 0
  have hAeq (t : ℝ) (ht : t ∈ J) (x : M) : A t x = R t x := by
    simp only [A, dite_eq_left ht, ContMDiffSection.coeFn_mk]
  have hAsym (t : ℝ) (x : M) : (A t x).toLinearMap.IsSymmetric := by
    by_cases ht : t ∈ J
    · rw [hAeq t ht x]
      exact hRsym t x
    · simp only [A, dite_eq_right ht, ContMDiffSection.coe_zero, Pi.zero_apply]
      exact LinearMap.IsSymmetric.zero
  refine ⟨A, hAeq, hAsym, ?_, ?_⟩
  · exact hRspace.congr (fun p hp => hAeq p.1 (hKJ hp.1) p.2)
  · exact hRcont.congr (fun p hp => congrArg
      (TotalSpace.mk' (F →L[ℝ] F) p.2) (hAeq p.1 hp.1 p.2))

theorem exists_traceNormalizedCurvatureEndomorphism_pullback_sections_on_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J K : Set ℝ} (hJD : J ⊆ D.carrier) (hKJ : K ⊆ J) (hKD : K ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
      (CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S t x (ι t x))
    ∃ A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
        (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯,
      (∀ t ∈ J, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
        (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞) (fun t x => A t x)
        (K ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
          (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2 (A p.1 p.2))
        (J ×ˢ (Set.univ : Set M)) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
    (CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S t x (ι t x))
  have hιslice (t : ℝ) (ht : t ∈ J) : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap) :=
    hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, Set.mem_univ x⟩)
  have hRslice (t : ℝ) (ht : t ∈ J) :
      ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)) ∞
        (fun x => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) x (R t x)) := by
    apply Bundle.ExteriorPower.contMDiff_traceNormalizedCurvatureEndomorphism F V ∞ le_rfl
    exact (S.base.rm04 t).contMDiff.multilinear_bundle_comp (fun _ => hιslice t ht)
  exact exists_symmetric_endomorphism_sections_of_slices (I := I)
    (F := ⋀[ℝ]^2 F) (V := fun x => ⋀[ℝ]^2 (V x)) R hKJ hRslice
    (fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric _ _)
    (traceNormalizedCurvatureEndomorphism_pullback_contMDiffOnSpacetimeEndomorphism
      S hS ι hKD (hι.mono (Set.prod_mono hKJ Set.Subset.rfl)))
    (traceNormalizedCurvatureEndomorphism_pullback_continuousOn S hS ι hJD hι.continuousOn)

theorem exists_traceNormalizedCurvatureEndomorphism_pullback_sections
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
      (CurvatureOperatorRegularity.riemann_pullback_isAlgCurvForm S t x (ι t x))
    ∃ A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
        (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯,
      (∀ t ∈ J, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
        (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞) (fun t x => A t x)
        (J ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
          (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2 (A p.1 p.2))
        (J ×ˢ (Set.univ : Set M)) := by
  exact exists_traceNormalizedCurvatureEndomorphism_pullback_sections_on_carrier S hS ι
    (fun t ht => D.regular_subset (hJD ht)) Set.Subset.rfl hJD hι

end DifferentialGeometry.RicciFlow
