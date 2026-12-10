module

public import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle
public import DifferentialGeometry.Geometry.Connection.SelfAdjointConjugate

public section

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection.HomBundle.General
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂]
variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [IsContMDiffRiemannianBundle I ∞ F₁ V₁]
variable {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I] [IsContMDiffRiemannianBundle I ∞ F₂ V₂]

namespace CovariantDerivative

theorem map_selfAdjoint_hessian_conjugate
    (φ : ∀ x, V₁ x ≃ₗᵢ[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (hD : D.IsMetricCompatible)
    (C : CovariantDerivative I F₂ V₂) (hC : C.IsMetricCompatible)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hparallel : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D C
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
    let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
    letI := S₁.totalSpaceTopology
    letI := S₁.fiberBundle
    letI := S₁.vectorPrebundle.toVectorBundle
    letI := S₂.totalSpaceTopology
    letI := S₂.fiberBundle
    letI := S₂.vectorPrebundle.toVectorBundle
    ∀ (A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun x => S₂.fiber x⟯)
      (x : M) (X Y : TangentSpace I x),
      (φ x).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((D.selfAdjoint hD).hessian base (ContMDiffSection.selfAdjointConjugate φ hφ A) x X Y :
          V₁ x →L[ℝ] V₁ x) =
      ((C.selfAdjoint hC).hessian base A x X Y : V₂ x →L[ℝ] V₂ x).comp
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap := by
  let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
  let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
  let _ := S₁.totalSpaceTopology
  let _ := S₁.fiberBundle
  let _ := S₁.vectorPrebundle.toVectorBundle
  let _ := S₁.contMDiffVectorBundle
  let _ := S₂.totalSpaceTopology
  let _ := S₂.fiberBundle
  let _ := S₂.vectorPrebundle.toVectorBundle
  let _ := S₂.contMDiffVectorBundle
  change ∀ (A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun y => S₂.fiber y⟯)
    (x : M) (X Y : TangentSpace I x), _
  intro A x X Y
  let B : Cₛ^∞⟮I; Fin S₁.rank → ℝ, fun y => S₁.fiber y⟯ :=
    ContMDiffSection.selfAdjointConjugate φ hφ A
  let DS : CovariantDerivative I (Fin S₁.rank → ℝ) (fun y => S₁.fiber y) :=
    D.selfAdjoint hD
  let CS : CovariantDerivative I (Fin S₂.rank → ℝ) (fun y => S₂.fiber y) :=
    C.selfAdjoint hC
  have hDS : ContMDiffCovariantDerivative DS ∞ := D.contMDiff_selfAdjoint hD
  have hCS : ContMDiffCovariantDerivative CS ∞ := C.contMDiff_selfAdjoint hC
  have hDB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin S₁.rank → ℝ))) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] (Fin S₁.rank → ℝ)) y (DS B y)) :=
    contMDiffOn_univ.mp (hDS.contMDiff.contMDiff (by exact B.contMDiff.contMDiffOn))
  have hCA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin S₂.rank → ℝ))) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] (Fin S₂.rank → ℝ)) y (CS A y)) :=
    contMDiffOn_univ.mp (hCS.contMDiff.contMDiff (by exact A.contMDiff.contMDiffOn))
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  subst Y
  let η : Cₛ^∞⟮I; Fin S₁.rank → ℝ, fun y => S₁.fiber y⟯ :=
    ⟨fun y => DS B y (Z y), hDB.clm_bundle_apply Z.contMDiff⟩
  let τ : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun y => S₂.fiber y⟯ :=
    ⟨fun y => CS A y (Z y), hCA.clm_bundle_apply Z.contMDiff⟩
  have hη : η = ContMDiffSection.selfAdjointConjugate φ hφ τ := by
    apply ContMDiffSection.ext
    intro y
    apply Subtype.ext
    exact (ContinuousLinearEquiv.eq_toContinuousLinearMap_symm_comp _ _).mpr
      (map_selfAdjoint_conjugate φ hφ D hD C hC hparallel A y (Z y))
  have hHB : DS.hessian base B x X (Z x) =
      DS η x X - DS B x (base Z x X) :=
    DS.hessian_apply base (hDB.mdifferentiableAt (by simp)) Z.mdifferentiableAt X
  have hHA : CS.hessian base A x X (Z x) =
      CS τ x X - CS A x (base Z x X) :=
    CS.hessian_apply base (hCA.mdifferentiableAt (by simp)) Z.mdifferentiableAt X
  apply ContinuousLinearMap.ext
  intro v
  change (φ x).toContinuousLinearEquiv.toContinuousLinearMap
      ((DS.hessian base B x X (Z x) : V₁ x →L[ℝ] V₁ x) v) =
    (CS.hessian base A x X (Z x) : V₂ x →L[ℝ] V₂ x)
      ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v)
  have hfirst : (φ x).toContinuousLinearEquiv.toContinuousLinearMap
      ((DS η x X : V₁ x →L[ℝ] V₁ x) v) =
      (CS τ x X : V₂ x →L[ℝ] V₂ x)
        ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v) :=
    (congrArg (fun U : Cₛ^∞⟮I; Fin S₁.rank → ℝ, fun y => S₁.fiber y⟯ =>
      (φ x).toContinuousLinearEquiv.toContinuousLinearMap
        ((DS U x X : V₁ x →L[ℝ] V₁ x) v)) hη).trans
      (congrArg (fun L : V₁ x →L[ℝ] V₂ x => L v)
        (map_selfAdjoint_conjugate φ hφ D hD C hC hparallel τ x X))
  have hleft : (φ x).toContinuousLinearEquiv.toContinuousLinearMap
      ((DS.hessian base B x X (Z x) : V₁ x →L[ℝ] V₁ x) v) =
      (φ x).toContinuousLinearEquiv.toContinuousLinearMap
          ((DS η x X : V₁ x →L[ℝ] V₁ x) v) -
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap
          ((DS B x (base Z x X) : V₁ x →L[ℝ] V₁ x) v) :=
    (congrArg (fun U : S₁.fiber x =>
      (φ x).toContinuousLinearEquiv.toContinuousLinearMap
        ((U : V₁ x →L[ℝ] V₁ x) v)) hHB).trans
      (_root_.map_sub (φ x).toContinuousLinearEquiv.toContinuousLinearMap _ _)
  have hright : (CS.hessian base A x X (Z x) : V₂ x →L[ℝ] V₂ x)
      ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v) =
      (CS τ x X : V₂ x →L[ℝ] V₂ x)
          ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v) -
        (CS A x (base Z x X) : V₂ x →L[ℝ] V₂ x)
          ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v) :=
    congrArg (fun U : S₂.fiber x =>
      (U : V₂ x →L[ℝ] V₂ x)
        ((φ x).toContinuousLinearEquiv.toContinuousLinearMap v)) hHA
  exact hleft.trans ((congrArg₂ (fun a b : V₂ x => a - b) hfirst
    (congrArg (fun L : V₁ x →L[ℝ] V₂ x => L v)
      (map_selfAdjoint_conjugate φ hφ D hD C hC hparallel A x (base Z x X)))).trans
        hright.symm)

end CovariantDerivative

namespace DifferentialGeometry.Geometry.Connection

open CovariantDerivative

theorem map_rawBundleConnLap_selfAdjoint_conjugate
    (φ : ∀ x, V₁ x ≃ₗᵢ[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (hD : D.IsMetricCompatible)
    (C : CovariantDerivative I F₂ V₂) (hC : C.IsMetricCompatible)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hparallel : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D C
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    (g : SmoothRiemannianMetric I M) :
    let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
    let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
    letI := S₁.totalSpaceTopology
    letI := S₁.fiberBundle
    letI := S₂.totalSpaceTopology
    letI := S₂.fiberBundle
    ∀ (A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun x => S₂.fiber x⟯) (x : M),
      (φ x).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (rawBundleConnLap g (D.selfAdjoint hD)
          (ContMDiffSection.selfAdjointConjugate φ hφ A) x : V₁ x →L[ℝ] V₁ x) =
      (rawBundleConnLap g (C.selfAdjoint hC) A x : V₂ x →L[ℝ] V₂ x).comp
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap := by
  let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
  let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
  let _ := S₁.totalSpaceTopology
  let _ := S₁.fiberBundle
  let _ := S₁.vectorPrebundle.toVectorBundle
  let _ := S₁.contMDiffVectorBundle
  let _ := S₂.totalSpaceTopology
  let _ := S₂.fiberBundle
  let _ := S₂.vectorPrebundle.toVectorBundle
  let _ := S₂.contMDiffVectorBundle
  dsimp only
  intro A x
  let B := ContMDiffSection.selfAdjointConjugate φ hφ A
  have hDS := D.contMDiff_selfAdjoint hD
  have hCS := C.contMDiff_selfAdjoint hC
  rw [rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g (D.selfAdjoint hD) hDS
      ((B.contMDiff x).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g (C.selfAdjoint hC) hCS
      ((A.contMDiff x).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
    Submodule.coe_sum, Submodule.coe_sum]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L : V₁ x →L[ℝ] V₂ x => L v)
    (map_selfAdjoint_hessian_conjugate φ hφ D hD C hC hparallel (leviCivitaConnection g) A x
      (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x))

end DifferentialGeometry.Geometry.Connection
