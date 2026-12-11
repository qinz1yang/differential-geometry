module

public import DifferentialGeometry.Analysis.Calculus.InjectiveDerivative
public import DifferentialGeometry.Geometry.Connection.Laplacian.ExteriorPowerSelfAdjointPullback
public import DifferentialGeometry.Geometry.Connection.Laplacian.SelfAdjointConjugate
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Pullback
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorConjugation
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorSmooth
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection.HomBundle.General
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

private theorem reaction_conjugate
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃L[ℝ] W) (A : selfAdjoint (W →L[ℝ] W))
    (B : selfAdjoint (V →L[ℝ] V))
    (hB : (B : V →L[ℝ] V) = e.symm.toContinuousLinearMap.comp
      ((A : W →L[ℝ] W).comp e.toContinuousLinearMap)) :
    (curvatureOperatorReactionSelfAdjoint3 B : V →L[ℝ] V) =
      e.symm.toContinuousLinearMap.comp
        ((curvatureOperatorReactionSelfAdjoint3 A : W →L[ℝ] W).comp
          e.toContinuousLinearMap) := by
  have hlin : (B : V →L[ℝ] V).toLinearMap =
      e.symm.toLinearEquiv.conj (A : W →L[ℝ] W).toLinearMap := by
    rw [hB]
    rfl
  have h := curvatureOperatorReactionEndomorphism3_conj
    e.symm.toLinearEquiv (A : W →L[ℝ] W).toLinearMap
  ext v
  change curvatureOperatorReactionEndomorphism3 (B : V →L[ℝ] V).toLinearMap v = _
  rw [hlin]
  exact congrArg (fun L => L v) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [IsContMDiffRiemannianBundle I ∞ F₁ V₁]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I] [IsContMDiffRiemannianBundle I ∞ F₂ V₂]

private theorem selfAdjoint_reaction_heat_conjugate_iff
    (φ : ∀ x, V₁ x ≃ₗᵢ[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (hD : D.IsMetricCompatible)
    (C : CovariantDerivative I F₂ V₂) (hC : C.IsMetricCompatible)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hparallel : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D C
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    letI : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
    letI : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
    let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
    let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
    letI := S₁.totalSpaceTopology
    letI := S₁.fiberBundle
    letI := S₂.totalSpaceTopology
    letI := S₂.fiberBundle
    ∀ (R : ℝ → ∀ x, S₂.fiber x) (J : Set ℝ) (t : ℝ)
      (hR : ContMDiff I (I.prod 𝓘(ℝ, Fin S₂.rank → ℝ)) ∞
        (fun x => TotalSpace.mk' (Fin S₂.rank → ℝ) x (R t x))) (x : M),
      let A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun x => S₂.fiber x⟯ := ⟨R t, hR⟩
      let B := ContMDiffSection.selfAdjointConjugate φ hφ A
      HasDerivWithinAt (fun s => (φ x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((R s x : V₂ x →L[ℝ] V₂ x).comp (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
        ((rawBundleConnLap g (D.selfAdjoint hD) B x : V₁ x →L[ℝ] V₁ x) +
          (curvatureOperatorReactionSelfAdjoint3 (B x) : V₁ x →L[ℝ] V₁ x)) J t ↔
      HasDerivWithinAt (fun s => (R s x : V₂ x →L[ℝ] V₂ x))
        ((rawBundleConnLap g (C.selfAdjoint hC) A x : V₂ x →L[ℝ] V₂ x) +
          (curvatureOperatorReactionSelfAdjoint3 (R t x) : V₂ x →L[ℝ] V₂ x)) J t := by
  let _ : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
  let _ : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
  let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
  let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
  let _ := S₁.totalSpaceTopology
  let _ := S₁.fiberBundle
  let _ := S₂.totalSpaceTopology
  let _ := S₂.fiberBundle
  dsimp only
  intro R J t hR x
  let A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun x => S₂.fiber x⟯ := ⟨R t, hR⟩
  let B := ContMDiffSection.selfAdjointConjugate φ hφ A
  let e := (φ x).toContinuousLinearEquiv
  let L := e.symm.arrowCongr e.symm
  have hB : (B x : V₁ x →L[ℝ] V₁ x) = L (R t x : V₂ x →L[ℝ] V₂ x) := rfl
  have hLap : (rawBundleConnLap g (D.selfAdjoint hD) B x : V₁ x →L[ℝ] V₁ x) =
      L (rawBundleConnLap g (C.selfAdjoint hC) A x : V₂ x →L[ℝ] V₂ x) := by
    exact (ContinuousLinearEquiv.eq_toContinuousLinearMap_symm_comp _ _).mpr
      (map_rawBundleConnLap_selfAdjoint_conjugate φ hφ D hD C hC hparallel g A x)
  have hQ : (curvatureOperatorReactionSelfAdjoint3 (B x) : V₁ x →L[ℝ] V₁ x) =
      L (curvatureOperatorReactionSelfAdjoint3 (R t x) : V₂ x →L[ℝ] V₂ x) :=
    reaction_conjugate e (R t x) (B x) hB
  have hsum : (rawBundleConnLap g (D.selfAdjoint hD) B x : V₁ x →L[ℝ] V₁ x) +
        (curvatureOperatorReactionSelfAdjoint3 (B x) : V₁ x →L[ℝ] V₁ x) =
      L ((rawBundleConnLap g (C.selfAdjoint hC) A x : V₂ x →L[ℝ] V₂ x) +
        (curvatureOperatorReactionSelfAdjoint3 (R t x) : V₂ x →L[ℝ] V₂ x)) :=
    (congrArg₂ (fun a b : V₁ x →L[ℝ] V₁ x => a + b) hLap hQ).trans
      (L.map_add _ _).symm
  have hcomp := L.toContinuousLinearMap.hasDerivWithinAt_comp_iff_of_injective L.injective
    (f := fun s => (R s x : V₂ x →L[ℝ] V₂ x))
    (f' := (rawBundleConnLap g (C.selfAdjoint hC) A x : V₂ x →L[ℝ] V₂ x) +
      (curvatureOperatorReactionSelfAdjoint3 (R t x) : V₂ x →L[ℝ] V₂ x))
    (s := J) (x := t)
  exact Iff.intro (fun h => hcomp.mp (h.congr_deriv hsum))
    (fun h => (hcomp.mpr h).congr_deriv hsum.symm)

theorem selfAdjoint_reaction_heat_eqOn_conjugate_iff
    (φ : ∀ x, V₁ x ≃ₗᵢ[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (hD : D.IsMetricCompatible)
    (C : CovariantDerivative I F₂ V₂) (hC : C.IsMetricCompatible)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hparallel : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D C
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    letI : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
    letI : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
    let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
    let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
    letI := S₁.totalSpaceTopology
    letI := S₁.fiberBundle
    letI := S₂.totalSpaceTopology
    letI := S₂.fiberBundle
    ∀ (Rhat : ℝ → ∀ x, S₁.fiber x) (R : ℝ → ∀ x, S₂.fiber x)
      (J : Set ℝ) (t : ℝ), t ∈ J →
      ContMDiff I (I.prod 𝓘(ℝ, Fin S₂.rank → ℝ)) ∞
        (fun x => TotalSpace.mk' (Fin S₂.rank → ℝ) x (R t x)) →
      (∀ s ∈ J, ∀ x, (Rhat s x : V₁ x →L[ℝ] V₁ x) =
        (φ x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((R s x : V₂ x →L[ℝ] V₂ x).comp
            (φ x).toContinuousLinearEquiv.toContinuousLinearMap)) →
      ∀ x, HasDerivWithinAt (fun s => (Rhat s x : V₁ x →L[ℝ] V₁ x))
          ((rawBundleConnLap g (D.selfAdjoint hD) (Rhat t) x : V₁ x →L[ℝ] V₁ x) +
            (curvatureOperatorReactionSelfAdjoint3 (Rhat t x) : V₁ x →L[ℝ] V₁ x)) J t ↔
        HasDerivWithinAt (fun s => (R s x : V₂ x →L[ℝ] V₂ x))
          ((rawBundleConnLap g (C.selfAdjoint hC) (R t) x : V₂ x →L[ℝ] V₂ x) +
            (curvatureOperatorReactionSelfAdjoint3 (R t x) : V₂ x →L[ℝ] V₂ x)) J t := by
  let _ : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
  let _ : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
  let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
  let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
  let _ := S₁.totalSpaceTopology
  let _ := S₁.fiberBundle
  let _ := S₂.totalSpaceTopology
  let _ := S₂.fiberBundle
  dsimp only
  intro Rhat R J t ht hR hconj x
  let A : Cₛ^∞⟮I; Fin S₂.rank → ℝ, fun x => S₂.fiber x⟯ := ⟨R t, hR⟩
  let B := ContMDiffSection.selfAdjointConjugate φ hφ A
  have hB : (fun y => B y) = Rhat t := by
    funext y
    exact Subtype.ext (hconj t ht y).symm
  have hiff := selfAdjoint_reaction_heat_conjugate_iff φ hφ
    D hD C hC hparallel g R J t hR x
  have hderiv : (rawBundleConnLap g (D.selfAdjoint hD) B x : V₁ x →L[ℝ] V₁ x) +
        (curvatureOperatorReactionSelfAdjoint3 (B x) : V₁ x →L[ℝ] V₁ x) =
      (rawBundleConnLap g (D.selfAdjoint hD) (Rhat t) x : V₁ x →L[ℝ] V₁ x) +
        (curvatureOperatorReactionSelfAdjoint3 (Rhat t x) : V₁ x →L[ℝ] V₁ x) :=
    congrArg (fun f : ∀ y, S₁.fiber y =>
      (rawBundleConnLap g (D.selfAdjoint hD) f x : V₁ x →L[ℝ] V₁ x) +
        (curvatureOperatorReactionSelfAdjoint3 (f x) : V₁ x →L[ℝ] V₁ x)) hB
  constructor
  · intro h
    apply hiff.mp
    exact (h.congr (fun s hs => (hconj s hs x).symm) (hconj t ht x).symm).congr_deriv hderiv.symm
  · intro h
    exact ((hiff.mpr h).congr (fun s hs => hconj s hs x) (hconj t ht x)).congr_deriv hderiv

theorem hasDerivWithinAt_selfAdjoint_reaction_heat_conjugate_iff
    (φ : ∀ x, V₁ x ≃ₗᵢ[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (hD : D.IsMetricCompatible)
    (C : CovariantDerivative I F₂ V₂) (hC : C.IsMetricCompatible)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hparallel : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D C
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    letI : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
    letI : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
    let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
    let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
    letI := S₁.totalSpaceTopology
    letI := S₁.fiberBundle
    letI := S₂.totalSpaceTopology
    letI := S₂.fiberBundle
    ∀ (Rhat : ℝ → ∀ x, S₁.fiber x) (R : ℝ → ∀ x, S₂.fiber x)
      (J : Set ℝ) (t : ℝ), t ∈ J →
      ContMDiff I (I.prod 𝓘(ℝ, Fin S₂.rank → ℝ)) ∞
        (fun x => TotalSpace.mk' (Fin S₂.rank → ℝ) x (R t x)) →
      (∀ s ∈ J, ∀ x, (Rhat s x : V₁ x →L[ℝ] V₁ x) =
        (φ x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((R s x : V₂ x →L[ℝ] V₂ x).comp
            (φ x).toContinuousLinearEquiv.toContinuousLinearMap)) →
      ∀ x,
        let Q₁ : S₁.fiber x := curvatureOperatorReactionSelfAdjoint3 (Rhat t x)
        let Q₂ : S₂.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
        HasDerivWithinAt (fun s => Rhat s x)
          (rawBundleConnLap g (D.selfAdjoint hD) (Rhat t) x +
            Q₁) J t ↔
        HasDerivWithinAt (fun s => R s x)
          (rawBundleConnLap g (C.selfAdjoint hC) (R t) x +
            Q₂) J t := by
  let _ : ∀ x, FiniteDimensional ℝ (V₁ x) := fun x => VectorBundle.finiteDimensional ℝ F₁ V₁ x
  let _ : ∀ x, FiniteDimensional ℝ (V₂ x) := fun x => VectorBundle.finiteDimensional ℝ F₂ V₂ x
  let S₁ := selfAdjointSubbundle (I := I) (F := F₁) (V := V₁) (n := ∞)
  let S₂ := selfAdjointSubbundle (I := I) (F := F₂) (V := V₂) (n := ∞)
  let _ := S₁.totalSpaceTopology
  let _ := S₁.fiberBundle
  let _ := S₂.totalSpaceTopology
  let _ := S₂.fiberBundle
  dsimp only
  intro Rhat R J t ht hR hconj x
  let Q₁ : S₁.fiber x := curvatureOperatorReactionSelfAdjoint3 (Rhat t x)
  let Q₂ : S₂.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
  have hleft := (S₁.fiber x).subtypeL.hasDerivWithinAt_comp_iff_of_injective
    Subtype.val_injective (f := fun s => Rhat s x)
    (f' := rawBundleConnLap g (D.selfAdjoint hD) (Rhat t) x +
      Q₁) (s := J) (x := t)
  have hright := (S₂.fiber x).subtypeL.hasDerivWithinAt_comp_iff_of_injective
    Subtype.val_injective (f := fun s => R s x)
    (f' := rawBundleConnLap g (C.selfAdjoint hC) (R t) x +
      Q₂) (s := J) (x := t)
  exact hleft.symm.trans ((selfAdjoint_reaction_heat_eqOn_conjugate_iff
    φ hφ D hD C hC hparallel g Rhat R J t ht hR hconj x).trans hright)

end DifferentialGeometry.Analysis.Parabolic

end

end

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection.HomBundle.General
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

private theorem hom_exterior_pulled_leviCivita_initial_map_eq_zero
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (κ : ∀ x, W x ≃L[ℝ] TangentSpace I x)
    (U : ∀ x, W x ≃L[ℝ] V x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap))
    (hκ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (G →L[ℝ] E) x (κ x).toContinuousLinearMap))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) 1
      (fun x => TotalSpace.mk' (G →L[ℝ] F) x (U x).toContinuousLinearMap))
    (heq : ∀ x, κ x = (U x).trans (ι x)) (k : ℕ) :
    let d := pullbackFiberwiseLinearEquiv (fun y => (κ y).toLinearEquiv) hκ.clm_bundle_map
      (leviCivitaConnection g)
    let c := pullbackFiberwiseLinearEquiv (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map
      (leviCivitaConnection g)
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI : ∀ y, FiniteDimensional ℝ (W y) := fun y => VectorBundle.finiteDimensional ℝ G W y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := (Bundle.ExteriorPower.vectorPrebundle F V k).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    letI := Bundle.ExteriorPower.totalSpaceTopology G W k
    letI := Bundle.ExteriorPower.fiberBundle G W k
    letI := (Bundle.ExteriorPower.vectorPrebundle G W k).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) G W k
    homBundleCovariantDerivativeGen I M _ _ _ _ (d.exteriorPower k) (c.exteriorPower k)
      (fun y => exteriorPower.mapContinuousLinearMap k (U y).toContinuousLinearMap) = 0 := by
  let d := pullbackFiberwiseLinearEquiv (fun y => (κ y).toLinearEquiv) hκ.clm_bundle_map
    (leviCivitaConnection g)
  let c := pullbackFiberwiseLinearEquiv (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map
    (leviCivitaConnection g)
  have hconn := pullback_leviCivita_conjugate g ι κ U hι hκ hU heq
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ : ∀ y, FiniteDimensional ℝ (W y) := fun y => VectorBundle.finiteDimensional ℝ G W y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V k
  let _ := Bundle.ExteriorPower.fiberBundle F V k
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V k).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let _ := Bundle.ExteriorPower.totalSpaceTopology G W k
  let _ := Bundle.ExteriorPower.fiberBundle G W k
  let _ := (Bundle.ExteriorPower.vectorPrebundle G W k).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) G W k
  change homBundleCovariantDerivativeGen I M _ _ _ _ (d.exteriorPower k) (c.exteriorPower k)
    (fun y => exteriorPower.mapContinuousLinearMap k (U y).toContinuousLinearMap) = 0
  have hd : d = pullbackFiberwiseLinearEquiv (fun y => (U y).toLinearEquiv) hU.clm_bundle_map c :=
    hconn
  rw [hd]
  exact TensorNabla.homBundleCovariantDerivativeGen_exteriorPower_map U hU c k

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private def pulledMetricCurvatureSliceSmooth
    (g : SmoothRiemannianMetric I M) (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x) : Prop :=
  letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
  letI := Bundle.ExteriorPower.fiberBundle F V 2
  letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
    (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
  letI := P.totalSpaceTopology
  letI := P.fiberBundle
  let T := fun y => (metricRm04At (I := I) g y).compContinuousLinearMap
    (fun _ => (ι y).toContinuousLinearMap)
  let hT := fun y =>
    (mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g y)).compContinuousLinearMap
        (ι y).toContinuousLinearMap
  let R : ∀ y, P.fiber y := fun y =>
    exteriorPower.traceNormalizedCurvatureSelfAdjoint (T y) (hT y)
  ContMDiff I (I.prod 𝓘(ℝ, Fin P.rank → ℝ)) ∞
    (fun y => TotalSpace.mk' (Fin P.rank → ℝ) y (R y))

private theorem pulledMetricCurvatureSlice_contMDiff
    (g : SmoothRiemannianMetric I M) (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap)) :
    pulledMetricCurvatureSliceSmooth (F := F) g ι := by
  unfold pulledMetricCurvatureSliceSmooth
  intro P T hT R
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let _ := P.totalSpaceTopology
  let _ := P.fiberBundle
  have hTsmooth := (metricRm04 (I := I) g).contMDiff.multilinear_bundle_comp (fun _ => hι)
  let Rsection := Bundle.ExteriorPower.traceNormalizedCurvatureSelfAdjointSection F V T hT hTsmooth
  exact Rsection.contMDiff

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  [IsContMDiffRiemannianBundle I ∞ G W]

omit [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
omit [BoundarylessManifold I M] in
private theorem pullback_leviCivita_contMDiff
    (g : SmoothRiemannianMetric I M)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι x).toContinuousLinearMap)) :
    ContMDiffCovariantDerivative (pullbackFiberwiseLinearEquiv (fun y => (ι y).toLinearEquiv)
      (hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).clm_bundle_map (leviCivitaConnection g)) ∞ := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hιinv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (ι y).symm.toContinuousLinearMap) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hι.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  exact ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι y).toLinearEquiv) hι.clm_bundle_map hιinv.clm_bundle_map (leviCivitaConnection g)

private def metricCurvatureHeat
    (g : ℝ → SmoothRiemannianMetric I M)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (J : Set ℝ) (t : ℝ)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hιmetric : ∀ x v w, (g t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (x : M) : Prop :=
  let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let c := pullbackFiberwiseLinearEquiv (fun y => (ι t y).toLinearEquiv)
    hι₁.clm_bundle_map (leviCivitaConnection (g t))
  let hc := isMetricCompatible_pullback_leviCivita (g t) (ι t) hι₁ hιmetric
  letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
  letI := Bundle.ExteriorPower.fiberBundle F V 2
  letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
    (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
  letI := P.totalSpaceTopology
  letI := P.fiberBundle
  let T := fun s y => metricRm04At (g s) y
  let hT : ∀ s y, IsAlgCurvForm (fun a b c d => T s y ![a, b, c, d]) := fun s y =>
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (g s) y)
  let R : ℝ → ∀ y, P.fiber y := fun s y => exteriorPower.traceNormalizedCurvatureSelfAdjoint
    ((T s y).compContinuousLinearMap (fun _ => (ι s y).toContinuousLinearMap))
    ((hT s y).compContinuousLinearMap (ι s y).toContinuousLinearMap)
  let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
  HasDerivWithinAt (fun s => R s x)
    (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y) (g t)
      ((c.exteriorPower 2).selfAdjoint (F := ⋀[ℝ]^2 F)
        (V := fun y => ⋀[ℝ]^2 (V y)) (hc.exteriorPower 2)) (R t) x + Q) J t

omit [BoundarylessManifold I M] in
private theorem metric_curvature_heat_gauge_iff
    (g : ℝ → SmoothRiemannianMetric I M)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (κ : ℝ → ∀ x, W x ≃L[ℝ] TangentSpace I x)
    (φ : ∀ x, W x ≃ₗᵢ[ℝ] V x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (G →L[ℝ] F) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (J : Set ℝ) (t : ℝ) (ht : t ∈ J)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hκ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (G →L[ℝ] E) x (κ t x).toContinuousLinearMap))
    (hιmetric : ∀ x v w, (g t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (hκmetric : ∀ x v w, (g t).inner x (κ t x v) (κ t x w) = ⟪v, w⟫)
    (heq : ∀ s ∈ J, ∀ x, κ s x = (φ x).toContinuousLinearEquiv.trans (ι s x)) :
    ∀ x, metricCurvatureHeat g κ J t hκ hκmetric x ↔
      metricCurvatureHeat g ι J t hι hιmetric x := by
  let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let hκ₁ := hκ.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let c := pullbackFiberwiseLinearEquiv (fun y => (ι t y).toLinearEquiv)
    hι₁.clm_bundle_map (leviCivitaConnection (g t))
  let d := pullbackFiberwiseLinearEquiv (fun y => (κ t y).toLinearEquiv)
    hκ₁.clm_bundle_map (leviCivitaConnection (g t))
  let hc := isMetricCompatible_pullback_leviCivita (g t) (ι t) hι₁ hιmetric
  let hd := isMetricCompatible_pullback_leviCivita (g t) (κ t) hκ₁ hκmetric
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ : ∀ x, FiniteDimensional ℝ (W x) := fun x => VectorBundle.finiteDimensional ℝ G W x
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.totalSpaceTopology G W 2
  let _ := Bundle.ExteriorPower.fiberBundle G W 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle G W 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) G W 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) G W 2
  let T := fun s x => metricRm04At (g s) x
  let hT : ∀ s x, IsAlgCurvForm (fun a b c d => T s x ![a, b, c, d]) := fun s x =>
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (g s) x)
  let R : ℝ → ∀ x, selfAdjoint ((⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) := fun s x => exteriorPower.traceNormalizedCurvatureSelfAdjoint
    ((T s x).compContinuousLinearMap (fun _ => (ι s x).toContinuousLinearMap))
    ((hT s x).compContinuousLinearMap (ι s x).toContinuousLinearMap)
  let Rhat : ℝ → ∀ x, selfAdjoint ((⋀[ℝ]^2 (W x)) →L[ℝ] ⋀[ℝ]^2 (W x)) := fun s x => exteriorPower.traceNormalizedCurvatureSelfAdjoint
    ((T s x).compContinuousLinearMap (fun _ => (κ s x).toContinuousLinearMap))
    ((hT s x).compContinuousLinearMap (κ s x).toContinuousLinearMap)
  let e := fun x => exteriorPower.mapLinearIsometryEquiv 2 (φ x)
  have he : ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^2 G) →L[ℝ] ⋀[ℝ]^2 F)) ∞
      (fun x => TotalSpace.mk' ((⋀[ℝ]^2 G) →L[ℝ] ⋀[ℝ]^2 F) x
        (e x).toContinuousLinearEquiv.toContinuousLinearMap) :=
    Bundle.ExteriorPower.contMDiff_mapContinuousLinearMap 2 ∞
      (fun x => (φ x).toContinuousLinearEquiv.toContinuousLinearMap) hφ
  have hparallel := hom_exterior_pulled_leviCivita_initial_map_eq_zero
    (g t) (ι t) (κ t) (fun x => (φ x).toContinuousLinearEquiv) hι₁ hκ₁
      (hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)) (heq t ht) 2
  let _ : ContMDiffCovariantDerivative c ∞ := pullback_leviCivita_contMDiff (g t) (ι t) hι
  let _ : ContMDiffCovariantDerivative d ∞ := pullback_leviCivita_contMDiff (g t) (κ t) hκ
  let _ := c.exteriorPower_contMDiff 2
  let _ := d.exteriorPower_contMDiff 2
  have hRsmooth := pulledMetricCurvatureSlice_contMDiff (g t) (ι t) hι
  have hconj : ∀ s ∈ J, ∀ x, (Rhat s x : (⋀[ℝ]^2 (W x)) →L[ℝ] ⋀[ℝ]^2 (W x)) =
      (e x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((R s x : (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)).comp
          (e x).toContinuousLinearEquiv.toContinuousLinearMap) := by
    intro s hs x
    exact exteriorPower.traceNormalizedCurvatureEndomorphism_pullback_conjugate (T s x) (hT s x) (ι s x) (κ s x) (φ x) (heq s hs x)
  have hheat := hasDerivWithinAt_selfAdjoint_reaction_heat_conjugate_iff e he
    (d.exteriorPower 2) (hd.exteriorPower 2) (c.exteriorPower 2) (hc.exteriorPower 2)
    hparallel (g t) Rhat R J t ht hRsmooth hconj
  exact hheat

omit [BoundarylessManifold I M] in
theorem hasDerivWithinAt_curvatureOperator_pullback_conjugate_iff
    (g : ℝ → SmoothRiemannianMetric I M)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (κ : ℝ → ∀ x, W x ≃L[ℝ] TangentSpace I x)
    (φ : ∀ x, W x ≃ₗᵢ[ℝ] V x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (G →L[ℝ] F) x
        (φ x).toContinuousLinearEquiv.toContinuousLinearMap))
    (J : Set ℝ) (t : ℝ) (ht : t ∈ J)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hκ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (G →L[ℝ] E) x (κ t x).toContinuousLinearMap))
    (hιmetric : ∀ x v w, (g t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (hκmetric : ∀ x v w, (g t).inner x (κ t x v) (κ t x w) = ⟪v, w⟫)
    (heq : ∀ s ∈ J, ∀ x, κ s x = (φ x).toContinuousLinearEquiv.trans (ι s x)) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI : ∀ x, FiniteDimensional ℝ (W x) := fun x => VectorBundle.finiteDimensional ℝ G W x
    let c := pullbackFiberwiseLinearEquiv (fun x => (ι t x).toLinearEquiv)
      (hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).clm_bundle_map (leviCivitaConnection (g t))
    let d := pullbackFiberwiseLinearEquiv (fun x => (κ t x).toLinearEquiv)
      (hκ.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).clm_bundle_map (leviCivitaConnection (g t))
    let hc := isMetricCompatible_pullback_leviCivita (g t) (ι t)
      (hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)) hιmetric
    let hd := isMetricCompatible_pullback_leviCivita (g t) (κ t)
      (hκ.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)) hκmetric
    let T := fun s x => metricRm04At (g s) x
    let hT := fun s x => mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (g s) x)
    let R := fun s x => exteriorPower.traceNormalizedCurvatureSelfAdjoint
      ((T s x).compContinuousLinearMap (fun _ => (ι s x).toContinuousLinearMap))
      ((hT s x).compContinuousLinearMap (ι s x).toContinuousLinearMap)
    let Rhat := fun s x => exteriorPower.traceNormalizedCurvatureSelfAdjoint
      ((T s x).compContinuousLinearMap (fun _ => (κ s x).toContinuousLinearMap))
      ((hT s x).compContinuousLinearMap (κ s x).toContinuousLinearMap)
    ∀ x, HasDerivWithinAt (fun s => Rhat s x)
      (d.exteriorPowerSelfAdjointLaplacian 2 hd (g t) (Rhat t) x +
        curvatureOperatorReactionSelfAdjoint3 (Rhat t x)) J t ↔
      HasDerivWithinAt (fun s => R s x)
      (c.exteriorPowerSelfAdjointLaplacian 2 hc (g t) (R t) x +
        curvatureOperatorReactionSelfAdjoint3 (R t x)) J t := by
  exact metric_curvature_heat_gauge_iff g ι κ φ hφ J t ht hι hκ hιmetric hκmetric heq

end DifferentialGeometry.Analysis.Parabolic
