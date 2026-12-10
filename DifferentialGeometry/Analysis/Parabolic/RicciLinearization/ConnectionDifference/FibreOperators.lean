module

public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ModelProduct
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic

@[expose] public section



noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference





open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def permOfImages {n : ℕ} (f g : Fin n → Fin n)
    (h₁ : Function.LeftInverse g f) (h₂ : Function.RightInverse g f) : Equiv.Perm (Fin n) :=
  ⟨f, g, h₁, h₂⟩

def permutationFinTwoSwapZeroOne : Equiv.Perm (Fin 2) :=
  permOfImages ![1, 0] ![1, 0] (by decide) (by decide)

def permutationFinThreeSwapZeroOne : Equiv.Perm (Fin 3) :=
  permOfImages ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)

def permutationFinThreeCycleZeroOneTwo : Equiv.Perm (Fin 3) :=
  permOfImages ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)

def permutationFinFourCycleOneThreeTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)

def permutationFinFourSwapOneTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)

def permutationFinFourSwapBlocks : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)

def permutationFinFourCycleZeroOneThreeTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)

def permutationFinFourCycleZeroOneTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)

def permutationFinFourCycleZeroThreeTwoOne : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)

def permutationFinFourCycleZeroTwoOne : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)

def permutationFinFourCycleZeroThreeOneTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)

def permutationFinFourCycleZeroThreeTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)

def permutationFinFourSwapZeroTwo : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)

def permutationFinFourCycleOneTwoThree : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)

def permutationFinFourSwapOneThree : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)

noncomputable def slotPermCLM {d : ℕ} (ρ : Equiv.Perm (Fin d)) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) d x).symm.toContinuousLinearMap.comp
    (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          ρ).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) d x).toContinuousLinearMap)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem slotPermCLM_apply {d : ℕ} (ρ : Equiv.Perm (Fin d)) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x) :
    slotPermCLM (I := I) ρ x D =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr ρ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)) := by
  rfl

noncomputable def tensorProdWithCLM (m k : ℕ) (x : M)
    (P : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + k) I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I)
      (m + k) x).symm.toContinuousLinearMap.comp
    ((Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) k x).toContinuousLinearMap)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorProdWithCLM_apply (m k : ℕ) (x : M)
    (P : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x) (Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I x) :
    tensorProdWithCLM (I := I) m k x P Q =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q)) := by
  rw [tensorProdWithCLM]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Bundle.continuousMultilinearMap.modelProductL_apply]
  rfl

noncomputable def tensorProdPairCLM (m k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x →L[ℝ]
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + k) I x :=
  haveI : FiniteDimensional ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun P => tensorProdWithCLM (I := I) m k x P
      map_add' := fun P₁ P₂ => by
        apply ContinuousLinearMap.ext
        intro Q
        have hsplit : Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P₁ + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P₂)
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q) =
          Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P₁) (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q)
            + Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P₂)
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q) := by
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [Bundle.continuousMultilinearMap.modelProduct_apply, add_apply, add_mul]
        rw [add_apply, tensorProdWithCLM_apply, tensorProdWithCLM_apply,
          tensorProdWithCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, hsplit]
        exact map_add
          ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) (m + k) x).symm) _ _
      map_smul' := fun c P => by
        apply ContinuousLinearMap.ext
        intro Q
        have hsplit : Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
            (c • DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q) =
          c • Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel P)
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Q) := by
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
            smul_apply, smul_eq_mul]
          ring
        rw [RingHom.id_apply, smul_apply, tensorProdWithCLM_apply,
          tensorProdWithCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, hsplit]
        exact map_smul
          ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) (m + k) x).symm) c _ }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem tensorProdPairCLM_apply (m k : ℕ) (x : M)
    (P : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x) :
    tensorProdPairCLM (I := I) m k x P = tensorProdWithCLM (I := I) m k x P := rfl

noncomputable def contractUnitCLM (n : ℕ) (x : M) :
    DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (n + 1) I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) n x).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))).comp
      ((DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 n
        x).toContinuousLinearMap.comp
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (n + 1) I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 n I x from
          DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 0 n x)))

noncomputable def connContrCLM (m k : ℕ) (x : M)
    (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I x →L[ℝ]
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k) I x :=
  haveI : FiniteDimensional ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I x) := inferInstance
  (contractUnitCLM (I := I) (m + 1 + k) x).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun D =>
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
            (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from B)
        map_add' := fun D₁ D₂ => by
          simp only [← tensorProdPairCLM_apply]
          rw [ContinuousLinearMap.map_add, ContinuousLinearMap.add_comp]
        map_smul' := fun c D => by
          simp only [← tensorProdPairCLM_apply, RingHom.id_apply]
          rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.smul_comp] })

noncomputable def linearizedRicciConnectionDifferenceOrder1CLM (x : M)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x :=
  -((slotPermCLM (I := I) permutationFinFourCycleOneThreeTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) permutationFinThreeSwapZeroOne x))
      + (slotPermCLM (I := I) permutationFinFourSwapOneTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x))
      + (slotPermCLM (I := I) permutationFinFourSwapBlocks x).comp (connContrCLM (I := I) 2 1 x A)
      + (slotPermCLM (I := I) permutationFinFourCycleZeroOneThreeTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) permutationFinThreeSwapZeroOne x))
      + (slotPermCLM (I := I) permutationFinFourCycleZeroOneTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x)))

noncomputable def linearizedRicciConnectionDifferenceOrder0CLM (x : M)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x)
    (DA : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x :=
  ((slotPermCLM (I := I) permutationFinFourCycleZeroThreeOneTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) permutationFinThreeSwapZeroOne x).comp (connContrCLM (I := I) 1 1 x A)))
      + (slotPermCLM (I := I) permutationFinFourSwapBlocks x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) permutationFinThreeSwapZeroOne x).comp
            ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x))))
      + (slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x).comp (connContrCLM (I := I) 1 1 x A)))
      + (slotPermCLM (I := I) permutationFinFourCycleZeroOneThreeTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x)))
      + (slotPermCLM (I := I) permutationFinFourCycleZeroOneTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (connContrCLM (I := I) 1 1 x A))
      + (slotPermCLM (I := I) permutationFinFourSwapZeroTwo x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x).comp
            ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x)))))
    - (slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwoOne x).comp (connContrCLM (I := I) 1 2 x DA)
    - (slotPermCLM (I := I) permutationFinFourCycleZeroTwoOne x).comp
      ((connContrCLM (I := I) 1 2 x DA).comp (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x))

noncomputable def ricciCometricFourTraceCLM (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  ((1 : ℝ) / 2) •
    ((cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) permutationFinFourCycleOneTwoThree x)
      + (cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) permutationFinFourSwapOneThree x)
      - cometricDoubleTraceFib (I := I) g₁ 2 x
      - (cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) permutationFinFourSwapBlocks x))




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference
