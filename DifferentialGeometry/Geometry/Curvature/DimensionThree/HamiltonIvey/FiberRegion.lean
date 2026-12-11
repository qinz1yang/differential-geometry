module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBasis
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.RegionDistance
public import DifferentialGeometry.Analysis.Convex.LinearImage
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Reaction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open _root_.Bundle Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

attribute [local instance] tensor04At_finiteDimensional

def fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {A | ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
    curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈ hamiltonIveyConvexMatrixRegion K τ}

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (A : Tensor04At (I := I) (M := M) x) :
    A ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
        curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈
          hamiltonIveyConvexMatrixRegion K τ := by
  rfl

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem fiberHamiltonIveyRegion_eq_inter_preimage_euclidean
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) :
    fiberHamiltonIveyRegion basisAt K τ x =
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
          Set (Tensor04At (I := I) (M := M) x)) ∩
        (fun A : Tensor04At (I := I) (M := M) x =>
          matrixToEuclidean
            (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)) ⁻¹'
          hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  ext A
  rw [Set.mem_inter_iff, Set.mem_preimage, mem_fiberHamiltonIveyRegion]
  constructor
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      euclideanToMatrix_matrixToEuclidean,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)]
    exact hmat
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      euclideanToMatrix_matrixToEuclidean,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)] at hmat
    exact hmat

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem convex_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    Convex ℝ (fiberHamiltonIveyRegion basisAt K τ x) := by
  let f : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt] }
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact (Submodule.convex
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)).inter
      (Convex.linear_preimage
        (convex_hamiltonIveyConvexMatrixRegionEuclidean hK hτ) f)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem zero_mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (0 : Tensor04At (I := I) (M := M) x) ∈
      fiberHamiltonIveyRegion basisAt K τ x := by
  refine (mem_fiberHamiltonIveyRegion basisAt K τ x 0).2 ⟨by simp, ?_⟩
  change curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
    hamiltonIveyConvexMatrixRegion K τ
  have hzero : curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) = 0 := by
    ext i j
    change (0 : Tensor04At (I := I) (M := M) x) _ = 0
    exact TensorField.Tensor0SSpace.zero_apply 4 x _
  rw [hzero]
  exact zero_mem_hamiltonIveyConvexMatrixRegion hK hτ

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem nonempty_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (fiberHamiltonIveyRegion basisAt K τ x).Nonempty := by
  exact ⟨0, zero_mem_fiberHamiltonIveyRegion basisAt hK hτ x⟩

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem isClosed_fiberHamiltonIveyRegion
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (x : M) :
    @IsClosed (Tensor04At (I := I) (M := M) x)
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ
        (Tensor04At (I := I) (M := M) x) _ _ _
          (tensor0SMetricData (I := I) g x 4).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fiberHamiltonIveyRegion basisAt K τ x) := by
  let metricNorm : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ
      (Tensor04At (I := I) (M := M) x) _ _ _
        (tensor0SMetricData (I := I) g x 4).toCore
  let metricTopology : TopologicalSpace (Tensor04At (I := I) (M := M) x) :=
    metricNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let L : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt] }
  have hAlgebraic : @IsClosed (Tensor04At (I := I) (M := M) x) metricTopology
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
        Set (Tensor04At (I := I) (M := M) x)) := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @Submodule.isClosed_of_finiteDimensional ℝ
      (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
        metricTopology inferInstance inferInstance inferInstance inferInstance
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) inferInstance
  have hL : @Continuous (Tensor04At (I := I) (M := M) x)
      (EuclideanSpace ℝ (Fin 3 × Fin 3)) metricTopology inferInstance L := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @LinearMap.continuous_of_finiteDimensional ℝ inferInstance
      (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance metricTopology inferInstance inferInstance
      (EuclideanSpace ℝ (Fin 3 × Fin 3))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance L
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact hAlgebraic.inter
    ((isClosed_hamiltonIveyConvexMatrixRegionEuclidean hK).preimage hL)

def fiberHamiltonIveyNormalDirections
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {ν | ∃ h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
    (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩))).eigenvalues₀ 0 < 0 ∨
      euclideanMatrixSymmetrization (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩)) = 0}

noncomputable def fiberHamiltonIveySupport
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ := by
  classical
  exact if h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x then
    4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
      (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩))
  else 0

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_algebraic_eq_four_inner_matrixToEuclidean
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis B))
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis A)) := by
  have h4 := inner0S_algebraic_eq_four_mul_operatorInner g x basis horth A B
  rw [h4]
  congr 1
  rw [inner_matrixToEuclidean]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p hp
  apply Finset.sum_congr rfl; intro q hq
  change curvatureOperatorMatrixAt (I := I) x basis A p q * curvatureOperatorMatrixAt (I := I) x basis B p q =
    curvatureOperatorMatrixAt (I := I) x basis B p q * curvatureOperatorMatrixAt (I := I) x basis A p q
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanMatrixSymmetrization_isSymm (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    (euclideanMatrixSymmetrization v).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [euclideanMatrixSymmetrization, Matrix.transpose_apply]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma isSymm_of_isHermitian_real {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose, Matrix.transpose_apply] using h

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {c : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    (euclideanToMatrix c).IsHermitian := by
  have hcm : euclideanToMatrix c ∈ hamiltonIveyConvexMatrixRegion K τ :=
    (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ c).mp hc
  rw [hamiltonIveyConvexMatrixRegion] at hcm
  exact hcm.1

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {c : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    (euclideanToMatrix c).IsSymm :=
  isSymm_of_isHermitian_real (euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (c : EuclideanSpace ℝ (Fin 3 × Fin 3))
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    inner ℝ w c = inner ℝ (matrixToEuclidean (euclideanMatrixSymmetrization w)) c := by
  have hcherm := euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc
  have h := inner_matrixToEuclidean_symm w (euclideanToMatrix c) hcherm
  simpa [matrixToEuclidean_euclideanToMatrix] using h

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanMatrixSymmetrization_euclideanMatrixSymmetrization_matrixToEuclidean
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    euclideanMatrixSymmetrization (matrixToEuclidean (euclideanMatrixSymmetrization v)) = euclideanMatrixSymmetrization v := by
  unfold euclideanMatrixSymmetrization
  rw [euclideanToMatrix_matrixToEuclidean]
  ext i j
  simp [Matrix.transpose_apply]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma finiteSupportDirections_of_euclideanMatrixSymmetrization_eq
    {K τ : ℝ} {v w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hv : v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ))
    (h : euclideanMatrixSymmetrization v = euclideanMatrixSymmetrization w) :
    w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  unfold finiteSupportDirections
  rcases hv with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro x ⟨c, hc, rfl⟩
  calc
    inner ℝ w c = inner ℝ v c := by
      rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
      rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
      rw [← h]
    _ ≤ B := hB ⟨c, hc, rfl⟩

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_of_euclideanMatrixSymmetrization_eq
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    {v w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hv : v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ))
    (h : euclideanMatrixSymmetrization v = euclideanMatrixSymmetrization w) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K τ v =
      hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
  have hw : w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) :=
    finiteSupportDirections_of_euclideanMatrixSymmetrization_eq hv h
  have h1 := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ v hv
  have h2 := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ w hw
  rw [h1, h2]
  unfold supportFunction
  apply congrArg sSup
  ext x
  constructor <;> rintro ⟨c, hc, rfl⟩ <;> refine ⟨c, hc, ?_⟩
  · rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
    rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
    rw [h]
  · rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
    rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
    rw [← h]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
private lemma fiberHamiltonIveySupport_eq
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    fiberHamiltonIveySupport basisAt K τ x ν =
      4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) := by
  unfold fiberHamiltonIveySupport
  rw [dite_eq_left hν]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma fiberOperatorTensor_curvatureOperatorMatrix
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    {Rmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rmat.IsSymm) :
    curvatureOperatorMatrixAt (I := I) x basis
        ⟨fiberOperatorTensor g basis Rmat, fiberOperatorTensor_mem_algebraic g basis hR⟩ = Rmat := by
  ext i j
  exact fiberOperatorTensor_apply_basis g basis horth Rmat i j

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_fiberOperatorTensor_eq
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {Rmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rmat.IsSymm) :
    inner0S (I := I) g x 4 A (fiberOperatorTensor g basis Rmat) =
      4 * inner ℝ (matrixToEuclidean Rmat)
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨A, hA⟩)) := by
  have h4 := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x basis horth
    ⟨A, hA⟩ ⟨fiberOperatorTensor g basis Rmat, fiberOperatorTensor_mem_algebraic g basis hR⟩
  rw [h4]
  congr 1
  congr 1
  congr 1
  exact fiberOperatorTensor_curvatureOperatorMatrix g basis
    (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth i j) hR

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_sub_right
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 A (B - C) = inner0S (I := I) g x 4 A B - inner0S (I := I) g x 4 A C := by
  unfold inner0S DifferentialGeometry.Geometry.Metric.MetricFiberData.inner
  exact map_sub ((tensor0SMetricData (I := I) g x 4).flat A) B C

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_mem_iff_forall_support_le
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    A ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ fiberHamiltonIveyNormalDirections basisAt x →
          inner0S (I := I) g x 4 A ν ≤ fiberHamiltonIveySupport basisAt K τ x ν := by
  constructor
  · intro hAregion ν hν
    rcases hAregion with ⟨hAlg, hmat⟩
    rcases hν with ⟨hν, hcond⟩
    let matA := curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hAlg⟩
    let matν := curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩
    have hν' : matrixToEuclidean matν ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
      rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
      exact hcond
    have hmatA' : matrixToEuclidean matA ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
      simpa [matA, euclideanToMatrix_matrixToEuclidean] using hmat
    have hmain := (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ (matrixToEuclidean matA)).mp
      hmatA' (matrixToEuclidean matν) hν'
    have hinner : inner0S (I := I) g x 4 A ν =
        4 * inner ℝ (matrixToEuclidean matν) (matrixToEuclidean matA) :=
      inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x) ⟨A, hAlg⟩ ⟨ν, hν⟩
    have hsup : fiberHamiltonIveySupport basisAt K τ x ν =
        4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean matν) :=
      fiberHamiltonIveySupport_eq basisAt K τ x hν
    calc
      inner0S (I := I) g x 4 A ν = 4 * inner ℝ (matrixToEuclidean matν) (matrixToEuclidean matA) := hinner
      _ ≤ 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean matν) := by
        nlinarith [hmain]
      _ = fiberHamiltonIveySupport basisAt K τ x ν := hsup.symm
  · intro hle
    have hmatAherm : (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩).IsHermitian :=
      curvatureOperatorMatrixAt_isHermitian x (basisAt x) ⟨A, hA⟩
    have hmatA' : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩) ∈
        hamiltonIveyConvexMatrixRegionEuclidean K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
      refine (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩))).mpr ?_
      intro w hw
      let w' : EuclideanSpace ℝ (Fin 3 × Fin 3) := matrixToEuclidean (euclideanMatrixSymmetrization w)
      have hsymm : euclideanMatrixSymmetrization w = euclideanMatrixSymmetrization w' := by
        change euclideanMatrixSymmetrization w = euclideanMatrixSymmetrization (matrixToEuclidean (euclideanMatrixSymmetrization w))
        exact (euclideanMatrixSymmetrization_euclideanMatrixSymmetrization_matrixToEuclidean w).symm
      have hw' : w' ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) :=
        finiteSupportDirections_of_euclideanMatrixSymmetrization_eq hw hsymm
      let νT : Tensor04At (I := I) (M := M) x := fiberOperatorTensor g (basisAt x) (euclideanMatrixSymmetrization w)
      have hνTalg : νT ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberOperatorTensor_mem_algebraic g (basisAt x) (euclideanMatrixSymmetrization_isSymm w)
      have hνTN : νT ∈ fiberHamiltonIveyNormalDirections basisAt x := by
        unfold fiberHamiltonIveyNormalDirections
        refine ⟨hνTalg, ?_⟩
        have hfs' : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩) ∈
            finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
          rw [show matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩) = w' by
            dsimp [νT]
            rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
              (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j) (euclideanMatrixSymmetrization_isSymm w)]]
          exact hw'
        exact (mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ
          (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩))).mp hfs'
      have hieq : inner0S (I := I) g x 4 A νT =
          4 * inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) := by
        have h4 := inner0S_fiberOperatorTensor_eq g (basisAt x) (horth0 x) hA (euclideanMatrixSymmetrization_isSymm w)
        rw [h4]
      have hsup' : fiberHamiltonIveySupport basisAt K τ x νT =
          4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' := by
        rw [fiberHamiltonIveySupport_eq basisAt K τ x hνTalg]
        congr 1
        rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
          (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j) (euclideanMatrixSymmetrization_isSymm w)]
      have hmain := hle νT hνTN
      rw [hieq, hsup'] at hmain
      have hwle : inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) ≤
          hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' := by
        nlinarith
      have hsupEq : hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' =
          hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w :=
        (hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_of_euclideanMatrixSymmetrization_eq hK hτ (v := w) (w := w') hw hsymm).symm
      have hinnerEq : inner ℝ w (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) =
          inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) := by
        rw [inner_matrixToEuclidean_symm w (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩) hmatAherm]
      rw [hinnerEq]
      rwa [← hsupEq]
    exact ⟨hA, by
      simpa [euclideanToMatrix_matrixToEuclidean] using
        (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ
          (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩))).mp hmatA'⟩

private noncomputable def curvatureMatrixLinearMap
    (basisAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x)) (x : M) :
    algebraicCurvatureTensorSubmodule (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) where
  toFun A := matrixToEuclidean
    (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
      (A : Tensor04At (I := I) (M := M) x))
  map_add' A B := by
    ext ij
    simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]
  map_smul' c A := by
    ext ij
    simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (K τ : ℝ) :
    (fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
      matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
        (A : Tensor04At (I := I) (M := M) x))) ''
      ((fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        (A : Tensor04At (I := I) (M := M) x)) ⁻¹'
        fiberHamiltonIveyRegion (I := I) basisAt K τ x)
    = hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  classical
  ext q
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [Set.mem_preimage] at hA
    rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean] at hA
    exact hA.2
  · intro hq
    have hmat_mem : euclideanToMatrix q ∈ hamiltonIveyConvexMatrixRegion K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff] at hq
      simpa [euclideanToMatrix_matrixToEuclidean] using hq
    have hherm : (euclideanToMatrix q).IsHermitian := by
      rw [hamiltonIveyConvexMatrixRegion] at hmat_mem
      exact hmat_mem.1
    have hsymm : (euclideanToMatrix q).IsSymm := by
      rw [Matrix.IsSymm]
      ext i j
      have h := congrFun (congrFun hherm i) j
      simpa [Matrix.conjTranspose, Matrix.transpose_apply, star_trivial] using h
    let A₀ : Tensor04At (I := I) (M := M) x :=
      fiberOperatorTensor (I := I) g (basisAt x) (euclideanToMatrix q)
    have hA₀ : A₀ ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      fiberOperatorTensor_mem_algebraic (I := I) g (basisAt x) hsymm
    have hmat : tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀ =
        euclideanToMatrix q := by
      exact tensor04CurvatureOperatorMatrixAt_fiberOperatorTensor
        (I := I) g (basisAt x) horth (euclideanToMatrix q)
    refine ⟨⟨A₀, hA₀⟩, ?_, ?_⟩
    · rw [Set.mem_preimage]
      rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
      constructor
      · exact hA₀
      · change matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) ∈
            hamiltonIveyConvexMatrixRegionEuclidean K τ
        rw [hmat]
        rw [matrixToEuclidean_euclideanToMatrix]
        exact hq
    · change matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) = q
      rw [hmat]
      exact matrixToEuclidean_euclideanToMatrix q

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveySupport_eq_sSup
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ fiberHamiltonIveyNormalDirections basisAt x) :
    fiberHamiltonIveySupport basisAt K τ x ν =
      sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
  rcases hν with ⟨hνalg, hcond⟩
  classical
  have _ : IsManifold I 1 M := inferInstance
  let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let _ : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let N := algebraicCurvatureTensorSubmodule (I := I) (M := M) x
  let L : N →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    curvatureMatrixLinearMap (I := I) (M := M) basisAt x
  let m : Tensor04At (I := I) (M := M) x → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun B => matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) B)
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    hamiltonIveyConvexMatrixRegionEuclidean K τ
  let mν : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hνalg⟩)
  let a : N := ⟨ν, hνalg⟩
  have hLa : L a = mν := rfl
  have hzero : matrixToEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
        (0 : Tensor04At (I := I) (M := M) x)) = 0 := by
    ext ij
    simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt, tensor04StandardAt]
  have hL : ∀ B : N, ‖B‖ = 2 * ‖L B‖ := by
    intro B
    have h := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
      (I := I) (M := M) g x (basisAt x) (horth0 x) B 0
    simpa [L, curvatureMatrixLinearMap, dist_eq_norm, hzero] using h
  have himg : (fun B : N => L B) ''
      ((fun B : N => (B : Tensor04At (I := I) (M := M) x)) ⁻¹'
        fiberHamiltonIveyRegion (I := I) basisAt K τ x) = S := by
    simpa [L, m, S, curvatureMatrixLinearMap, fiberHamiltonIveyRegion] using
      fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
        (I := I) g x basisAt (horth0 x) K τ
  have hsurj : ∀ z ∈ S, ∃ B : N, L B = z := by
    intro z hz
    have hz' : z ∈ (fun B : N => L B) ''
        ((fun B : N => (B : Tensor04At (I := I) (M := M) x)) ⁻¹'
          fiberHamiltonIveyRegion (I := I) basisAt K τ x) := by
      rwa [himg]
    rcases hz' with ⟨B, -, hBz⟩
    exact ⟨B, hBz⟩
  have hνm : mν ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
    rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
    exact hcond
  have hνL : L a ∈ finiteSupportDirections S := by
    rw [hLa]
    exact hνm
  have hsup := supportFunction_preimage_eq_mul_sq_supportFunction L (c := 2)
    hL S hsurj a (nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ) hνL
  have hEq := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ mν hνm
  have hsupp : fiberHamiltonIveySupport basisAt K τ x ν = 4 * supportFunction S mν := by
    rw [fiberHamiltonIveySupport_eq basisAt K τ x hνalg]
    rw [hEq]
  have hsup' : supportFunction (L ⁻¹' S) a = 4 * supportFunction S mν := by
    rw [hsup, hLa]
    norm_num
  have hinner (q : Tensor04At (I := I) (M := M) x) :
      inner0S (I := I) g x 4 q ν = inner ℝ ν q := by
    rw [inner0S_symm (I := I) g x q ν]
    rfl
  have hLHS : supportFunction (L ⁻¹' S) a =
      sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
    have hpre_eq : L ⁻¹' S =
        Subtype.val ⁻¹' ((N : Set (Tensor04At (I := I) (M := M) x)) ∩ m ⁻¹' S) := by
      ext B
      simp [L, curvatureMatrixLinearMap, m]
    rw [hpre_eq]
    rw [supportFunction_submodule_eq_of_subset N
      (T := (N : Set (Tensor04At (I := I) (M := M) x)) ∩ m ⁻¹' S)
      (ν := ν) inter_subset_left hνalg]
    unfold supportFunction
    congr 1
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q ∈ fiberHamiltonIveyRegion basisAt K τ x := by
        simpa [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean, m, S, N] using hq
      exact ⟨q, hq', (hinner q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : q ∈ (N : Set (Tensor04At (I := I) (M := M) x)) ∩ m ⁻¹' S := by
        simpa [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean, m, S, N] using hq
      exact ⟨q, hq', hinner q⟩
  rw [hsupp, ← hsup', hLHS]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem mem_fiberHamiltonIveyNormalDirections_iff
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {ν : Tensor04At (I := I) (M := M) x} :
    ν ∈ fiberHamiltonIveyNormalDirections basisAt x ↔
      ∃ h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
        matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩) ∈
          finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  unfold fiberHamiltonIveyNormalDirections
  constructor <;> rintro ⟨hν, hc⟩ <;> refine ⟨hν, ?_⟩
  · rwa [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
  · rwa [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ] at hc

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_normal
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {p : Tensor04At (I := I) (M := M) x}
    {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hnormal : ∀ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x → inner0S (I := I) g x 4 ν (q - p) ≤ 0) :
    ν ∈ fiberHamiltonIveyNormalDirections basisAt x := by
  unfold fiberHamiltonIveyNormalDirections
  refine ⟨hν, ?_⟩
  rw [← mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
  have hbdd : BddAbove {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 ν q} := by
    refine ⟨inner0S (I := I) g x 4 ν p, ?_⟩
    rintro x ⟨q, hq, rfl⟩
    have hqle : inner0S (I := I) g x 4 ν q - inner0S (I := I) g x 4 ν p ≤ 0 := by
      have h := hnormal q hq
      rw [inner0S_sub_right g x ν q p] at h
      linarith
    linarith
  unfold finiteSupportDirections
  refine ⟨inner0S (I := I) g x 4 ν p / 4, ?_⟩
  rintro x ⟨c, hc, rfl⟩
  let q := fiberOperatorTensor g (basisAt x) (euclideanToMatrix c)
  have hqalg : q ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    fiberOperatorTensor_mem_algebraic g (basisAt x)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)
  have hqregion : q ∈ fiberHamiltonIveyRegion basisAt K τ x := by
    refine ⟨hqalg, ?_⟩
    rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
      (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
    exact (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ c).mp hc
  have hle : inner0S (I := I) g x 4 ν q ≤ inner0S (I := I) g x 4 ν p := by
    have hqle : inner0S (I := I) g x 4 ν q - inner0S (I := I) g x 4 ν p ≤ 0 := by
      have h := hnormal q hqregion
      rw [inner0S_sub_right g x ν q p] at h
      linarith
    linarith
  have h4 : 4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) c =
      inner0S (I := I) g x 4 ν q := by
    have h4' := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x)
      ⟨ν, hν⟩ ⟨q, hqalg⟩
    rw [h4']
    congr 1
    rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
      (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
    rw [matrixToEuclidean_euclideanToMatrix]
    rw [real_inner_comm]
  have hle4 : 4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) c ≤
      inner0S (I := I) g x 4 ν p := by
    rw [h4]
    exact hle
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr hle4

private theorem infDist_subtype_eq_of_subset {E : Type*} [PseudoMetricSpace E]
    {s T : Set E} (hT : T ⊆ s) {x : E} (hx : x ∈ s) :
    Metric.infDist (⟨x, hx⟩ : s) (Subtype.val ⁻¹' T) = Metric.infDist x T := by
  by_cases hne : T.Nonempty
  · have hpre : (Subtype.val ⁻¹' T : Set s).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨⟨y, hT hy⟩, hy⟩
    apply le_antisymm
    · refine le_of_forall_pos_le_add ?_
      intro ε hε
      obtain ⟨y, hyT, hy⟩ :=
        (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ hε)
      have hb : (⟨y, hT hyT⟩ : s) ∈ Subtype.val ⁻¹' T := hyT
      have h := Metric.infDist_le_dist_of_mem (x := (⟨x, hx⟩ : s))
        (y := (⟨y, hT hyT⟩ : s)) hb
      have hd : dist (⟨x, hx⟩ : s) (⟨y, hT hyT⟩ : s) = dist x y := rfl
      rw [hd] at h
      linarith
    · refine le_of_forall_pos_le_add ?_
      intro ε hε
      obtain ⟨b, hb, hbdist⟩ :=
        (Metric.infDist_lt_iff hpre).mp (lt_add_of_pos_right _ hε)
      have h := Metric.infDist_le_dist_of_mem (s := T) (x := x) hb
      have hd : dist x (b : E) = dist (⟨x, hx⟩ : s) b := rfl
      rw [hd] at h
      linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    subst T
    simp [Metric.infDist_empty]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem infDist_fiberHamiltonIveyRegion_eq_two_mul_matrixInfDist_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ}
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
    letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
    Metric.infDist A (fiberHamiltonIveyRegion (I := I) basisAt K τ x) =
      2 * Metric.infDist
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let _ : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let N := algebraicCurvatureTensorSubmodule (I := I) (M := M) x
  let L : N →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    curvatureMatrixLinearMap (I := I) (M := M) basisAt x
  let m : Tensor04At (I := I) (M := M) x → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun B => matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) B)
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    hamiltonIveyConvexMatrixRegionEuclidean K τ
  let a : N := ⟨A, hA⟩
  have hzero : matrixToEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
        (0 : Tensor04At (I := I) (M := M) x)) = 0 := by
    ext ij
    simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt, tensor04StandardAt]
  have hL : ∀ B : N, ‖B‖ = 2 * ‖L B‖ := by
    intro B
    have h := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
      (I := I) (M := M) g x (basisAt x) horth B 0
    simpa [L, curvatureMatrixLinearMap, dist_eq_norm, hzero] using h
  have himg : (fun B : N => L B) ''
      ((fun B : N => (B : Tensor04At (I := I) (M := M) x)) ⁻¹'
        fiberHamiltonIveyRegion (I := I) basisAt K τ x) = S := by
    simpa [L, m, S, curvatureMatrixLinearMap, fiberHamiltonIveyRegion] using
      fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
        (I := I) g x basisAt horth K τ
  have hsurj : ∀ z ∈ S, ∃ B : N, L B = z := by
    intro z hz
    have hz' : z ∈ (fun B : N => L B) ''
        ((fun B : N => (B : Tensor04At (I := I) (M := M) x)) ⁻¹'
          fiberHamiltonIveyRegion (I := I) basisAt K τ x) := by
      rwa [himg]
    rcases hz' with ⟨B, -, hBz⟩
    exact ⟨B, hBz⟩
  have hmain := Metric.infDist_preimage_eq_mul_infDist_of_norm_smul L (c := 2)
    (by norm_num) hL S hsurj a
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  change Metric.infDist A (N ∩ m ⁻¹' S) = 2 * Metric.infDist (m A) S
  have hset : L ⁻¹' S =
      Subtype.val ⁻¹' ((N : Set (Tensor04At (I := I) (M := M) x)) ∩ m ⁻¹' S) := by
    ext B
    simp [L, curvatureMatrixLinearMap, m]
  rw [← infDist_subtype_eq_of_subset (s := N)
    (T := (N : Set (Tensor04At (I := I) (M := M) x)) ∩ m ⁻¹' S)
    (x := A) inter_subset_left hA]
  have hmain' := hmain
  rw [hset] at hmain'
  exact hmain'

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixEuclidean_infDist_eq_of_orthonormal_bases
    (g : SmoothRiemannianMetric I M) (x : M)
    (b b' : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : OrthonormalBasisAt (I := I) g x b)
    (hb' : OrthonormalBasisAt (I := I) g x b')
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) :
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) =
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)
  let O : Matrix (Fin 3) (Fin 3) ℝ := bivectorFrameChangeMatrix (I := I) g b b'
  have hconj : tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x) = O.transpose * Mat * O := by
    simpa [Mat, O] using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal (I := I) (M := M) g b b' hb A
  have hOorth : O * O.transpose = 1 := by
    simpa [O] using bivectorFrameChangeMatrix_mul_transpose_of_orthonormal (I := I) (M := M) g b b' hb hb'
  calc
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ)
        = Metric.infDist (matrixToEuclidean Mat) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rfl
    _ = Metric.infDist (matrixToEuclidean (O.transpose * Mat * O)) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
          exact infDist_matrixToEuclidean_orthogonal_conj hK hτ Mat O hOorth
    _ = Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
          (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rw [hconj]
end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
