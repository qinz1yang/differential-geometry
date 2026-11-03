module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.FiberRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Pinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Transport
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.FrameChange

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem curvatureOperatorRegionPropagationOn_of_fiberRegion_mem
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {K : ℝ}
    (hC : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈
        fiberHamiltonIveyRegion basisAt K t x) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
        ∃ _horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis,
          curvatureOperatorMatrixAt (I := I) x basis
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩ ∈
            hamiltonIveyConvexMatrixRegion K t := by
  intro t ht x
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hmovingOrth : OrthonormalBasisAt (I := I) (S.base.metric t) x moving :=
    uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht
  have hA : uhlenbeckPulledRm04At S basisAt iota t x ∈
      fiberHamiltonIveyRegion basisAt K t x := hC t ht x
  rcases hA with ⟨hAlg, hmat⟩
  have hwitness : ∀ (h h' : uhlenbeckPulledRm04At S basisAt iota t x ∈
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x),
      curvatureOperatorMatrixAt (I := I) x (basisAt x)
          ⟨uhlenbeckPulledRm04At S basisAt iota t x, h⟩ =
        curvatureOperatorMatrixAt (I := I) x (basisAt x)
          ⟨uhlenbeckPulledRm04At S basisAt iota t x, h'⟩ := by
    intro h h'
    ext i j
    rfl
  have hmat' : curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x,
          uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (M := M) S basisAt iota t x⟩ ∈
      hamiltonIveyConvexMatrixRegion K t := by
    rwa [hwitness hAlg (uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (M := M) S basisAt iota t x)] at hmat
  have htransfer := curvatureOperatorMatrixAt_pulledTensor_eq_original_moving
    (I := I) (M := M) hT S basisAt iota hiota0 hgram ht x
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hmat'' : curvatureOperatorMatrixAt (I := I) x moving A ∈
      hamiltonIveyConvexMatrixRegion K t := by
    rw [← htransfer]
    exact hmat'
  have hdimt : Module.finrank Real (TangentSpace I x) = 3 := by
    rw [Module.finrank_eq_card_basis moving, Fintype.card_fin]
  let alt : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    Classical.choose (exists_orthonormalBasisAt (I := I) (S.base.metric t) x hdimt)
  have halt : OrthonormalBasisAt (I := I) (S.base.metric t) x alt :=
    Classical.choose_spec (exists_orthonormalBasisAt (I := I) (S.base.metric t) x hdimt)
  have hC : ∀ O : Matrix (Fin 3) (Fin 3) Real,
      O.transpose * O = 1 → ∀ B : Matrix (Fin 3) (Fin 3) Real,
        B ∈ hamiltonIveyConvexMatrixRegion K t →
          O.transpose * B * O ∈ hamiltonIveyConvexMatrixRegion K t := by
    intro O hO B hB
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj
      (K := K) (τ := t) hO (mul_eq_one_comm.mp hO)).mp hB
  have haltmem : curvatureOperatorMatrixAt (I := I) x alt A ∈
      hamiltonIveyConvexMatrixRegion K t :=
    (curvatureOperatorMatrixAt_mem_iff_of_orthonormalBasis
      (I := I) (S.base.metric t) hC hmovingOrth halt A).mp hmat''
  exact ⟨alt, halt, haltmem⟩

omit [SigmaCompactSpace M] in
theorem uhlenbeckPulledRm04At_initial_mem_fiberHamiltonIveyRegion
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {K : ℝ} (hK : 0 < K) (x : M)
    (hinit : curvatureOperatorLowerBoundAt (I := I) (S.base.metric 0) x
      ⟨S.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric 0) x⟩ K) :
    uhlenbeckPulledRm04At S basisAt iota 0 x ∈
      fiberHamiltonIveyRegion basisAt K 0 x := by
  have hzero : uhlenbeckPulledRm04At S basisAt iota 0 x = S.base.rm04 0 x :=
    uhlenbeckPulledRm04At_zero_eq_rm04 S basisAt iota hiota0 x
  rw [hzero]
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric 0) x⟩
  have hdim : Module.finrank Real (TangentSpace I x) = 3 := by
    rw [Module.finrank_eq_card_basis (basisAt x), Fintype.card_fin]
  let b : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    Classical.choose (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x hdim)
  have hb : OrthonormalBasisAt (I := I) (S.base.metric 0) x b :=
    Classical.choose_spec (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x hdim)
  have hbregion : curvatureOperatorMatrixAt (I := I) x b A ∈
      hamiltonIveyConvexMatrixRegion K 0 :=
    curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
      (I := I) (M := M) S hK b hb hinit
  have hC : ∀ O : Matrix (Fin 3) (Fin 3) Real,
      O.transpose * O = 1 → ∀ B : Matrix (Fin 3) (Fin 3) Real,
        B ∈ hamiltonIveyConvexMatrixRegion K 0 →
          O.transpose * B * O ∈ hamiltonIveyConvexMatrixRegion K 0 := by
    intro O hO B hB
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj
      (K := K) (τ := 0) hO (mul_eq_one_comm.mp hO)).mp hB
  refine ⟨metricRm04At_mem_algebraicCurvatureTensorSubmodule
    (I := I) (S.base.metric 0) x, ?_⟩
  change curvatureOperatorMatrixAt (I := I) x (basisAt x) A ∈
    hamiltonIveyConvexMatrixRegion K 0
  exact (curvatureOperatorMatrixAt_mem_iff_of_orthonormalBasis
    (I := I) (S.base.metric 0) hC hb (horth0 x) A).mp hbregion

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma curvatureOperatorMatrixAt_independent_of_membership
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x)
    (h h' : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorMatrixAt (I := I) x basis ⟨A, h⟩ =
      curvatureOperatorMatrixAt (I := I) x basis ⟨A, h'⟩ := by
  ext i j
  rfl

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
theorem curvatureOperatorRegionPropagationOn_timeShift
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {K t0 T : ℝ} :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) (S.timeShift t0) K 0 T →
      curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  intro hprop t ht x
  rcases hprop (t - t0) (by
    rw [Set.mem_Icc] at ht ⊢
    constructor <;> linarith) x with ⟨basis, horth, hmem⟩
  refine ⟨basis, ?_, ?_⟩
  · simpa [SolutionOn.timeShift, SolutionFamily.timeShift] using horth
  · have hrm_shift : (S.timeShift t0).base.rm04 (t - t0) x = S.base.rm04 t x := by
      simp [SolutionOn.timeShift, SolutionFamily.timeShift, SolutionFamily.rm04,
        show (t - t0) + t0 = t by ring]
    have hmem' : curvatureOperatorMatrixAt (I := I) x basis
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ ∈
        hamiltonIveyConvexMatrixRegion K (t - t0) := by
      have hsub : (⟨(S.timeShift t0).base.rm04 (t - t0) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I)
              ((S.timeShift t0).base.metric (t - t0)) x⟩ :
            algebraicCurvatureTensorSubmodule (I := I) (M := M) x) =
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
        apply Subtype.ext
        exact hrm_shift
      have hmatEq : curvatureOperatorMatrixAt (I := I) x basis
            ⟨(S.timeShift t0).base.rm04 (t - t0) x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I)
                ((S.timeShift t0).base.metric (t - t0)) x⟩ =
          curvatureOperatorMatrixAt (I := I) x basis
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩ := by
        rw [hsub]
      have hmemAt : curvatureOperatorMatrixAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ ∈
          hamiltonIveyConvexMatrixRegion K ((t - t0) - 0) := by
        rw [hmatEq] at hmem
        exact hmem
      rwa [show (t - t0) - 0 = t - t0 by ring] at hmemAt
    exact hmem'

end DifferentialGeometry.RicciFlow

end
