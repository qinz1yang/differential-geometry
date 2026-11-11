module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.NullSectionalRankRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.TerminalConstantRankFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian

universe uHF

variable {H : Type uHF} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{0, 0, uHF} (I := I) D)

local instance terminalRankKernelTopology : TopologicalSpace F.M := F.topology
local instance terminalRankKernelCharted : ChartedSpace H F.M := F.charted
local instance terminalRankKernelSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalRankKernelC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalRankKernelC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalRankKernelT2 : T2Space F.M := F.t2

theorem terminalConstantRankParallelKernel_of_kernelParallel
    {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (hnotpos : ¬ DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I)
      (F.S.base.metric 0))
    (hne_two : ∀ x : F.M, Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
        ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric 0) x⟩) ≠ 2)
    (hrank : ∃ q : ℕ, ∀ x : F.M, Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
        ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric 0) x⟩) = q)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily (F.S.base.metric 0)
      (fun x => curvatureOperatorKernelAt (I := I) (F.S.base.metric 0) x
        ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric 0) x⟩)) :
    TerminalConstantRankParallelKernel (I := I) F := by
  let A : ∀ x : F.M,
      algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x :=
    fun x => ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.base.metric 0) x⟩
  have hdimE : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hdimx (x : F.M) : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (show Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) from rfl).trans hdimE
  have hcone : ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.base.metric 0) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro x
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h0 : (0 : ℝ) ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
    have h := hK.nonnegativeCurvatureOperator 0 h0 x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using h
  have hnotAll : ¬ ∀ x : F.M,
      CurvatureOperatorPositiveAt (I := I) (M := F.M) (F.S.base.metric 0) x :=
    fun h => hnotpos
      ((hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        (I := I) (M := F.M) (F.S.base.metric 0) hdimE).mpr h)
  obtain ⟨x₀, a, b, hgram, hsec⟩ :=
    exists_nullPlane_of_not_forall_curvatureOperatorPositiveAt (I := I) (M := F.M)
      (F.S.base.metric 0) hdimE hcone hnotAll
  have hmin_le : leastCurvatureOperatorEigenvalueAt (I := I) (F.S.base.metric 0) x₀
      (A x₀) ≤ 0 := by
    obtain ⟨basis, horth⟩ :=
      exists_orthonormalBasisAt (I := I) (F.S.base.metric 0) x₀ (hdimx x₀)
    have hbound : curvatureOperatorLowerBoundAt (I := I) (F.S.base.metric 0) x₀ (A x₀)
        (-(leastCurvatureOperatorEigenvalueAt (I := I) (F.S.base.metric 0) x₀
          (A x₀))) :=
      (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
        (I := I) (g := F.S.base.metric 0) (x := x₀) (A := A x₀)
        basis horth).mpr le_rfl
    have hquad := hbound 1 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => a)
      (fun _ : Fin 1 => b)
    have hquad0 : algebraicCurvatureOperatorQuadraticEval (I := I) (M := F.M) (A x₀)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) = 0 := by
      simpa only [A, metricRm04_apply, algebraicCurvatureOperatorQuadraticEval,
        Fin.sum_univ_one, one_mul, metricRm04StandardAt] using hsec
    have hidpos : 0 < algebraicCurvatureIdentityQuadraticEval (I := I)
        (F.S.base.metric 0) (fun _ : Fin 1 => 1) (fun _ : Fin 1 => a)
        (fun _ : Fin 1 => b) := by
      simpa only [algebraicCurvatureIdentityQuadraticEval, Fin.sum_univ_one, one_mul,
        (F.S.base.metric 0).symm x₀ b a, ← pow_two, one_pow] using hgram
    rw [hquad0, zero_add] at hquad
    nlinarith [hquad, hidpos]
  have hne_three : Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x₀ (A x₀)) ≠ 3 := by
    intro hthree
    have hpos := leastCurvatureOperatorEigenvalueAt_pos_of_image_finrank_eq_three
      (I := I) (M := F.M) (F.S.base.metric 0) x₀ (hdimx x₀) (A x₀)
      (by simpa only [A, metricRm04_apply, metricAlgebraicCurvatureTensorAt] using hcone x₀) hthree
    linarith
  have hle_three : Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x₀ (A x₀)) ≤ 3 := by
    have hfiber : Module.finrank ℝ
        (TangentSpace I x₀ [⋀^Fin 2]→L[ℝ] ℝ) = 3 := by
      rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap, hdimx x₀]
      norm_num
    exact (Submodule.finrank_le _).trans_eq hfiber
  obtain ⟨q, hq⟩ := hrank
  have hq01 : q = 0 ∨ q = 1 := by
    have hqx : Module.finrank ℝ
        (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x₀ (A x₀)) = q := by
      simpa only [A] using hq x₀
    have hne2 : Module.finrank ℝ
        (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x₀ (A x₀)) ≠ 2 := by
      simpa only [A] using hne_two x₀
    omega
  refine ⟨q, ?_, ?_, hkernel⟩
  · rcases hq01 with h | h <;> simp [h]
  · simpa only [A] using hq

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
