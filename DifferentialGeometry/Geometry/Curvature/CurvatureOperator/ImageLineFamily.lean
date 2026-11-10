module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ImageLine

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_common_parallel_unit_section_of_curvatureOperatorImageAnnihilator_eq
    {A : Type*} (g : A → SmoothRiemannianMetric I M) (a₀ : A)
    (hdim : Module.finrank ℝ E = 3)
    (hrank : ∀ a y, Module.finrank ℝ (curvatureOperatorImageAt (g a) y
      ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩) = 1)
    (hkernel : ∀ a, IsParallelContinuousAlternatingSubmoduleFamily (g a)
      (fun y => curvatureOperatorKernelAt (g a) y
        ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩))
    (hline : ∀ a y, curvatureOperatorImageAnnihilatorAt (g a) y
      ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩ =
        curvatureOperatorImageAnnihilatorAt (g a₀) y
          ⟨metricRm04At (g a₀) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a₀) y⟩)
    (hdual : ∀ a y, ∀ v ∈ curvatureOperatorImageAnnihilatorAt (g a₀) y
      ⟨metricRm04At (g a₀) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a₀) y⟩,
      ∀ w, (g a).inner y v w = (g a₀).inner y v w)
    (x : M) :
    ∃ (U : Set M) (s : Cₛ^∞⟮I; E, TangentSpace I⟯),
      IsOpen U ∧ x ∈ U ∧
      (∀ a y, y ∈ U → s y ∈ curvatureOperatorImageAnnihilatorAt (g a) y
        ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩) ∧
      (∀ a y, y ∈ U → (g a).inner y (s y) (s y) = 1) ∧
      (∀ a y, y ∈ U → ∀ v : TangentSpace I y, (leviCivitaConnection (g a)) s y v = 0) ∧
      ∀ a y, y ∈ U → ∀ v : TangentSpace I y,
        (g a).inner y (s y) v = (g a₀).inner y (s y) v := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hex a := exists_smooth_parallel_curvatureOperatorImageLine (I := I) (M := M) hdim (g a)
    (metricRm04 (I := I) (M := M) (g a))
    (fun y : M => metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) (g a) y)
    (hrank a) (hkernel a)
  obtain ⟨L, hLrank, hLfiber, hLparallel⟩ := hex a₀
  obtain ⟨U, s, hU, hxU, hs_mem, hs_unit, -⟩ :=
    L.exists_local_parallel_unit_section_of_rank_eq_one (g a₀) hLrank hLparallel x
  have hmem a y (hy : y ∈ U) : s y ∈ curvatureOperatorImageAnnihilatorAt (I := I) (M := M) (g a) y
      ⟨metricRm04At (I := I) (M := M) (g a) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) (g a) y⟩ := by
    rw [hline a y]
    exact hLfiber y ▸ hs_mem y hy
  have hinner a y (hy : y ∈ U) v : (g a).inner y (s y) v = (g a₀).inner y (s y) v :=
    hdual a y (s y) (hmem a₀ y hy) v
  have hunit a y (hy : y ∈ U) : (g a).inner y (s y) (s y) = 1 :=
    (hinner a y hy (s y)).trans (hs_unit y hy)
  refine ⟨U, s, hU, hxU, hmem, hunit, ?_, hinner⟩
  intro a y hy v
  obtain ⟨La, hLarank, hLafiber, hLaparallel⟩ := hex a
  exact La.covariantDerivative_eq_zero_of_unit_of_rank_eq_one (g a) hLarank hLaparallel
    U hU s (fun z hz => (hLafiber z).symm ▸ hmem a z hz)
    (hunit a) y hy v

end DifferentialGeometry.Geometry.Curvature
