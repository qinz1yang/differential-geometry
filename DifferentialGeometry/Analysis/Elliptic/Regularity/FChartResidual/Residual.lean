module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.DensityIdentification

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem smoothApproxSeq_smoothFChartResidual_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (n : ℕ) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (smoothFChartResidual (I := I) (M := M) g α
        (smoothApproxSeq (I := I) (M := M) g hu_h n))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
  memW1p_fChartResidual_smoothToH1Compl (I := I) (M := M) g α
    (smoothApproxSeq (I := I) (M := M) g hu_h n)

theorem smoothApproxSeq_smoothFChartResidual_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (n : ℕ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (smoothFChartResidual (I := I) (M := M) g α
        (smoothApproxSeq (I := I) (M := M) g hu_h n))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
  exact smoothApproxSeq_smoothFChartResidual_memW1p (I := I) (M := M) g α hu_h n




end DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual

end
