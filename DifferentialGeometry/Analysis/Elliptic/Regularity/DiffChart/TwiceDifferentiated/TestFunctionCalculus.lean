module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.EffectiveSource
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.ThirdMixedPartial
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.WeakPartialOnVolume
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_partial_zero_outside_tsupport
    {ψ : EuclN → ℝ} (x : EuclN) (hx : x ∉ tsupport ψ)
    (l : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) x = 0 := by
  have h_compl_open : IsOpen ((tsupport ψ)ᶜ) := (isClosed_tsupport _).isOpen_compl
  have h_fderiv_eq : fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) x =
        fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h_compl_open.mem_nhds hx] with y hy
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := ψ) hy]; simp
  rw [h_fderiv_eq]; simp




end DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated

end
