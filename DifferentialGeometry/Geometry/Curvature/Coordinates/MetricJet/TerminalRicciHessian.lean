import DifferentialGeometry.Geometry.Connection.ChartBridge.TensorDerivative
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

export DifferentialGeometry.Geometry.Connection (totalNabla0S_chartComponent)

open DifferentialGeometry.CheegerGromovCompactness

omit [FiniteDimensional ℝ E] in
theorem mapCInfConvergence_scalar_binopOn {W : Set E} (hW : IsOpen W)
    (B : ℝ × ℝ → ℝ) (hB : ContDiff ℝ ∞ B)
    {f h : ℕ → E → ℝ} {f₀ h₀ : E → ℝ}
    (hf : MapCInfConvergenceOnCompacts W f f₀) (hh : MapCInfConvergenceOnCompacts W h h₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) W) (hf₀c : ContDiffOn ℝ ∞ f₀ W)
    (hhc : ∀ n, ContDiffOn ℝ ∞ (h n) W) (hh₀c : ContDiffOn ℝ ∞ h₀ W) :
    MapCInfConvergenceOnCompacts W (fun n y => B (f n y, h n y)) (fun y => B (f₀ y, h₀ y)) := by
  exact MapCInfConvergenceOnCompacts.comp hW isOpen_univ
    (mapCInfConvergence_prodMk hW hf hh hfc hf₀c hhc hh₀c) (mapCInfConvergence_const B)
    (fun n => (hfc n).prodMk (hhc n)) (hf₀c.prodMk hh₀c)
    (fun _ => hB.contDiffOn) hB.contDiffOn (fun _ _ => Set.mem_univ _)
    (fun _ _ _ => Set.mem_univ _)

omit [FiniteDimensional ℝ E] in
theorem mapCInfConvergence_sumOn {J : Type*} {W : Set E} (hW : IsOpen W) (s : Finset J)
    {f : J → ℕ → E → ℝ} {f₀ : J → E → ℝ}
    (hf : ∀ i, MapCInfConvergenceOnCompacts W (f i) (f₀ i))
    (hfc : ∀ i n, ContDiffOn ℝ ∞ (f i n) W) (hf₀c : ∀ i, ContDiffOn ℝ ∞ (f₀ i) W) :
    MapCInfConvergenceOnCompacts W (fun n y => ∑ i ∈ s, f i n y) (fun y => ∑ i ∈ s, f₀ i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa only [Finset.sum_empty] using (mapCInfConvergence_const (fun _ : E => (0 : ℝ)) (U := W))
  | @insert i s his ih =>
      have hsum := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 + z.2)
        (contDiff_fst.add contDiff_snd) (hf i) ih (hfc i) (hf₀c i)
        (fun n => ContDiffOn.sum fun j _ => hfc j n) (ContDiffOn.sum fun j _ => hf₀c j)
      simpa only [Finset.sum_insert his] using hsum

end Geometry

section Flow

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Multilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
