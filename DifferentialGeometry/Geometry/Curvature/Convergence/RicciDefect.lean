module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {l : Filter ι} [NeBot l]
  {g : ι → SmoothRiemannianMetric I M} {g₀ : SmoothRiemannianMetric I M}
  {t : ι → ℝ} {t₀ η : ℝ} {x : M}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricci_defect_le_of_tendsto (V : TangentSpace I x)
    (hRic : Tendsto (fun n => ricciTensor (g n) x V V) l
      (nhds (ricciTensor g₀ x V V)))
    (hInn : Tendsto (fun n => (g n).inner x V V) l (nhds (g₀.inner x V V)))
    (ht : Tendsto t l (nhds t₀))
    (h : ∀ᶠ n in l,
      |2 * t n * ricciTensor (g n) x V V + (g n).inner x V V| ≤
        η * (g n).inner x V V) :
    |2 * t₀ * ricciTensor g₀ x V V + g₀.inner x V V| ≤ η * g₀.inner x V V := by
  have hA : Tendsto
      (fun n => 2 * t n * ricciTensor (g n) x V V + (g n).inner x V V) l
      (nhds (2 * t₀ * ricciTensor g₀ x V V + g₀.inner x V V)) :=
    ((ht.const_mul 2).mul hRic).add hInn
  have hη : Tendsto (fun n => η * (g n).inner x V V) l
      (nhds (η * g₀.inner x V V)) :=
    hInn.const_mul η
  have hF : Tendsto
      (fun n => η * (g n).inner x V V -
        |2 * t n * ricciTensor (g n) x V V + (g n).inner x V V|) l
      (nhds (η * g₀.inner x V V -
        |2 * t₀ * ricciTensor g₀ x V V + g₀.inner x V V|)) :=
    hη.sub hA.abs
  have hnn : ∀ᶠ n in l,
      0 ≤ η * (g n).inner x V V -
        |2 * t n * ricciTensor (g n) x V V + (g n).inner x V V| :=
    h.mono fun _ hn => sub_nonneg.mpr hn
  exact sub_nonneg.mp (ge_of_tendsto hF hnn)

end DifferentialGeometry.Geometry.Curvature
