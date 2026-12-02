module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelAtlas
public import DifferentialGeometry.Topology.VectorBundle.NormPreservingDisc

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Manifold.RegularLevel

namespace DifferentialGeometry.Topology.VectorBundle

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

theorem exists_closedDisc_regularSublevelAtlas_diffeomorph {m : ℕ}
    (hd : Module.finrank ℝ (EB × F) = m + 1) (R : ℝ) (hR : 0 < R) :
    letI := closedDiscBundleChartedSpace (IB := IB) (V := V) hd R hR
    letI := (DifferentialGeometry.Topology.SmoothBoundaryAtlas.regularSublevel
      (bundleRadiusBoundaryModel (IB := IB) hd) (n := m) (Module.finrank_fin_fun ℝ)
      (radiusSquared_smooth (V := V) hd) (R ^ 2)
      (fun z hz => DifferentialGeometry.Topology.VectorBundle.radiusSquared_regular hd R hR z hz)).toChartedSpace
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (𝓡∂ (m + 1))
      {z : TotalSpace F V // fiberRadiusSquared z ≤ R ^ 2}
      ({z | fiberRadiusSquared z ≤ R ^ 2} : Set (TotalSpace F V)) ∞,
      ∀ z, (Φ z).val = z.val :=
  exists_sublevel_diffeomorph_regularSublevelAtlas (bundleRadiusBoundaryModel (IB := IB) hd)
    (radiusSquared_smooth hd)
    (fun z hz => DifferentialGeometry.Topology.VectorBundle.radiusSquared_regular hd R hR z hz)

end DifferentialGeometry.Topology.VectorBundle
