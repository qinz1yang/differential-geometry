import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderExistence
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import DifferentialGeometry.Topology.Homology.PathCones
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Topology.Manifold.AddCircle.Descent
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPersistence
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLinkDirections
import DifferentialGeometry.Topology.PiecewiseLinear.ChartLocalApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.CompactRelativeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.DiskFilling
import DifferentialGeometry.Topology.PiecewiseLinear.LevelConvexification
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremDiskCircleStep
import DifferentialGeometry.Topology.PiecewiseLinear.PLSphereLocallyPlanar
import DifferentialGeometry.Topology.PiecewiseLinear.ParametricTriangleHeightCut
import DifferentialGeometry.Topology.PiecewiseLinear.Section34AnnulusCircleDichotomy
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CylindricalStripCrosscuts
import DifferentialGeometry.Topology.PiecewiseLinear.Section34DisjointMeridianDisk
import DifferentialGeometry.Topology.PiecewiseLinear.Section34Endpoint
import DifferentialGeometry.Topology.PiecewiseLinear.Section34InnerTubeBicollar
import DifferentialGeometry.Topology.PiecewiseLinear.Section34MeridianNormalization
import DifferentialGeometry.Topology.PiecewiseLinear.Section34NullMeridianReturningDisk
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PiercingAnnularBand
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PiercingConfiguration
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PiercingNonempty
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingPolygonDisk
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSlabDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.TaperedInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionRegularity
import DifferentialGeometry.Topology.PlanarJordan.ClosedInterior
import DifferentialGeometry.Topology.VectorField.DiffeomorphLinearization
import DifferentialGeometry.Topology.VectorField.Linearization

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_cylinder_with_meridian
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {J : Set F} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 3 M).space)
    (hnull : (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 M)),
      continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic)
    (hess : ¬ (⟨inclusion hJB, continuous_inclusion hJB⟩ :
      C(J, (boundaryComplex 3 M).space)).Nullhomotopic) :
    ∃ (g : E × ℝ → F) (q : (Fin 3 → ℝ) → F),
      IsCylindricalDiagram g D.space M.space ∧
      (∀ x ∈ D.space, g (x, 0) = g (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' (D.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 = J ∧ (g '' (D.space ×ˢ {1 / 2})) ⊆ M.space := by
  obtain ⟨r, hr, hpos⟩ := hf.exists_meridian_position D M hD hM hends hdim hJ hJB hnull hess
  obtain ⟨σ, hσ, hfinal, hdis⟩ := hpos.exists_disjoint_image D M hD hM hf hends hdim hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
  obtain ⟨f', hf', hslice, -, -⟩ := hf.exists_seam_rotation hD.isPolyhedron hends hr01
  have hends' : ∀ x ∈ D.space, f' (x, 0) = f' (x, 1) :=
    fun x hx => (hslice x hx).1.trans (hslice x hx).2.symm
  have hzero : f' '' (D.space ×ˢ ({0} : Set ℝ)) = f '' (D.space ×ˢ {r}) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(x, r), ⟨hx, rfl⟩, (hslice x hx).1.symm⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have htr : t = r := ht
      subst t
      exact ⟨(x, 0), ⟨hx, rfl⟩, (hslice x hx).1⟩
  have hsideEq := hf'.image_side_eq_boundaryComplex D M hD hM hdim
  have hnewSide : σ '' J ⊆ f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) := by
    rw [hsideEq]
    exact hfinal.boundary
  have hnewEss : ¬ (⟨inclusion hnewSide, continuous_inclusion hnewSide⟩ :
      C(σ '' J, f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))).Nullhomotopic := by
    intro hn
    apply hfinal.boundaryEssential
    let e : C(f' '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1),
        (boundaryComplex 3 M).space) := Homeomorph.setCongr hsideEq
    convert hn.comp_right e using 1
    ext x
    rfl
  obtain ⟨H, q, -, hg, hge, hq, hqJ, hsub⟩ :=
    hf'.exists_original_meridian_disk_of_disjoint_image D hD hends' hσ hJ
      (hJB.trans (boundaryComplex_space_subset 3 M)) hnewSide (hzero.symm ▸ hdis) hnewEss
  exact ⟨H ∘ f', q, hg, hge, hq, hqJ, hsub⟩

end DifferentialGeometry.Topology.PiecewiseLinear
