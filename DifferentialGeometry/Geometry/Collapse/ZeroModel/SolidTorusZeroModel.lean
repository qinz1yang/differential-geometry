import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelAtlasBridgeApplications
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.VectorBundle.CircleBase.OrthonormalFrame
import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusDiscApplications
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Manifold.RegularLevel

namespace DifferentialGeometry.Topology.VectorBundle

universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : AddCircle (1 : ℝ) → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V]

theorem nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orientable
    (hF : Module.finrank ℝ F = 2)
    (oV : DifferentialGeometry.Topology.Manifold.SmoothOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (TotalSpace F V)) :
    letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V)
      (finrank_real_prod_eq_three hF) 1 one_pos
    Nonempty (Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model
      (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier
      {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞) := by
  obtain ⟨s, hs, hon⟩ := exists_orthonormal_frame_of_orientable_totalSpace_circle hF oV
  exact nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orthonormal.{u} hF s hs hon

theorem exists_solidTorusCarrier_diffeomorph_regularSublevel_of_orientable
    (hF : Module.finrank ℝ F = 2)
    (oV : DifferentialGeometry.Topology.Manifold.SmoothOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (TotalSpace F V)) :
    letI := (DifferentialGeometry.Topology.SmoothBoundaryAtlas.regularSublevel
      (bundleRadiusBoundaryModel (IB := 𝓘(ℝ, ℝ)) (finrank_real_prod_eq_three hF)) (n := 2)
      finrank_morseModel
      (contMDiff_fiberRadiusSquared_boundaryModel (V := V) (finrank_real_prod_eq_three hF))
      (1 ^ 2) (fun z hz => mfderiv_fiberRadiusSquared_boundaryModel_ne_zero
        (finrank_real_prod_eq_three hF) one_pos z hz)).toChartedSpace
    ∃ Φ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model (𝓡∂ 3)
        DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier
        ({z | fiberRadiusSquared z ≤ 1 ^ 2} : Set (TotalSpace F V)) ∞,
      ∀ x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier,
        DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordHeight (x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{u}).val = 0 ↔
          ‖(Φ x).val.2‖ = 1 := by
  have hd := finrank_real_prod_eq_three hF
  let csNorm_LFR54P1 := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos
  let csDisc_LFR54P1 := closedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos
  let mfDisc_LFR54P1 := closedDiscBundle_isManifold (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos
  let csAtlas_LFR54P1 := (DifferentialGeometry.Topology.SmoothBoundaryAtlas.regularSublevel
      (bundleRadiusBoundaryModel (IB := 𝓘(ℝ, ℝ)) hd) (n := 2) finrank_morseModel
      (contMDiff_fiberRadiusSquared_boundaryModel (V := V) hd)
      (1 ^ 2) (fun z hz => mfderiv_fiberRadiusSquared_boundaryModel_ne_zero
        hd one_pos z hz)).toChartedSpace
  obtain ⟨Ψ⟩ := nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orientable.{u} hF oV
  let e := normClosedDiscSublevelHomeomorph (F := F) (V := V) 1 one_pos
  let csPull_LFR54P1 := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := MorseHalfSpace 2) e
  let DS := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := morseModelWithCornersHalfSpace 2) (n := ∞) e
  obtain ⟨Φ₂, hΦ₂⟩ := exists_closedDisc_regularSublevelAtlas_diffeomorph (IB := 𝓘(ℝ, ℝ)) (V := V)
    hd 1 one_pos
  refine ⟨(Ψ.trans DS).trans Φ₂, fun x => ?_⟩
  have hval : (((Ψ.trans DS).trans Φ₂) x).val = (Ψ x).val := hΦ₂ (DS (Ψ x))
  rw [hval]
  have h1 := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorus_isBoundaryPoint_iff.{u} x
  have h2 : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model.IsBoundaryPoint x ↔
      (morseModelWithCornersHalfSpace 2).IsBoundaryPoint (Ψ x) :=
    (Ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)
  have h3 := normClosedDiscBundle_boundary_iff (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos (Ψ x)
  exact h1.symm.trans (h2.trans h3)

end DifferentialGeometry.Topology.VectorBundle
