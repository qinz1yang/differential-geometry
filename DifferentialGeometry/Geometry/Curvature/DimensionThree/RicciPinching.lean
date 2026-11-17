module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [Module.Finite ℝ E] [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
theorem pinchEigen3Unordered_of_ricci_nonneg_and_shifted_pinch
    {g : SmoothRiemannianMetric I M}
    {x : M}
    {Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x}
    {scalar delta l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) g x basis)
    (hdiag : DifferentialGeometry.Geometry.Curvature.RicciDiagAt
      (I := I) Ric scalar l1 l2 l3 basis)
    (hnonneg : DifferentialGeometry.Geometry.Curvature.RicciNonnegAt (I := I) Ric)
    (hpinch : ∀ v : TangentSpace I x,
      0 <= Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)
          - delta * scalar * g.inner x v v)
    (hdelta0 : 0 <= delta) :
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta := by
  classical
  have hscalar : scalar = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    hdiag.1
  have h00 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 0) (basis 0)) = l1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 0 0
  have h11 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 1) (basis 1)) = l2 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 1 1
  have h22 :
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 2) (basis 2)) = l3 := by
    simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply,
      DifferentialGeometry.Geometry.Curvature.ricciDiag3] using
      hdiag.2 2 2
  have hg00 : g.inner x (basis 0) (basis 0) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 0 0
  have hg11 : g.inner x (basis 1) (basis 1) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 1 1
  have hg22 : g.inner x (basis 2) (basis 2) = 1 := by
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth 2 2
  have hnonneg1 : 0 <= l1 := by
    simpa [h00] using hnonneg (basis 0)
  have hnonneg2 : 0 <= l2 := by
    simpa [h11] using hnonneg (basis 1)
  have hnonneg3 : 0 <= l3 := by
    simpa [h22] using hnonneg (basis 2)
  have hlower1 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l1 := by
    have hpin := hpinch (basis 0)
    rw [h00, hg00, hscalar] at hpin
    nlinarith
  have hlower2 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l2 := by
    have hpin := hpinch (basis 1)
    rw [h11, hg11, hscalar] at hpin
    nlinarith
  have hlower3 : delta * DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 <=
    l3 := by
    have hpin := hpinch (basis 2)
    rw [h22, hg22, hscalar] at hpin
    nlinarith
  exact
    { nonneg1 := hnonneg1
      nonneg2 := hnonneg2
      nonneg3 := hnonneg3
      delta_nonneg := hdelta0
      lower1 := hlower1
      lower2 := hlower2
      lower3 := hlower3 }

end DifferentialGeometry.Geometry.Curvature
