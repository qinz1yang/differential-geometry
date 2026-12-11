module

public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskAreaMetricVariation
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackCross

public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem mfderiv_apply_mfderiv_symm_apply (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (y : A) (X : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (Φ.symm y)
      (mfderiv 𝓘(ℝ, E) I (Φ.symm : A → Q) y X) = X := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : A → Q) y :=
    Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → A) (Φ.symm y) :=
    Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hid : (fun z => Φ (Φ.symm z)) = id := funext fun z => Φ.apply_symm_apply z
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
    (f := (Φ.symm : A → Q)) (g := (Φ : Q → A)) y h2 h1
  simp only [Function.comp_def] at hcomp
  rw [hid, mfderiv_id] at hcomp
  exact (congrArg (fun (L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y) => L X)
    hcomp).symm

theorem inner_pullbackMetricCross_comp [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (p : Q)
    (v w : TangentSpace I p) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm).inner (Φ p)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) p v)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) p w) = g.inner p v w := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  simp only [mfderiv_symm_apply_mfderiv_apply]
  rw [Φ.symm_apply_apply]


end DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
