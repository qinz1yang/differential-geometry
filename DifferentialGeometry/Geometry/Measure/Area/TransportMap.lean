module

public import DifferentialGeometry.Geometry.Measure.Area.Pullback
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

public section

noncomputable section


open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] [T2Space A] in
theorem SmoothDiskExtension.area_transport_map
    (ι : A → Q) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) A) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hGι : ∀ (p : A) (v w : TangentSpace 𝓘(ℝ, E) p), G.inner p v w =
      g.inner (ι p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p w))
    (Φ : A ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ A) {u : C(closedDisk, A)} {U : ℂ → A}
    (hu : SmoothDiskExtension (E := E) u U) (v : C(closedDisk, Q))
    (hv : ∀ z, v z = ι (Φ (u z))) :
    riemannianDiskArea g v =
      riemannianDiskArea G ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u) := by
  have hw : SmoothDiskExtension (E := E) ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u)
      (⇑Φ ∘ U) := hu.comp (⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)) Φ.contMDiff
  have hveq : v = (⟨ι, hι.continuous⟩ : C(A, Q)).comp
      ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u) := by
    ext z
    exact hv z
  rw [hveq]
  exact riemannianDiskArea_comp_of_pairing ι hι G g hGι hw

end DifferentialGeometry.Geometry
