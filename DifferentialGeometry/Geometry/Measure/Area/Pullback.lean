module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

public section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

theorem riemannianAreaDensity_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {U : ℂ → M} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :
    riemannianAreaDensity (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) U z =
      riemannianAreaDensity g (Φ ∘ U) z := by
  have hd := mfderiv_comp z (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
  simp only [riemannianAreaDensity, tangentTwoJacobian, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    hd]
  rfl

theorem SmoothDiskExtension.area_pullback
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    riemannianDiskArea (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) u =
      riemannianDiskArea g ((⟨Φ, Φ.contMDiff.continuous⟩ : C(M, M)).comp u) := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  rw [riemannianDiskArea_eq_of_extension (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) u U heq,
    riemannianDiskArea_eq_of_extension g ((⟨Φ, Φ.contMDiff.continuous⟩ : C(M, M)).comp u) (Φ ∘ U)
      (fun z => congrArg Φ (heq z))]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  exact riemannianAreaDensity_pullback g Φ
    (((hU z (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp))

section Pairing

variable {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] [T2Space A] in
theorem riemannianDiskArea_comp_of_pairing
    (ι : A → Q) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) A) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hGι : ∀ (p : A) (v w : TangentSpace 𝓘(ℝ, E) p), G.inner p v w =
      g.inner (ι p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p w))
    {w : C(closedDisk, A)} {W : ℂ → A} (hw : SmoothDiskExtension (E := E) w W) :
    riemannianDiskArea g ((⟨ι, hι.continuous⟩ : C(A, Q)).comp w) = riemannianDiskArea G w := by
  have hιw := hw.comp (⟨ι, hι.continuous⟩ : C(A, Q)) hι
  rw [riemannianDiskArea_eq_of_extension g _ _ hιw.1,
    riemannianDiskArea_eq_of_extension G w W hw.1]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  obtain ⟨_, N, hN, hDN, hW⟩ := hw
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) W z :=
    ((hW z (hDN hz)).contMDiffAt (hN.mem_nhds (hDN hz))).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun x => ι (W x)) z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι (W z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) W z) :=
    mfderiv_comp z (hι.contMDiffAt.mdifferentiableAt (by simp)) hdiff
  have hv (c : ℂ) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι (W z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) W z c) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun x => ι (W x)) z c := by
    rw [hd]
    rfl
  simp only [riemannianAreaDensity, tangentTwoJacobian, Function.comp_apply, hGι, hv]
  rfl

end Pairing

end DifferentialGeometry.Geometry
