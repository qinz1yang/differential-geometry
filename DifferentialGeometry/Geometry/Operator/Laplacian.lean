module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
public import DifferentialGeometry.Geometry.Operator.Scaling
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.ArbitraryTest
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Bochner.Polarised

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open Bundle MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
theorem laplacian_pullback_scale (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (ψ : M ≃ₘ⟮I, I⟯ M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    ΔG (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ) (u.comp ψ.toContMDiffMap) x =
      c⁻¹ * ΔG g u (ψ x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have h1 := laplacian_levi_eq (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ)
    (u.comp ψ.toContMDiffMap).contMDiff x
  have h2 := laplacian_levi_eq (I := I) g u.contMDiff (ψ x)
  change ΔG (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ)
      ⟨_, (u.comp ψ.toContMDiffMap).contMDiff⟩ x = c⁻¹ * ΔG g ⟨_, u.contMDiff⟩ (ψ x)
  rw [← h1, ← h2, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  have h3 := laplacian_pullbackCross (scaleMetric c hc g) ψ (f := ⇑u) (x := x)
    (u.contMDiff.contMDiffAt.of_le (by decide))
  change laplacian (leviCivitaConnection (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (scaleMetric c hc g) ψ))
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (scaleMetric c hc g) ψ) (⇑u ∘ ⇑ψ) x = _
  rw [h3]
  have he : leviCivitaConnection (I := I) (scaleMetric c hc g) = leviCivitaConnection (I := I) g :=
    lcConn_scaleMetric c hc g
  rw [he]
  exact laplacian_scaleMetric c hc (leviCivitaConnection (I := I) g) g
    ((gradFun_contMDiff_total (I := I) g u.contMDiff).mdifferentiableAt (by simp))


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem laplacian_add_const_mul (g : SmoothRiemannianMetric I M) (u v : C^∞⟮I, M; ℝ⟯) (c : ℝ)
    (huv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u y + c * v y)) (x : M) :
    ΔG g ⟨fun y => u y + c * v y, huv⟩ x = ΔG g u x + c * ΔG g v x := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨(fun _ => c) * (v : M → ℝ), contMDiff_const.mul v.contMDiff⟩
  have h1 : (⟨fun y => u y + c * v y, huv⟩ : C^∞⟮I, M; ℝ⟯) = u + w := by
    ext y
    rfl
  have hgc : gradFun g (fun _ : M => c) x = 0 := gradFun_const g c x
  have hΔc : ΔG g ⟨fun _ : M => c, contMDiff_const⟩ x = 0 := Δ_g_const g c x
  have h2 : ΔG g w x = c * ΔG g v x := by
    have h := Analysis.Elliptic.Regularity.LaplacianDomain.Variational.Δ_g_smul_eq g
      (φ := fun _ : M => c) contMDiff_const v.contMDiff x
    rw [hgc, hΔc] at h
    simp only [map_zero, zero_apply, mul_zero, add_zero] at h
    exact h
  rw [h1, Δ_g_add, h2]


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem laplacian_sub_const (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (c : ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u y - c)) (x : M) :
    ΔG g ⟨fun y => u y - c, hu⟩ x = ΔG g u x := by
  have h := Analysis.Elliptic.Regularity.Bochner.Δ_g_sub g (f := u) (h := fun _ : M => c)
    u.contMDiff contMDiff_const hu x
  have hc : ΔG g ⟨fun _ : M => c, contMDiff_const⟩ x = 0 := Δ_g_const g c x
  rw [h, hc, sub_zero]
  rfl



end DifferentialGeometry.Geometry
