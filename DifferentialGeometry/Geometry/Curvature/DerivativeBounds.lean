module

public import DifferentialGeometry.Geometry.Curvature.LocalIsometry
public import DifferentialGeometry.Geometry.Metric.EndTranslations
public import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
public import DifferentialGeometry.Geometry.Metric.Tensor.IsometryNorm
public import DifferentialGeometry.Topology.SigmaCompactOpen

@[expose] public section



set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Tensor
open TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.StandardCap
abbrev DerivativeBounds.E3 := EuclideanSpace ℝ (Fin 3)

theorem metricRm04_endTranslation (s : ℝ) (x : StandardCap.endTranslationDomain s)
    (v : Fin 4 → TangentSpace (𝓡 3) x) :
    metricRm04 StandardCap.metric (x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) v =
      metricRm04 StandardCap.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)
        (fun i => mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v i)) := by
  let : SigmaCompactSpace (StandardCap.endTranslationDomain s) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 3) (StandardCap.endTranslationDomain s).isOpen)
  let : SigmaCompactSpace (StandardCap.endTranslationImage s) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 3) (StandardCap.endTranslationImage s).isOpen)
  have h := metricRm04StdAt_of_pullback_on_opens StandardCap.metric StandardCap.metric
    (StandardCap.endTranslationDomain s) (StandardCap.endTranslationImage s) (StandardCap.endTranslation s)
    (StandardCap.endTranslation_metric_inner s) x (v 0) (v 1) (v 2) (v 3)
  have hv : vec4 (I := 𝓡 3) (x := (x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)) (v 0) (v 1) (v 2) (v 3) = v := by
    funext i
    fin_cases i <;> rfl
  have hdv : vec4 (I := 𝓡 3) (x := (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 0))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 1))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 2))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 3)) =
      (fun i => mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v i)) := by
    funext i
    fin_cases i <;> rfl
  change metricRm04At StandardCap.metric (x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) (vec4 (v 0) (v 1) (v 2) (v 3)) =
    metricRm04At StandardCap.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) (vec4
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 0))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 1))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 2))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 3))) at h
  simpa only [metricRm04_apply, hv, hdv] using h

theorem normSq_iterCov_metricRm04_endTranslation (s : ℝ) (k : ℕ)
    (x : StandardCap.endTranslationDomain s) :
    normSq0S StandardCap.metric (x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) (4 + k) (iterCov StandardCap.metric 4 (metricRm04 StandardCap.metric) k (x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)) =
      normSq0S StandardCap.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) (4 + k)
        (iterCov StandardCap.metric 4 (metricRm04 StandardCap.metric) k (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)) :=
  normSq0S_iterCov_of_metric_isometry_on_opens StandardCap.metric StandardCap.metric
    (StandardCap.endTranslationDomain s) (StandardCap.endTranslationImage s) (StandardCap.endTranslation s)
    (StandardCap.endTranslation_metric_inner s) (metricRm04 StandardCap.metric) (metricRm04 StandardCap.metric)
    (metricRm04_endTranslation s) k x

theorem exists_pos_bound_iterCov_metricRm04 (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3,
      Real.sqrt (normSq0S StandardCap.metric x (4 + k) (iterCov StandardCap.metric 4 (metricRm04 StandardCap.metric) k x)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_bound_iterCov_on_compact StandardCap.metric
    (metricRm04 StandardCap.metric) k (isCompact_closedBall (0 : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3) (transitionEnd + 2))
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ transitionEnd + 2
  · exact hbound x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · have hxe : transitionEnd < ‖x‖ := by linarith [lt_of_not_ge hx]
    let s := transitionEnd + 2 - ‖x‖
    let p : StandardCap.endTranslationDomain s := ⟨x, StandardCap.mem_endTranslationDomain_to_fixed_radius hxe⟩
    have heq := normSq_iterCov_metricRm04_endTranslation s k p
    have href : ‖(StandardCap.endTranslation s p : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)‖ = transitionEnd + 2 :=
      StandardCap.endTranslationDiffeomorph_norm_to_fixed_radius hxe
    have hb := hbound (StandardCap.endTranslation s p : DifferentialGeometry.Geometry.Neck.DerivativeBounds.E3)
      (by simpa only [Metric.mem_closedBall, dist_zero_right, href] using (le_refl (transitionEnd + 2)))
    exact (congrArg Real.sqrt heq).le.trans hb

end DifferentialGeometry.Geometry.Neck
