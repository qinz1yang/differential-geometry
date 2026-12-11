module

public import DifferentialGeometry.Geometry.Curvature.LocalIsometry
public import DifferentialGeometry.Geometry.Neck.StandardCap.EndTranslations
public import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
public import DifferentialGeometry.Geometry.Metric.Tensor.IsometryNorm
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Curvature.Bounds.Supremum

@[expose] public section



set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Tensor
open TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck
abbrev StandardCap.DerivativeBounds.E3 := EuclideanSpace ℝ (Fin 3)

theorem metricRm04_endTranslation (s : ℝ) (x : StandardCap.endTranslationDomain s)
    (v : Fin 4 → TangentSpace (𝓡 3) x) :
    metricRm04 Neck.metric (x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) v =
      metricRm04 Neck.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)
        (fun i => mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v i)) := by
  let : SigmaCompactSpace (StandardCap.endTranslationDomain s) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (StandardCap.endTranslationDomain s).isOpen)
  let : SigmaCompactSpace (StandardCap.endTranslationImage s) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (StandardCap.endTranslationImage s).isOpen)
  have h := metricRm04StdAt_of_pullback_on_opens Neck.metric Neck.metric
    (StandardCap.endTranslationDomain s) (StandardCap.endTranslationImage s) (StandardCap.endTranslation s)
    (StandardCap.endTranslation_metric_inner s) x (v 0) (v 1) (v 2) (v 3)
  have hv : vec4 (I := 𝓡 3) (x := (x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)) (v 0) (v 1) (v 2) (v 3) = v := by
    funext i
    fin_cases i <;> rfl
  have hdv : vec4 (I := 𝓡 3) (x := (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 0))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 1))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 2))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 3)) =
      (fun i => mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v i)) := by
    funext i
    fin_cases i <;> rfl
  change metricRm04At Neck.metric (x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) (vec4 (v 0) (v 1) (v 2) (v 3)) =
    metricRm04At Neck.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) (vec4
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 0))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 1))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 2))
      (mfderiv (𝓡 3) (𝓡 3) (StandardCap.endTranslation s) x (v 3))) at h
  simpa only [metricRm04_apply, hv, hdv] using h

theorem normSq_iterCov_metricRm04_endTranslation (s : ℝ) (k : ℕ)
    (x : StandardCap.endTranslationDomain s) :
    normSq0S Neck.metric (x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) (4 + k) (iterCov Neck.metric 4 (metricRm04 Neck.metric) k (x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)) =
      normSq0S Neck.metric (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) (4 + k)
        (iterCov Neck.metric 4 (metricRm04 Neck.metric) k (StandardCap.endTranslation s x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)) :=
  normSq0S_iterCov_of_metric_isometry_on_opens Neck.metric Neck.metric
    (StandardCap.endTranslationDomain s) (StandardCap.endTranslationImage s) (StandardCap.endTranslation s)
    (StandardCap.endTranslation_metric_inner s) (metricRm04 Neck.metric) (metricRm04 Neck.metric)
    (metricRm04_endTranslation s) k x

theorem exists_pos_bound_iterCov_metricRm04 (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3,
      Real.sqrt (normSq0S Neck.metric x (4 + k) (iterCov Neck.metric 4 (metricRm04 Neck.metric) k x)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_bound_iterCov_on_compact Neck.metric
    (metricRm04 Neck.metric) k (isCompact_closedBall (0 : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3) (transitionEnd + 2))
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ transitionEnd + 2
  · exact hbound x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · have hxe : transitionEnd < ‖x‖ := by linarith [lt_of_not_ge hx]
    let s := transitionEnd + 2 - ‖x‖
    let p : StandardCap.endTranslationDomain s := ⟨x, StandardCap.mem_endTranslationDomain_to_fixed_radius hxe⟩
    have heq := normSq_iterCov_metricRm04_endTranslation s k p
    have href : ‖(StandardCap.endTranslation s p : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)‖ = transitionEnd + 2 :=
      StandardCap.endTranslationDiffeomorph_norm_to_fixed_radius hxe
    have hb := hbound (StandardCap.endTranslation s p : DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds.E3)
      (by simpa only [Metric.mem_closedBall, dist_zero_right, href] using (le_refl (transitionEnd + 2)))
    exact (congrArg Real.sqrt heq).le.trans hb

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

private theorem sqrt_le_mul_sqrt_of_le_sq_mul {A F a b c : ℝ} (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : A ≤ F ^ 2 * a * b * c) :
    Real.sqrt A ≤ F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  have hsq : A ≤ (F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
    exact hA
  have hnon : 0 ≤ F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by positivity
  calc Real.sqrt A ≤ Real.sqrt ((F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = F * Real.sqrt a * Real.sqrt b * Real.sqrt c := Real.sqrt_sq hnon

private theorem riemannDiffC_nonneg {Λ Λ' Λ'' : ℝ} (hL : 0 ≤ Λ)
    (hL'' : 0 ≤ Λ'') : 0 ≤ Bounds.riemannDiffC Λ Λ' Λ'' := by
  have hX : 0 ≤ Λ'' + Λ * Λ' ^ 2 := add_nonneg hL'' (mul_nonneg hL (sq_nonneg Λ'))
  have h4 : (0 : ℝ) ≤ Λ ^ 4 := pow_nonneg hL 4
  unfold Bounds.riemannDiffC
  nlinarith [sq_nonneg (3 / 2 * Λ ^ 3 * Λ'),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) h4) hX]

theorem ricciTensor_sub_le_of_jetBounds
    {K : Set M} (g₂ g₁ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K g₂ g₁ Λ)
    (hJet1 : Bounds.MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : Bounds.MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    {z : M} (hz : z ∈ K) (v w : TangentSpace I z) :
    |ricciTensor (I := I) g₁ z v w - ricciTensor (I := I) g₂ z v w| ≤
      (Module.finrank ℝ E : ℝ) * Bounds.riemannDiffC Λ Λ' Λ'' *
        Real.sqrt (g₂.inner z v v) * Real.sqrt (g₂.inner z w w) := by
  classical
  have hL1 : (1 : ℝ) ≤ Λ := hEq.1
  have hL0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hL1
  have hL''0 : (0 : ℝ) ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJet2 z hz)
  have hCnn : (0 : ℝ) ≤ Bounds.riemannDiffC Λ Λ' Λ'' := riemannDiffC_nonneg hL0 hL''0
  have hframe : ∃ B : Fin (Module.finrank ℝ E) → TangentSpace I z,
      ∀ i j : Fin (Module.finrank ℝ E),
        g₂.inner z (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    classical
    obtain ⟨b0, hb0⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₂ z
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I z) := rfl
    refine ⟨fun i => b0 (Fin.cast hdim i), fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa only [ite_eq_left rfl] using hb0 (Fin.cast hdim i) (Fin.cast hdim i)
    · have hcast : Fin.cast hdim i ≠ Fin.cast hdim j := by
        intro hh
        apply hij
        apply Fin.ext
        exact congrArg Fin.val hh
      simpa only [ite_eq_right hij, ite_eq_right hcast] using hb0 (Fin.cast hdim i) (Fin.cast hdim j)
  obtain ⟨B, hB⟩ := hframe
  have hBii : ∀ i, g₂.inner z (B i) (B i) = 1 := by
    intro i
    rw [hB i i, ite_eq_left rfl]
  have hsplit : ricciTensor (I := I) g₁ z v w - ricciTensor (I := I) g₂ z v w =
      ∑ i : Fin (Module.finrank ℝ E),
        g₂.inner z ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
          (B i) := by
    rw [ricciTensor_apply, ricciTensor_apply,
      ← map_sub (LinearMap.trace ℝ (TangentSpace I z)) (ricciEndo (I := I) g₁ z v w)
        (ricciEndo (I := I) g₂ z v w),
      trace_eq_ortho_sum (I := I) g₂ z
        (ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) B hB]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      |g₂.inner z ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
        (B i)| ≤
        Bounds.riemannDiffC Λ Λ' Λ'' * Real.sqrt (g₂.inner z v v) *
          Real.sqrt (g₂.inner z w w) := by
    intro i
    have hval : (ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i) =
        riemannOp (cov := leviCivitaConnection (I := I) g₁) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁) z (B i) v w -
          riemannOp (cov := leviCivitaConnection (I := I) g₂) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂) z (B i) v w := rfl
    have hsq := Bounds.riemannDiff_gJet_le (I := I) g₂ g₁ hEq hJet1 hJet2 hz (B i) v w
    have hnorm : Real.sqrt (g₂.inner z
          (riemannOp (cov := leviCivitaConnection (I := I) g₁) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁) z (B i) v w -
            riemannOp (cov := leviCivitaConnection (I := I) g₂) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂) z (B i) v w)
          (riemannOp (cov := leviCivitaConnection (I := I) g₁) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁) z (B i) v w -
            riemannOp (cov := leviCivitaConnection (I := I) g₂) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂) z (B i) v w)) ≤
        Bounds.riemannDiffC Λ Λ' Λ'' * Real.sqrt (g₂.inner z (B i) (B i)) *
          Real.sqrt (g₂.inner z v v) * Real.sqrt (g₂.inner z w w) :=
      sqrt_le_mul_sqrt_of_le_sq_mul hCnn
        (metric_inner_self_nonneg (I := I) (M := M) g₂ z (B i))
        (metric_inner_self_nonneg (I := I) (M := M) g₂ z v)
        (metric_inner_self_nonneg (I := I) (M := M) g₂ z w) hsq
    rw [hBii i, Real.sqrt_one, mul_one] at hnorm
    calc |g₂.inner z ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
            (B i)|
        ≤ Real.sqrt (g₂.inner z
              ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
              ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))) *
            Real.sqrt (g₂.inner z (B i) (B i)) :=
          SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := I) g₂ z _ _
      _ = Real.sqrt (g₂.inner z
              ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
              ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))) := by
          rw [hBii i, Real.sqrt_one, mul_one]
      _ ≤ Bounds.riemannDiffC Λ Λ' Λ'' * Real.sqrt (g₂.inner z v v) *
            Real.sqrt (g₂.inner z w w) := by
          rw [hval]
          exact hnorm
  rw [hsplit]
  calc |∑ i : Fin (Module.finrank ℝ E),
          g₂.inner z ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
            (B i)|
      ≤ ∑ i : Fin (Module.finrank ℝ E),
          |g₂.inner z ((ricciEndo (I := I) g₁ z v w - ricciEndo (I := I) g₂ z v w) (B i))
            (B i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
          Bounds.riemannDiffC Λ Λ' Λ'' * Real.sqrt (g₂.inner z v v) *
            Real.sqrt (g₂.inner z w w) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Module.finrank ℝ E : ℝ) * Bounds.riemannDiffC Λ Λ' Λ'' *
          Real.sqrt (g₂.inner z v v) * Real.sqrt (g₂.inner z w w) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end DifferentialGeometry.Geometry.Neck.StandardCap
