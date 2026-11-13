module

public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.MetricGeometry

theorem orthogonalProjectionOnto_add_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : Submodule ℝ H) [L.HasOrthogonalProjection] (t : L) (n : Lᗮ) :
    L.orthogonalProjectionOnto ((t : H) + (n : H)) = t := by
  simpa only [zero_add, sub_zero, orthogonalCoordinateSum, ContinuousLinearMap.coprod_apply,
    Submodule.subtypeL_apply] using orthogonalProjectionOnto_graph L 0 t n

namespace CloudManifold

theorem ambient_tangent_coframe {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K : ℕ} {ε cw : ℝ} {Sc T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}
    (O : CloudManifold k K ε cw Sc T r P) (x : Sc) {z : H} (hz : z ∈ ball (x : H) (r x))
    (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) {m : ℝ} (hm : ∀ v ∈ P x, m * ‖v‖ ≤ ‖u v‖) (hεm : ε / 3 < m) :
    ∃ Tm : Submodule ℝ H, LinearMap.range (fderiv ℝ O.ambient z : H →ₗ[ℝ] H) ≤ Tm ∧
      Module.finrank ℝ Tm = Module.finrank ℝ (P x) ∧
      ∀ w ∈ Tm, (m - ε / 3) * ‖w‖ ≤ (1 + ε / 3) * ‖u w‖ := by
  have hε := O.eps_pos
  have hε1 := O.eps_le
  have hr := O.radius_pos x x.2
  have hinv : 10 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  set L : Submodule ℝ H := P x with hL
  let G : L → H := fun s => (x : H) + orthogonalCoordinateSum L (s, O.g x s)
  let τ : H → L := fun w => L.orthogonalProjectionOnto (w - x)
  have hav := O.ambient_value_deriv x.2 hz
  have hgraph : ∀ w ∈ O.zeroSet ∩ ball (x : H) (3 * ε⁻¹ * r x),
      w = G (τ w) ∧ τ w ∈ ball (0 : L) (4 * ε⁻¹ * r x) := by
    intro w hw
    have hw' := hw
    rw [O.graph_eq x] at hw'
    obtain ⟨⟨t, ht, hwt⟩, -⟩ := hw'
    have hτ : τ w = t := by
      change L.orthogonalProjectionOnto (w - x) = t
      rw [hwt]
      exact orthogonalProjectionOnto_graph L x t (O.g x t)
    rw [hτ]
    exact ⟨hwt, ht⟩
  have hzΩ := mem_cloudDomain_of_mem x.2 hz
  have hball : O.ambient z ∈ ball (x : H) (3 * ε⁻¹ * r x) := by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖(P x).starProjection (z - x)‖ ≤ ‖z - x‖ :=
      Submodule.norm_starProjection_apply_le _ _
    have h2 : ‖z - x‖ < r x := by
      rw [← dist_eq_norm]
      exact hz
    have h3 : ‖O.ambient z - x‖ ≤ ‖O.ambient z - (x + (P x).starProjection (z - x))‖ +
        ‖(P x).starProjection (z - x)‖ := by
      have := norm_add_le (O.ambient z - (x + (P x).starProjection (z - x)))
        ((P x).starProjection (z - x))
      rwa [show O.ambient z - (x + (P x).starProjection (z - x)) + (P x).starProjection (z - x) =
        O.ambient z - x by abel] at this
    have h4 : 3 * r x ≤ 3 * ε⁻¹ * r x / 10 := by
      have := mul_le_mul_of_nonneg_right hinv hr.le
      nlinarith
    nlinarith [hav.1]
  have hcont : ContinuousAt O.ambient z := (O.ambient_contDiffAt hzΩ).continuousAt
  have hev : O.ambient =ᶠ[𝓝 z] fun y => G (τ (O.ambient y)) := by
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ ball (x : H) (r x) := isOpen_ball.mem_nhds hz
    have h2 : ∀ᶠ y in 𝓝 z, O.ambient y ∈ ball (x : H) (3 * ε⁻¹ * r x) :=
      hcont.eventually (isOpen_ball.mem_nhds hball)
    filter_upwards [h1, h2] with y hy1 hy2
    exact (hgraph _ ⟨O.ambient_mem (mem_cloudDomain_of_mem x.2 hy1), hy2⟩).1
  have hz0 := (hgraph _ ⟨O.ambient_mem hzΩ, hball⟩).2
  have hgd : DifferentiableAt ℝ (O.g x) (τ (O.ambient z)) :=
    ((O.graph_smooth x).contDiffAt (isOpen_ball.mem_nhds hz0)).differentiableAt (by simp)
  have hG := hasFDerivAt_orthogonalGraph L (O.g x) (x : H) hgd
  have hτd : HasFDerivAt τ (L.orthogonalProjectionOnto : H →L[ℝ] L) (O.ambient z) := by
    have h := (L.orthogonalProjectionOnto : H →L[ℝ] L).hasFDerivAt (x := O.ambient z - x)
    exact h.comp (O.ambient z) ((hasFDerivAt_id _).sub_const (x : H))
  have had : HasFDerivAt O.ambient (fderiv ℝ O.ambient z) z := hav.2.1.hasFDerivAt
  have hcomp := hG.comp z (hτd.comp z had)
  have hfd : fderiv ℝ O.ambient z =
      (L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ (O.g x) (τ (O.ambient z)))).comp
        ((L.orthogonalProjectionOnto : H →L[ℝ] L).comp (fderiv ℝ O.ambient z)) :=
    hev.fderiv_eq.trans hcomp.fderiv
  have hDg := norm_fderiv_le_of_iteratedFDeriv_one (O.g x) hr
    (O.graph_jets x _ hz0 1 (by omega))
  refine ⟨LinearMap.range ((L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ (O.g x) (τ (O.ambient z))) :
      L →L[ℝ] H) : L →ₗ[ℝ] H), ?_, ?_, ?_⟩
  · rintro w ⟨v, rfl⟩
    refine ⟨(L.orthogonalProjectionOnto : H →L[ℝ] L) (fderiv ℝ O.ambient z v), ?_⟩
    conv_rhs => rw [hfd]
    rfl
  · have hinj : Injective ((L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ (O.g x) (τ (O.ambient z))) :
        L →L[ℝ] H) : L →ₗ[ℝ] H) := by
      intro a b hab
      have h := congrArg (fun w => L.orthogonalProjectionOnto w) hab
      change L.orthogonalProjectionOnto ((a : H) + ((fderiv ℝ (O.g x) (τ (O.ambient z)) a : Lᗮ) : H)) =
        L.orthogonalProjectionOnto ((b : H) + ((fderiv ℝ (O.g x) (τ (O.ambient z)) b : Lᗮ) : H)) at h
      rwa [orthogonalProjectionOnto_add_orthogonal,
        orthogonalProjectionOnto_add_orthogonal] at h
    exact LinearMap.finrank_range_of_inj hinj
  · have hcf := coframe_range_fderiv_orthogonalGraph L u hu hm hεm.le (O.g x) (x : H) hgd hDg
    rw [hG.fderiv] at hcf
    exact hcf

end CloudManifold

end DifferentialGeometry.MetricGeometry
