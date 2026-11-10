module

public import DifferentialGeometry.Geometry.Metric.Conformal.Curvature
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.UnitNormal
public import DifferentialGeometry.Geometry.Operator.Restriction
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Operator.Laplacian.Euclidean
public import DifferentialGeometry.Geometry.Metric.Conformal

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_ConformalScalarPlane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology MeasureTheory
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

theorem trace_complex (L : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ L.toLinearMap = (L 1).re + (L Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply]

theorem laplacian_euclidean_complex {F : ℂ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    laplacian (leviCivitaConnection (euclideanMetric ℂ)) (euclideanMetric ℂ) F z =
      Laplacian.laplacian F z := by
  exact laplacian_euclideanMetric hF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem metricScalarAt_euclideanMetric_complex (z : ℂ) :
    metricScalarAt (euclideanMetric ℂ) z = 0 := by
  have h : euclideanMetric ℂ = DifferentialGeometry.euclideanMetric (E := ℂ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [h]
  exact euclideanMetric_scalarCurvature z

theorem scalarCurv_pullback_conformal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    (N : TopologicalSpace.Opens ℂ)
    (hUN : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hiN : ∀ q : N, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (hconf : ∀ z ∈ N, DiskMapConformalAt g U z) (q : N) :
    scalarCurv (g.pullback (fun p : N => U p) hUN hiN) q =
      -Laplacian.laplacian (fun p => Real.log (diskMapConformalCoefficient g U p)) q /
        diskMapConformalCoefficient g U q := by
  classical
  obtain ⟨hlamC, hlamP⟩ := conformalFactor_data g N hUN hiN hconf
  let lam : ℂ → ℝ := diskMapConformalCoefficient g U
  let F : ℂ → ℝ := fun p => (1 / 2) * Real.log (lam p)
  have hFC : ContDiffOn ℝ ∞ F (N : Set ℂ) :=
    contDiffOn_const.mul (hlamC.log (fun z hz => (hlamP z hz).ne'))
  have hFmd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun p : N => F p) := fun p =>
    contMDiffAt_subtype_iff.mpr
      ((contMDiffOn_iff_contDiffOn.mpr hFC).contMDiffAt (N.isOpen.mem_nhds p.2))
  let u : C^∞⟮𝓘(ℝ, ℂ), N; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun p : N => F p, hFmd⟩
  let g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N := (euclideanMetric ℂ).restrictOpen N
  have hmetric : g.pullback (fun p : N => U p) hUN hiN =
      DifferentialGeometry.conformalMetric g₀ u := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullback_inner_conformal g N hUN hiN hconf x v w]
    change diskMapConformalCoefficient g U x * @inner ℝ ℂ _ v w =
      Real.exp (2 * ((1 / 2) * Real.log (lam x))) * @inner ℝ ℂ _ v w
    congr 1
    rw [show 2 * ((1 / 2) * Real.log (lam x)) = Real.log (lam x) by ring,
      Real.exp_log (hlamP x x.2)]
  have hn : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hF2 : ContDiffAt ℝ 2 F q := (hFC.contDiffAt (N.isOpen.mem_nhds q.2)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hlap : laplacian (leviCivitaConnection g₀) g₀ (fun y : N => F y) q = Laplacian.laplacian F q := by
    change laplacian (LeviCivita g₀) g₀ (fun y : N => F y) q = Laplacian.laplacian F q
    rw [laplacian_restrictOpen_of_contMDiffAt (euclideanMetric ℂ) N (f := F) (x := q)
      (contMDiffAt_iff_contDiffAt.mpr hF2)]
    exact laplacian_euclidean_complex hF2
  have hflat : scalarCurv g₀ q = 0 := by
    rw [← metricScalar_eq_scal]
    rw [DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_restrictOpen
      (euclideanMetric ℂ) N q]
    exact metricScalarAt_euclideanMetric_complex q
  have hlog : ContDiffAt ℝ 2 (fun p => Real.log (lam p)) q :=
    ((hlamC.log (fun z hz => (hlamP z hz).ne')).contDiffAt (N.isOpen.mem_nhds q.2)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hFlog : Laplacian.laplacian F q = (1 / 2) * Laplacian.laplacian
      (fun p => Real.log (lam p)) q := by
    have h := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hlog
    exact h
  have hlap' : laplacian (leviCivitaConnection g₀) g₀ (⇑u) q = Laplacian.laplacian F q := hlap
  rw [hmetric, Curvature.scalarCurv_conformalMetric_of_finrank_eq_two g₀ u hn q, hflat]
  rw [show laplacian (LeviCivita g₀) g₀ (⇑u) q =
    laplacian (leviCivitaConnection g₀) g₀ (⇑u) q from rfl]
  rw [hlap', hFlog]
  have huq : u q = (1 / 2) * Real.log (lam q) := rfl
  rw [huq, show -(2 * ((1 / 2) * Real.log (lam q))) = -Real.log (lam q) by ring, Real.exp_neg,
    Real.exp_log (hlamP q q.2)]
  have hne : lam q ≠ 0 := (hlamP q q.2).ne'
  field_simp
  ring

section MorreyPlanarK

variable [FiniteDimensional ℝ E] [T3Space M]

theorem IsMorreyDisk.stability_inequality_conformal_planar
    (hdim : Module.finrank ℝ E = 3) {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u)
    {U : ℂ → M} (hExt : SmoothDiskExtension (E := E) u U) (W : Set M) (hW : Set.range u ⊆ W)
    (o : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ, E) M 3)
    (N : TopologicalSpace.Opens ℂ) (hNball : (N : Set ℂ) ⊆ Metric.ball 0 1)
    (hUN : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hiN : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (hint : ∀ z ∈ N, U z ∈ interior W) :
    ∃ VJ : ℂ → ℝ, ContDiffOn ℝ ∞ VJ (N : Set ℂ) ∧
      (∀ z ∈ N, VJ z ≤ -Laplacian.laplacian
          (fun p => Real.log (diskMapConformalCoefficient g U p)) z /
            (2 * diskMapConformalCoefficient g U z) - scalarCurv g (U z) / 2) ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (N : Set ℂ) →
        Integrable (fun x => ‖fderiv ℝ ψ x‖ ^ 2 +
          diskMapConformalCoefficient g U x * VJ x * ψ x ^ 2) ∧
        0 ≤ ∫ x, (‖fderiv ℝ ψ x‖ ^ 2 + diskMapConformalCoefficient g U x * VJ x * ψ x ^ 2) := by
  have hconf : ∀ z ∈ N, DiskMapConformalAt g U z :=
    fun z hz => hu.conformal_of_extension hExt z (hNball hz)
  obtain ⟨VJ, hC, hb, hs⟩ :=
    Geometry.IsMorreyDisk.stability_inequality_conformal_nu_free hdim hγ hu hExt W hW o N hNball hUN
      hiN hint
  refine ⟨VJ, hC, fun z hz => ?_, hs⟩
  have h1 := hb ⟨z, hz⟩
  rw [scalarCurv_pullback_conformal g N hUN hiN hconf ⟨z, hz⟩] at h1
  rw [mul_comm 2, ← div_div]
  exact h1

end MorreyPlanarK

end DifferentialGeometry.Geometry
