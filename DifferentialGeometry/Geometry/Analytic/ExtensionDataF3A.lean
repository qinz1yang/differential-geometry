import DifferentialGeometry.Geometry.Analytic.ChartIndependenceF3A
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

section Pullback

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pullbackCoeff_F3A (Φ : M → F) (H : F → F →L[ℝ] F →L[ℝ] ℝ) (e : OpenPartialHomeomorph M E)
    (ξ η y : E) : ℝ :=
  H (Φ (e.symm y)) (fderiv ℝ (Φ ∘ e.symm) y ξ) (fderiv ℝ (Φ ∘ e.symm) y η)

omit [TopologicalSpace M] [ChartedSpace E M] in
theorem analyticAt_clm_apply_F3A {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {B : E → W →L[ℝ] X} {u : E → W} {y : E}
    (hB : AnalyticAt ℝ B y) (hu : AnalyticAt ℝ u y) : AnalyticAt ℝ (fun z => B z (u z)) y := by
  have h : AnalyticAt ℝ (fun p : (W →L[ℝ] X) × W => p.1 p.2) (B y, u y) :=
    (ContinuousLinearMap.id ℝ (W →L[ℝ] X)).analyticAt_bilinear (B y, u y)
  exact h.comp (f := fun z => (B z, u z)) (hB.prod hu)

omit [ChartedSpace E M] in
theorem analyticOnNhd_pullbackCoeff_F3A [CompleteSpace F] {𝒜 : Set (OpenPartialHomeomorph M E)}
    {P : Set M} (hP : IsOpen P) {Φ : M → F} (hΦ : IsAnalyticFunOn_F3A 𝒜 P Φ)
    {H : F → F →L[ℝ] F →L[ℝ] ℝ} (hH : ∀ x ∈ P, AnalyticAt ℝ H (Φ x))
    {e : OpenPartialHomeomorph M E} (he : e ∈ 𝒜) (ξ η : E) :
    AnalyticOnNhd ℝ (pullbackCoeff_F3A Φ H e ξ η) (e '' (P ∩ e.source)) := by
  have hopen : IsOpen (e '' (P ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hP.inter e.open_source) inter_subset_right
  have hΦe : AnalyticOnNhd ℝ (Φ ∘ e.symm) (e '' (P ∩ e.source)) :=
    hopen.analyticOn_iff_analyticOnNhd.mp (hΦ e he)
  rintro _ ⟨x, ⟨hx, hxe⟩, rfl⟩
  have hy : e x ∈ e '' (P ∩ e.source) := ⟨x, ⟨hx, hxe⟩, rfl⟩
  have hD : ∀ v : E, AnalyticAt ℝ (fun z => fderiv ℝ (Φ ∘ e.symm) z v) (e x) := fun v =>
    analyticAt_clm_apply_F3A (hΦe (e x) hy).fderiv analyticAt_const
  have hHΦ : AnalyticAt ℝ (fun z => H (Φ (e.symm z))) (e x) := by
    have hpt : (Φ ∘ e.symm) (e x) = Φ x := by simp only [Function.comp_apply, e.left_inv hxe]
    exact (hH x hx).fun_comp_of_eq (hΦe (e x) hy) hpt
  exact analyticAt_clm_apply_F3A (analyticAt_clm_apply_F3A hHΦ (hD ξ)) (hD η)

end Pullback

section Data

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

structure AnalyticExtensionData_F3A (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (P : Set M)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  atlas : Set (OpenPartialHomeomorph M E)
  isAnalyticCompatibleAtlas : IsAnalyticCompatibleAtlas_F3A P atlas
  embed : M → F
  isAnalyticFunOn_embed : IsAnalyticFunOn_F3A atlas P embed
  ext : F → F →L[ℝ] F →L[ℝ] ℝ
  contDiff_ext : ContDiff ℝ ∞ ext
  metricCoeff_eq : ∀ e ∈ atlas, ∀ y ∈ e '' (P ∩ e.source), ∀ ξ η : E,
    metricCoeff_F3A G e ξ η y = pullbackCoeff_F3A embed ext e ξ η y

theorem AnalyticExtensionData_F3A.isAnalyticMetricOn_of_coeff_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {P : Set M} (D : AnalyticExtensionData_F3A G P F)
    (hP : IsOpen P) {H : F → F →L[ℝ] F →L[ℝ] ℝ} (hH : ∀ x ∈ P, AnalyticAt ℝ H (D.embed x))
    {G' : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG' : ∀ e ∈ D.atlas, ∀ y ∈ e '' (P ∩ e.source), ∀ ξ η : E,
      metricCoeff_F3A G' e ξ η y = pullbackCoeff_F3A D.embed H e ξ η y) :
    IsAnalyticMetricOn_F3A D.atlas P G' := fun e he ξ η =>
  (analyticOnNhd_pullbackCoeff_F3A hP D.isAnalyticFunOn_embed hH he ξ η).analyticOn.congr
    fun y hy => hG' e he y hy ξ η

theorem AnalyticExtensionData_F3A.isAnalyticMetricOn_of_analyticAt_ext {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {P : Set M} (D : AnalyticExtensionData_F3A G P F)
    (hP : IsOpen P) (hext : ∀ x ∈ P, AnalyticAt ℝ D.ext (D.embed x)) :
    IsAnalyticMetricOn_F3A D.atlas P G :=
  D.isAnalyticMetricOn_of_coeff_eq hP hext D.metricCoeff_eq

private theorem inner_eq_of_point_eq_F3A (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {p q : M}
    (hpq : p = q) (v w : E) : G.inner p v w = G.inner q v w := by
  subst hpq
  rfl

def AnalyticExtensionData_F3A.ofOmega [IsManifold 𝓘(ℝ, E) ω M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {P : Set M}
    (hP : IsOpen P) (Φ : M → F) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ω Φ P)
    (H : F → F →L[ℝ] F →L[ℝ] ℝ) (hH : ContDiff ℝ ∞ H)
    (hext : ∀ x ∈ P, ∀ v w : TangentSpace 𝓘(ℝ, E) x, G.inner x v w =
      H (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x w)) :
    AnalyticExtensionData_F3A G P F where
  atlas := IsManifold.maximalAtlas 𝓘(ℝ, E) ω M
  isAnalyticCompatibleAtlas := isAnalyticCompatibleAtlas_maximalAtlas_omega_F3A M P
  embed := Φ
  isAnalyticFunOn_embed := isAnalyticFunOn_maximalAtlas_omega_of_contMDiffOn_F3A hΦ
  ext := H
  contDiff_ext := hH
  metricCoeff_eq := by
    intro e he y hy ξ η
    obtain ⟨x, ⟨hx, hxe⟩, rfl⟩ := hy
    have hxP : e.symm (e x) ∈ P := by rw [e.left_inv hxe]; exact hx
    have he1 := IsManifold.maximalAtlas_subset_of_le (le_top : (1 : ℕ∞ω) ≤ ω) he
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas he1 (e.map_source hxe)
    have hΦx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (e.symm (e x)) :=
      ((hΦ _ hxP).contMDiffAt (hP.mem_nhds hxP)).mdifferentiableAt (by simp)
    have hchain : ∀ v : E, fderiv ℝ (Φ ∘ e.symm) (e x) v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (e.symm (e x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) v) := by
      intro v
      have hc := mfderiv_comp (e x) hΦx hsymm
      have hf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (Φ ∘ e.symm) (e x) v = fderiv ℝ (Φ ∘ e.symm) (e x) v := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← hf, hc]
      rfl
    simp only [metricCoeff_F3A, pullbackCoeff_F3A, hchain]
    exact hext _ hxP _ _

theorem contDiff_smul_of_tsupport_subset_F3A {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E → ℝ} {B : E → F} {U : Set E} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hB : ContDiffOn ℝ ∞ B U) (hsupp : tsupport χ ⊆ U) : ContDiff ℝ ∞ (fun z => χ z • B z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hχ.contDiffAt.smul (hB.contDiffAt (hU.mem_nhds hz))
  · have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hsupp h)
    refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with w hw
    simp only [hw, Pi.zero_apply, zero_smul]

theorem nonempty_analyticExtensionData_of_chart_F3A [IsManifold 𝓘(ℝ, E) ω M]
    [FiniteDimensional ℝ E] (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ω M)
    {L : Set E} (hL : IsCompact L) (hLt : L ⊆ e₀.target) {P : Set M} (hP : IsOpen P)
    (hPs : P ⊆ e₀.source) (hPL : MapsTo e₀ P L) :
    Nonempty (AnalyticExtensionData_F3A G P E) := by
  obtain ⟨V, hVo, hLV, hVU, -⟩ :=
    exists_open_between_and_isCompact_closure hL e₀.open_target hLt
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo
    hL.isClosed hLV
  have hinf : (∞ : ℕ∞ω) ≤ ω := le_top
  have heInf := IsManifold.maximalAtlas_subset_of_le hinf he₀
  have he1 := IsManifold.maximalAtlas_subset_of_le (le_top : (1 : ℕ∞ω) ≤ ω) he₀
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := pullbackMetricCoefficients G e₀.symm
  have hB : ContDiffOn ℝ ∞ B e₀.target :=
    contDiffOn_pullback_metric_coefficients G e₀.open_target
      (contMDiffOn_symm_of_mem_maximalAtlas heInf)
  have hsupp : tsupport χ ⊆ e₀.target := by
    rw [tsupport, hχs]
    exact hVU
  refine ⟨AnalyticExtensionData_F3A.ofOmega G hP e₀
    ((contMDiffOn_of_mem_maximalAtlas he₀).mono hPs) (fun z => χ z • B z)
    (contDiff_smul_of_tsupport_subset_F3A e₀.open_target hχ hB hsupp) ?_⟩
  intro x hx v w
  have hxs : x ∈ e₀.source := hPs hx
  have hmd : e₀.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas he1 hy).mdifferentiableWithinAt,
      fun z hz => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hz).mdifferentiableWithinAt⟩
  have hinv : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀.symm (e₀ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ x u) = u := fun u =>
    congrArg (fun T : E →L[ℝ] E => T u) (hmd.symm_comp_deriv hxs)
  have hone : χ (e₀ x) = 1 := (hχ1 (e₀ x)).mp (hPL hx)
  simp only [hone, one_smul, B]
  change G.inner x v w = G.inner (e₀.symm (e₀ x))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀.symm (e₀ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ x v))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀.symm (e₀ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ x w))
  rw [hinv v, hinv w]
  exact inner_eq_of_point_eq_F3A G (e₀.left_inv hxs).symm v w

end Data

end DifferentialGeometry.Geometry.Analytic
