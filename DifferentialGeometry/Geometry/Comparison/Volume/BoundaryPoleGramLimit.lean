module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleJacobiFrame

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem boundaryPoleJacobiLinear_hasDerivAt_zero
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E) :
    HasDerivAt (fun t => boundaryPoleJacobiLinear G y v t w) w 0 := by
  let γ := boundaryPoleFlowFamily G y v
  let J : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t) :=
    fun t => boundaryPoleJacobiLinear G y v t w
  have ht := G.mem_geodesicFlowDomain_zero (r := ⊤) le_top
    (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E)
  have hfield : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent 2
      (fun t => (⟨γ t, J t⟩ : TangentBundle 𝓘(ℝ, E) E)) 0 :=
    (boundaryPoleJacobiLinear_jacobi G y v w 0 ht).2.of_le (by norm_num)
  have hrep : chartRepAt (I := 𝓘(ℝ, E)) γ J 0 =
      (fun t => boundaryPoleJacobiLinear G y v t w) := by
    funext t
    rw [chartRepAt_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hdiff := Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two hfield
  rw [hrep] at hdiff
  have hinit := boundaryPoleJacobiLinear_initial G y v w
  have hcoord := Connection.ParallelTransport.Derivative.covDerivAlong_chartCoord G γ J 0
  rw [TangentBundle.continuousLinearMapAt_model_space] at hcoord
  change (covDerivAlong G γ J 0 : E) = chartCovDerivAlong G (γ 0) γ
    (chartRepAt (I := 𝓘(ℝ, E)) γ J 0) 0 at hcoord
  rw [Connection.ParallelTransport.chartCovDerivAlong_def, hrep] at hcoord
  dsimp only at hcoord
  rw [hinit.1, Connection.ParallelTransport.contraction_zero_right, add_zero] at hcoord
  have hcov : covDerivAlong G γ J 0 = w := hinit.2
  rw [hcov] at hcoord
  exact hdiff.hasDerivAt.congr_deriv hcoord.symm

theorem boundaryPoleJacobiLinear_div_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E) :
    Tendsto (fun t : ℝ => t⁻¹ • boundaryPoleJacobiLinear G y v t w)
      (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  have hs := (hasDerivAt_iff_tendsto_slope).mp
    (boundaryPoleJacobiLinear_hasDerivAt_zero G y v w)
  have hfun : slope (fun t => boundaryPoleJacobiLinear G y v t w) 0 =
      (fun t : ℝ => t⁻¹ • boundaryPoleJacobiLinear G y v t w) := by
    funext t
    rw [slope_def_module, (boundaryPoleJacobiLinear_initial G y v w).1, sub_zero, sub_zero]
  rw [hfun] at hs
  exact hs.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

omit ambientFinite in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem boundaryPole_inner_continuous
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) :
    Continuous (fun q : E × (E × E) => G.inner q.1 q.2.1 q.2.2) := by
  let metricBundle : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.toRiemannianMetric⟩
  let metricContinuous : IsContinuousRiemannianBundle E
      (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨G.inner, G.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have hleft : Continuous (fun q : E × (E × E) =>
      (⟨q.1, q.2.1⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)
  have hright : Continuous (fun q : E × (E × E) =>
      (⟨q.1, q.2.2⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.snd)
  exact hleft.inner_bundle hright

noncomputable def boundaryPoleScaledJacobi
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E) (t : ℝ) : E :=
  t⁻¹ • boundaryPoleJacobiLinear (E := E) G y v t w

theorem boundaryPoleScaledJacobi_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E) :
    Tendsto (boundaryPoleScaledJacobi (E := E) G y v w) (𝓝[>] (0 : ℝ)) (𝓝 w) :=
  boundaryPoleJacobiLinear_div_tendsto G y v w

theorem boundaryPoleJacobiLinear_inner_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w z : E) :
    Tendsto (fun t : ℝ =>
      G.inner (boundaryPoleFlowFamily G y v t)
        (boundaryPoleScaledJacobi (E := E) G y v w t)
        (boundaryPoleScaledJacobi (E := E) G y v z t))
      (𝓝[>] (0 : ℝ)) (𝓝 (G.inner y w z)) := by
  have hpoint : Tendsto (boundaryPoleFlowFamily G y v)
      (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hh := (boundaryPoleFlowFamily_initial G y v).2.continuousAt.tendsto
    rw [(boundaryPoleFlowFamily_initial G y v).1] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hscaledLeft := boundaryPoleScaledJacobi_tendsto (E := E) G y v w
  have hscaledRight := boundaryPoleScaledJacobi_tendsto (E := E) G y v z
  have hpair := hscaledLeft.prodMk_nhds hscaledRight
  have htriple := hpoint.prodMk_nhds hpair
  have hinner := (boundaryPole_inner_continuous (E := E) G).tendsto (y, (w, z))
  have hcomposed := hinner.comp htriple
  change Tendsto (fun t : ℝ => G.inner (boundaryPoleFlowFamily G y v t)
    (boundaryPoleScaledJacobi (E := E) G y v w t)
    (boundaryPoleScaledJacobi (E := E) G y v z t))
    (𝓝[>] (0 : ℝ)) (𝓝 (G.inner y w z)) at hcomposed
  exact hcomposed

theorem boundaryPoleJacobiLinear_gram_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v : E) (e : Fin 2 → E) :
    Tendsto (fun t : ℝ => fun i j : Fin 2 =>
      G.inner (boundaryPoleFlowFamily G y v t)
        (boundaryPoleScaledJacobi (E := E) G y v (e i) t)
        (boundaryPoleScaledJacobi (E := E) G y v (e j) t))
      (𝓝[>] (0 : ℝ)) (𝓝 (fun i j : Fin 2 => G.inner y (e i) (e j))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact boundaryPoleJacobiLinear_inner_tendsto (E := E) G y v (e i) (e j)

theorem boundaryPoleJacobiLinear_scaled_density_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v : E) (e : Fin 2 → E)
    (hON : ∀ i j, G.inner y (e i) (e j) = if i = j then 1 else 0) :
    Tendsto (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G y v)
      (fun i s => boundaryPoleScaledJacobi (E := E) G y v (e i) s) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hgram := boundaryPoleJacobiLinear_gram_tendsto (E := E) G y v e
  have hid : (fun i j : Fin 2 => G.inner y (e i) (e j)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [hON, Matrix.one_apply]
  rw [hid] at hgram
  have hdet := (continuous_id.matrix_det.tendsto
    (1 : Matrix (Fin 2) (Fin 2) ℝ)).comp hgram
  have hsqrt := (Real.continuous_sqrt.tendsto
    (Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℝ))).comp hdet
  change Tendsto (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G y v)
    (fun i s => boundaryPoleScaledJacobi (E := E) G y v (e i) s) t)
    (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (Matrix.det
      (1 : Matrix (Fin 2) (Fin 2) ℝ)))) at hsqrt
  simpa only [Matrix.det_one, Real.sqrt_one] using hsqrt

theorem boundaryPoleJacobiLinear_density_div_sq_tendsto
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v : E) (e : Fin 2 → E)
    (hON : ∀ i j, G.inner y (e i) (e j) = if i = j then 1 else 0) :
    Tendsto (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G y v)
      (fun i s => boundaryPoleJacobiLinear (E := E) G y v s (e i)) t / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hs := boundaryPoleJacobiLinear_scaled_density_tendsto (E := E) G y v e hON
  have heq : (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G y v)
      (fun i s => boundaryPoleScaledJacobi (E := E) G y v (e i) s) t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G y v)
        (fun i s => boundaryPoleJacobiLinear (E := E) G y v s (e i)) t / t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : (0 : ℝ) < t := ht
    have habs : |t⁻¹| = t⁻¹ := abs_of_pos (inv_pos.mpr htp)
    have hscale := Variation.Jacobi.curveDensity_smul G (boundaryPoleFlowFamily G y v)
      (fun i s => boundaryPoleJacobiLinear (E := E) G y v s (e i)) t t⁻¹
    have hliteral : curveDensity G (boundaryPoleFlowFamily G y v)
        (fun i s => boundaryPoleScaledJacobi (E := E) G y v (e i) s) t =
        curveDensity G (boundaryPoleFlowFamily G y v)
          (fun i => t⁻¹ • (fun s => boundaryPoleJacobiLinear (E := E) G y v s (e i))) t := by
      rfl
    have hcombined := hliteral.trans hscale
    calc
      _ = |t⁻¹| ^ Fintype.card (Fin 2) * curveDensity G
          (boundaryPoleFlowFamily G y v)
          (fun i s => boundaryPoleJacobiLinear (E := E) G y v s (e i)) t := hcombined
      _ = _ := by
        simp only [Fintype.card_fin, habs, inv_pow, div_eq_mul_inv]
        exact mul_comm _ _
  exact hs.congr' heq

end DifferentialGeometry.Geometry.Comparison.Volume
