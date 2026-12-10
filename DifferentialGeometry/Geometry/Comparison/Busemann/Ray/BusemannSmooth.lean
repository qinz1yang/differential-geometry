module

public import DifferentialGeometry.Analysis.Convex.Affine
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CorayGradient
public import DifferentialGeometry.Geometry.Comparison.Busemann.Support.ApproximateSupportConvexity
public import DifferentialGeometry.Geometry.Comparison.Busemann.Support.HorosphereHessianZero
public import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.FixedBasePartialDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem existsUnique_calibrated_intrinsic_ray
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) (busemann c) p) :
    ∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann c (intrinsicGeodesic (I := I) g hEnorm p u t) =
        busemann c p + t := by
  obtain ⟨u, hu, hi, hcal⟩ := CalibratedCoray.exists_calibrated_intrinsic_ray (I := I) g hEnorm c hc p
  refine ⟨u, ⟨hu, hi, hcal⟩, ?_⟩
  intro v hv
  have hgu := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I) g hEnorm
    c hc p hb u hu hi hcal
  have hgv := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I) g hEnorm
    c hc p hb v hv.1 hv.2.1 hv.2.2
  exact hgv.symm.trans hgu

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable [PreconnectedSpace M]

theorem opposite_busemann_unique_corays
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    (∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann (fun s : ℝ≥0 => γ s)
        (intrinsicGeodesic (I := I) g hEnorm p u t) =
          busemann (fun s : ℝ≥0 => γ s) p + t) ∧
    (∃! u : TangentSpace I p, g.inner p u u = 1 ∧
      Isometry (fun t : ℝ≥0 => intrinsicGeodesic (I := I) g hEnorm p u (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → busemann (fun s : ℝ≥0 => γ (-(s : ℝ)))
        (intrinsicGeodesic (I := I) g hEnorm p u t) =
          busemann (fun s : ℝ≥0 => γ (-(s : ℝ))) p + t) := by
  have hd := opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ
  exact ⟨existsUnique_calibrated_intrinsic_ray (I := I) g hEnorm
      (fun t : ℝ≥0 => γ t) (positive_ray_isometry hγ) p (hd.1 p),
    existsUnique_calibrated_intrinsic_ray (I := I) g hEnorm
      (fun t : ℝ≥0 => γ (-(t : ℝ))) (negative_ray_isometry hγ) p (hd.2 p)⟩

theorem opposite_busemann_gradient_line
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    let b := busemann (fun t : ℝ≥0 => γ t)
    let eta := intrinsicGeodesic (I := I) g hEnorm p (gradientFun (I := I) g b p)
    Isometry eta ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ eta ∧ IsGeodesic (I := I) g eta ∧
      eta 0 = p ∧ ∀ t : ℝ, b (eta t) = b p + t := by
  let cp : ℝ≥0 → M := fun t => γ t
  let cn : ℝ≥0 → M := fun t => γ (-(t : ℝ))
  have hp : Isometry cp := positive_ray_isometry hγ
  have hn : Isometry cn := negative_ray_isometry hγ
  let u : TangentSpace I p := gradientFun (I := I) g (busemann cp) p
  let eta : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u
  have hd := opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ
  obtain ⟨vp, hvp, hip, hcap⟩ := CalibratedCoray.exists_calibrated_intrinsic_ray (I := I) g hEnorm cp hp p
  obtain ⟨vn, hvn, hin, hcan⟩ := CalibratedCoray.exists_calibrated_intrinsic_ray (I := I) g hEnorm cn hn p
  have hgp : u = vp := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I)
    g hEnorm cp hp p (hd.1 p) vp hvp hip hcap
  have hgn : vn = -u := by
    have h := gradient_busemann_eq_of_calibrated_intrinsic_ray (I := I)
      g hEnorm cn hn p (hd.2 p) vn hvn hin hcan
    exact h.symm.trans (opposite_busemann_gradient_neg (I := I) g hEnorm hRic hγ p)
  have hu : g.inner p u u = 1 := by rw [hgp, hvp]
  have hcal (t : ℝ) : busemann cp (eta t) = busemann cp p + t := by
    by_cases ht : 0 ≤ t
    · change busemann cp (intrinsicGeodesic (I := I) g hEnorm p u t) = busemann cp p + t
      rw [hgp]
      exact hcap t ht
    · have hnt : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      have hreverse : intrinsicGeodesic (I := I) g hEnorm p vn (-t) = eta t := by
        rw [hgn]
        have h := intrinsicGeo_smul_apply (I := I) g hEnorm p u (-1) (-t)
        simpa only [neg_one_smul, neg_mul, one_mul, neg_neg] using h
      have hminus := hcan (-t) hnt
      rw [hreverse] at hminus
      have hsumt := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ (eta t)
      have hsump := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ p
      change busemann cp (eta t) + busemann cn (eta t) = 0 at hsumt
      change busemann cp p + busemann cn p = 0 at hsump
      linarith
  have hiso : Isometry eta := by
    have hetaLip := CalibratedCoray.lipschitzWith_one_intrinsicGeodesic (I := I) g hEnorm p u hu
    apply Isometry.of_dist_eq
    intro s t
    apply le_antisymm
    · simpa only [NNReal.coe_one, one_mul] using hetaLip.dist_le_mul s t
    · have h := (lipschitzWith_busemann hp).dist_le_mul (eta s) (eta t)
      rw [NNReal.coe_one, one_mul, hcal, hcal, Real.dist_eq] at h
      have hsub : busemann cp p + s - (busemann cp p + t) = s - t := by ring
      rw [hsub] at h
      exact h
  exact ⟨hiso, intrinsicGeodesic_contMDiff (I := I) g hEnorm p u,
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u,
    intrinsicGeodesic_zero (I := I) g hEnorm p u, hcal⟩

end

open DifferentialGeometry.Geometry.Connection

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_busemann_support_hessian_gt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) (v : TangentSpace I p) (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : M → ℝ) (U : Set M), IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
      φ p = busemann (fun t : ℝ≥0 => γ t) p ∧
      (∀ x, φ x ≤ busemann (fun t : ℝ≥0 => γ t) x) ∧
      -ε < hessFun (I := I) g φ p v v := by
  let cp := fun t : ℝ≥0 => γ t
  let b := busemann cp
  have hcp : Isometry cp := by
    apply Isometry.of_dist_eq
    intro s t
    exact hγ.dist_eq s t
  let u := gradientFun (I := I) g b p
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  have hu : g.inner p u u = 1 := (opposite_busemann_gradient_unit (I := I) g hEnorm hRic hγ p).1
  obtain ⟨heta, _, _, hzero, hcal⟩ := opposite_busemann_gradient_line (I := I) g hEnorm hRic hγ p
  change Isometry eta at heta
  change eta 0 = p at hzero
  change ∀ t, b (eta t) = b p + t at hcal
  have hlim := (Support.tendsto_lineDistanceSupport_hessian_zero (I := I) g hEnorm hRic p u hu heta 0 v v).1
  change Tendsto (fun R => hessFun (I := I) g (Support.lineDistanceSupport eta R) (eta 0) (v : E) (v : E))
    atTop (𝓝 0) at hlim
  erw [hzero] at hlim
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (eventually_gt_nhds (neg_lt_zero.mpr hε)))).exists
  obtain ⟨U, hU, hx, hf⟩ := Support.exists_open_smooth_lineDistanceSupport (I := I) g hEnorm p u hu heta 0 R hR
  have hpU : p ∈ U := by simpa only [intrinsicGeodesic_zero] using hx
  refine ⟨fun x => b p + Support.lineDistanceSupport eta R x, U, hU, hpU, contMDiffOn_const.add hf, ?_, ?_, ?_⟩
  · have hz := Support.lineDistanceSupport_on_line heta hR.le
    rw [hzero] at hz
    change b p + Support.lineDistanceSupport eta R p = b p
    rw [hz, add_zero]
  · intro x
    have h := (lipschitzWith_busemann hcp).dist_le_mul (eta R) x
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    change |b (eta R) - b x| ≤ dist (eta R) x at h
    rw [hcal R, dist_comm] at h
    change b p + (R - dist x (eta R)) ≤ b x
    linarith [(abs_le.mp h).2]
  · rw [hessFun_add_const (I := I) g (b p) hU hf hpU]
    exact hsmall

theorem busemann_comp_geodesic_convex
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) :
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ t)) ∘ c) := by
  have hcp : Isometry (fun t : ℝ≥0 => γ t) := by
    apply Isometry.of_dist_eq
    intro s t
    exact hγ.dist_eq s t
  apply Support.convexOn_of_approximate_lower_support convex_univ
    (((lipschitzWith_busemann hcp).continuous.comp hc.continuous).continuousOn)
  intro s _ ε hε
  let v : TangentSpace I (c s) := mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)
  obtain ⟨φ, U, hU, hsU, hφ, hcontact, hbelow, hsmall⟩ :=
    exists_busemann_support_hessian_gt (I := I) g hEnorm hRic hγ (c s) v ε hε
  refine ⟨φ ∘ c, ?_, hcontact, Eventually.of_forall (fun t => hbelow (c t)), ?_⟩
  · have hcomp := ((hφ (c s) hsU).contMDiffAt (hU.mem_nhds hsU)).comp s hc.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  · have hd := Hessian.deriv2_comp_geo_on (I := I) g hU hφ hc hgeo hsU
    change deriv (deriv (φ ∘ c)) s = hessFun (I := I) g φ (c s) v v at hd
    rw [hd]
    exact hsmall

theorem opposite_busemann_comp_geodesic_convex
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) :
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ t)) ∘ c) ∧
    ConvexOn ℝ univ ((busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) ∘ c) := by
  refine ⟨busemann_comp_geodesic_convex (I := I) g hEnorm hRic hγ hc hgeo, ?_⟩
  have hrev : Isometry (fun t : ℝ => γ (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
  exact busemann_comp_geodesic_convex (I := I) g hEnorm hRic hrev hc hgeo

theorem busemann_comp_geodesic_affine
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hgeo : IsGeodesic (I := I) g c) (t : ℝ) :
    let b := busemann (fun s : ℝ≥0 => γ s)
    b (c t) = b (c 0) + t * (b (c 1) - b (c 0)) := by
  obtain ⟨hp, hm⟩ := opposite_busemann_comp_geodesic_convex (I := I) g hEnorm hRic hγ hc hgeo
  have heq : ((busemann (fun s : ℝ≥0 => γ (-(s : ℝ)))) ∘ c) =
      fun t => -busemann (fun s : ℝ≥0 => γ s) (c t) := by
    funext t
    have h := opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ (c t)
    change busemann (fun s : ℝ≥0 => γ s) (c t) +
      busemann (fun s : ℝ≥0 => γ (-(s : ℝ))) (c t) = 0 at h
    dsimp only [Function.comp_apply]
    linarith
  rw [heq] at hm
  exact ConvexOn.affine_of_neg hp hm t

end

open DifferentialGeometry.Analysis.Calculus

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem busemann_expMapIntrinsic_affine
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) (v : TangentSpace I p) :
    let b := busemann (fun t : ℝ≥0 => γ t)
    b (expMapIntrinsic (I := I) g hEnorm p v) = b p + mvfderiv (I := I) b p v := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  let eta := intrinsicGeodesic (I := I) g hEnorm p v
  let K := b (eta 1) - b (eta 0)
  have heta : ContMDiff 𝓘(ℝ, ℝ) I ∞ eta := intrinsicGeodesic_contMDiff (I := I) g hEnorm p v
  have hgeo : IsGeodesic (I := I) g eta := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v
  have hline (t : ℝ) : b (eta t) = b (eta 0) + t * K :=
    busemann_comp_geodesic_affine (I := I) g hEnorm hRic hγ heta hgeo t
  have hfun : (fun t => b (eta t)) = (fun t => b (eta 0) + t * K) := funext hline
  have hk : deriv (fun t => b (eta t)) 0 = K := by
    rw [hfun]
    simpa only [one_mul] using!
      (((hasDerivAt_id (0 : ℝ)).mul_const K).const_add (b (eta 0))).deriv
  have hd := deriv_comp_mfderiv_along I b eta 0
    ((opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ).1 (eta 0))
    (heta.contMDiffAt.mdifferentiableAt (by simp))
  change deriv (fun t => b (eta t)) 0 =
    mvfderiv (I := I) b (eta 0) (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) at hd
  have hv : (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
  have hzero : eta 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  rw [hv, hk] at hd
  erw [hzero] at hd
  have h := hline 1
  rw [one_mul, hzero, hd] at h
  exact h

theorem busemann_contMDiff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ t)) := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  intro p
  let B := Exponential.DiagonalExponential.standardDiagonalInverseBranch (I := I) g hEnorm p
  let Φ := B.fixedBasePartialDiffeomorph
  have hp : p ∈ Φ.target := B.fixedBasePartialDiffeomorph_center_mem_target
  have hinv : ContMDiffAt I 𝓘(ℝ, E) ∞ (Φ.symm : M → E) p :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp)
  let L : E →L[ℝ] ℝ := mvfderiv (I := I) b p
  have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v : E => b p + L v) :=
    contMDiff_const.add L.contMDiff
  have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => b p + L (Φ.symm y)) p :=
    hlin.contMDiffAt.comp p hinv
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds hp] with y hy
  have h := busemann_expMapIntrinsic_affine (I := I) g hEnorm hRic hγ p (Φ.symm y)
  have hexp : expMapIntrinsic (I := I) g hEnorm p (Φ.symm y) = y := Φ.right_inv hy
  dsimp only at h
  rw [hexp] at h
  exact h

theorem busemann_hessian_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (p : M) :
    hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ t)) p = 0 := by
  let b := busemann (fun t : ℝ≥0 => γ t)
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := busemann_contMDiff (I := I) g hEnorm hRic hγ
  have hdiag (v : TangentSpace I p) : hessFun (I := I) g b p v v = 0 := by
    let eta := intrinsicGeodesic (I := I) g hEnorm p v
    let K := b (eta 1) - b (eta 0)
    have heta : ContMDiff 𝓘(ℝ, ℝ) I ∞ eta := intrinsicGeodesic_contMDiff (I := I) g hEnorm p v
    have hgeo : IsGeodesic (I := I) g eta := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v
    have hfun : b ∘ eta = fun t => b (eta 0) + t * K := by
      funext t
      exact busemann_comp_geodesic_affine (I := I) g hEnorm hRic hγ heta hgeo t
    have hder : deriv (b ∘ eta) = fun _ => K := by
      funext t
      rw [hfun]
      simpa only [one_mul] using!
        (((hasDerivAt_id t).mul_const K).const_add (b (eta 0))).deriv
    have hd := Hessian.deriv2_comp_geo_on (I := I) g isOpen_univ hb.contMDiffOn heta hgeo
      (t := 0) (mem_univ (eta 0))
    change deriv (deriv (b ∘ eta)) 0 = hessFun (I := I) g b (eta 0)
      (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E)
      (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) at hd
    have hv : (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) = (v : E) :=
      intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
    have hzero : eta 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
    rw [hder, deriv_const, hv] at hd
    erw [hzero] at hd
    exact hd.symm
  ext v w
  change hessFun (I := I) g b p v w = 0
  have h := hdiag (v + w)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hdiag v, hdiag w, hessFun_symm_of_boundaryless (I := I) g hb p w v] at h
  linarith

theorem opposite_busemann_smooth_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ t)) ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) ∧
    ∀ p, hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ t)) p = 0 ∧
      hessFun (I := I) g (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) p = 0 := by
  have hrev : Isometry (fun t : ℝ => γ (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
  exact ⟨busemann_contMDiff (I := I) g hEnorm hRic hγ,
    busemann_contMDiff (I := I) g hEnorm hRic hrev,
    fun p => ⟨busemann_hessian_eq_zero (I := I) g hEnorm hRic hγ p,
      busemann_hessian_eq_zero (I := I) g hEnorm hRic hrev p⟩⟩

end

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
