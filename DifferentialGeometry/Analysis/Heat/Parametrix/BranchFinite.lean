module

public import DifferentialGeometry.Analysis.Heat.Parametrix.CoordinateCoefficient
public import DifferentialGeometry.Analysis.Integration.Measure.ParamDensitySmoothness
public import DifferentialGeometry.Geometry.Comparison.Volume.BranchDensityTransport
public import DifferentialGeometry.Geometry.Exponential.BranchEnergy
public import DifferentialGeometry.Geometry.Operator.LaplacianExponential
public import DifferentialGeometry.Geometry.Operator.LaplacianLinearity

@[expose] public section

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

open DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem contDiffOn_density
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) :
    ContDiffOn ℝ ∞ (paramDensity g B.hom) B.hom.source := by
  let D1 : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := B.hom.toPartialEquiv, open_source := B.hom.open_source,
      open_target := B.hom.open_target, contMDiffOn_toFun := B.hom.contMDiffOn.of_le (by simp),
      contMDiffOn_invFun := B.hom.contMDiffOn_invFun.of_le (by simp) }
  exact Analysis.Integration.Measure.contDiffOn_paramDensity g D1 B.hom.open_source (fun _ hv => hv)
    (by simpa using B.hom.contMDiffOn)

theorem contMDiffOn_heatParametrixCoefficientInCoordinates
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source) (k : ℕ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (heatParametrixCoefficientInCoordinates g B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k)
      (B.dom ∩ B.inv ⁻¹' U) := by
  have hV : IsOpen (B.dom ∩ B.inv ⁻¹' U) :=
    B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target hU
  have hJ : ContDiffOn ℝ ∞
      (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) U :=
    ((contDiffOn_density B).mono hsub).div_const _
  have hpos : ∀ v ∈ U, 0 < paramDensity g B.hom v / paramDensity g B.hom 0 := by
    intro v hv
    have h0 : (0 : E) ∈ U := by
      simpa only [zero_smul] using hstar.smul_mem hv (le_refl (0 : ℝ)) zero_le_one
    exact div_pos (paramDensity_pos_branch B (hsub hv)) (paramDensity_pos_branch B (hsub h0))
  apply DifferentialGeometry.Analysis.Heat.Parametrix.contMDiffOn_heatParametrixCoefficientInCoordinates
    g hU hstar hV (B.hom.contMDiffOn.mono hsub) (B.inv_contMDiffOn.mono inter_subset_left) _
      (fun _ hq => hq.2) hJ hpos k
  intro v hv
  refine ⟨B.hom.map_source (hsub hv), ?_⟩
  change B.inv (B.hom v) ∈ U
  rw [show B.inv (B.hom v) = v from B.hom.left_inv (hsub hv)]
  exact hv

private theorem inv_intrinsicGeodesic_eventuallyEq
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E} (hx : x ∈ B.hom.source) :
    (fun t : ℝ => B.inv (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t))
      =ᶠ[𝓝 1] fun t : ℝ => t • x := by
  have hev : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ B.hom.source :=
    (B.hom.open_source.preimage (by fun_prop)).mem_nhds (by
      simpa only [mem_preimage, one_smul] using hx)
  filter_upwards [hev] with t ht
  have hexp : Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (t • (show TangentSpace I p from x)) =
      Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t :=
    (Intrinsic.Geodesic.expMapIntrinsic_def g hEnorm p _).trans (Intrinsic.Geodesic.intrinsicGeodesic_smul g hEnorm p _ t)
  rw [← hexp]
  exact B.left_inv ht

theorem hasDerivAt_heatParametrixCoefficientInCoordinates_zero_intrinsicGeodesic
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E} (hx : x ∈ B.hom.source)
    (h0 : (0 : E) ∈ B.hom.source) :
    HasDerivAt (fun t : ℝ => heatParametrixCoefficientInCoordinates g B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) 0
        (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t))
      ((Module.finrank ℝ E - laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) / 2 *
        heatParametrixCoefficientInCoordinates g B.hom B.inv
          (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) 0
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) 1 := by
  have hd := hasDerivAt_paramDensity_ratio_inv_sqrt_radial_one B hx h0
  have hq : B.inv (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) = x :=
    B.left_inv hx
  simp only [heatParametrixCoefficientInCoordinates, hq]
  apply hd.congr_of_eventuallyEq
  filter_upwards [inv_intrinsicGeodesic_eventuallyEq B hx] with t ht
  rw [ht]

private theorem radialTransport_derivative_algebra (a b c d r : ℝ) (hr : r ≠ 0) :
    a * r⁻¹ * b + r⁻¹ * (r * c - d * b) = (a - d) * (r⁻¹ * b) + c := by
  calc
    a * r⁻¹ * b + r⁻¹ * (r * c - d * b) =
        (a - d) * (r⁻¹ * b) + (r⁻¹ * r) * c := by ring
    _ = (a - d) * (r⁻¹ * b) + c := by rw [inv_mul_cancel₀ hr, one_mul]

theorem hasDerivAt_heatParametrixCoefficientInCoordinates_succ_intrinsicGeodesic
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source)
    (k : ℕ) {x : E} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => heatParametrixCoefficientInCoordinates g B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) (k + 1)
        (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t))
      (((Module.finrank ℝ E - laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) / 2 - (k + 1 : ℝ)) *
        heatParametrixCoefficientInCoordinates g B.hom B.inv
          (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) (k + 1)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) +
        laplacian (leviCivitaConnection g) g
          (heatParametrixCoefficientInCoordinates g B.hom B.inv
            (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) 1 := by
  let J := fun v : E => paramDensity g B.hom v / paramDensity g B.hom 0
  let Q := fun v : E => Real.sqrt (J v) *
    laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g B.hom B.inv J k) (B.hom v)
  have hV : IsOpen (B.dom ∩ B.inv ⁻¹' U) :=
    B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target hU
  have hΔ := (contMDiffOn_laplacian_leviCivita g hV
    (B.contMDiffOn_heatParametrixCoefficientInCoordinates hU hstar hsub k)).continuousOn
  have hQ : ContinuousOn Q U := by
    apply (((contDiffOn_density B).continuousOn.mono hsub).div_const _).sqrt.mul
    apply hΔ.comp (B.hom.contMDiffOn.continuousOn.mono hsub)
    intro v hv
    refine ⟨B.hom.map_source (hsub hv), ?_⟩
    change B.inv (B.hom v) ∈ U
    rw [show B.inv (B.hom v) = v from B.hom.left_inv (hsub hv)]
    exact hv
  have hzero : (0 : E) ∈ B.hom.source := hsub (by
    simpa only [zero_smul] using hstar.smul_mem hx (le_refl (0 : ℝ)) zero_le_one)
  have hI := hasDerivAt_radialIntegral_smul k hU hstar hQ hx
  have h0 := hasDerivAt_paramDensity_ratio_inv_sqrt_radial_one B (hsub hx) hzero
  have hd := h0.mul hI
  have heq : (fun t : ℝ => heatParametrixCoefficientInCoordinates g B.hom B.inv J (k + 1)
      (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t)) =ᶠ[𝓝 1]
      fun t : ℝ => (Real.sqrt (J (t • x)))⁻¹ * radialIntegral k Q (t • x) := by
    filter_upwards [inv_intrinsicGeodesic_eventuallyEq B (hsub hx)] with t ht
    simp only [heatParametrixCoefficientInCoordinates, ht, Q]
  have hq : B.inv (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) = x :=
    B.left_inv (hsub hx)
  have ha : heatParametrixCoefficientInCoordinates g B.hom B.inv J (k + 1)
      (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) =
      (Real.sqrt (J x))⁻¹ * radialIntegral k Q x := by
    simp only [heatParametrixCoefficientInCoordinates, hq, Q]
  have hxexp : B.hom x = Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x) :=
    (B.hom_eq (hsub hx)).symm
  have hs : Real.sqrt (J x) ≠ 0 := Real.sqrt_ne_zero'.mpr
    (div_pos (paramDensity_pos_branch B (hsub hx)) (paramDensity_pos_branch B hzero))
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  change _ = ((_ / 2 - (k + 1 : ℝ)) *
    heatParametrixCoefficientInCoordinates g B.hom B.inv J (k + 1) _ + _)
  simp only [one_smul, Q, smul_eq_mul, hxexp, ha]
  change _ * (Real.sqrt (J x))⁻¹ * radialIntegral k Q x +
    (Real.sqrt (J x))⁻¹ * (Real.sqrt (J x) * _ - _ * radialIntegral k Q x) = _
  exact radialTransport_derivative_algebra _ _ _ _ _ hs

theorem heatParametrixCoefficientInCoordinates_transport
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source)
    (k : ℕ) {x : E} (hx : x ∈ U) :
    deriv (fun t : ℝ => heatParametrixCoefficientInCoordinates g B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k
        (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t)) 1 +
      ((k : ℝ) + (laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) -
        Module.finrank ℝ E) / 2) *
        heatParametrixCoefficientInCoordinates g B.hom B.inv
          (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) =
      match k with
      | 0 => 0
      | j + 1 => laplacian (leviCivitaConnection g) g
          (heatParametrixCoefficientInCoordinates g B.hom B.inv
            (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) j)
          (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) := by
  cases k with
  | zero =>
    have hzero : (0 : E) ∈ B.hom.source := hsub (by
      simpa only [zero_smul] using hstar.smul_mem hx (le_refl (0 : ℝ)) zero_le_one)
    rw [(B.hasDerivAt_heatParametrixCoefficientInCoordinates_zero_intrinsicGeodesic
      (hsub hx) hzero).deriv]
    simp only [Nat.cast_zero, zero_add]
    ring
  | succ k =>
    rw [(B.hasDerivAt_heatParametrixCoefficientInCoordinates_succ_intrinsicGeodesic
      hU hstar hsub k hx).deriv]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

end DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

end


noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

open DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

private theorem hasDerivAt_gaussian_power (d e a : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-d / 2) *
      Real.exp (-e / (2 * s)) * s ^ k * a)
      ((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e / (2 * t)) *
        ((e / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) * a) t := by
  have ht0 := ht.ne'
  have hbase : 4 * Real.pi * t ≠ 0 := by positivity
  have hn := ((hasDerivAt_id t).const_mul (4 * Real.pi)).rpow_const
    (p := -d / 2) (Or.inl hbase)
  have he := ((hasDerivAt_const t (-e)).div
    ((hasDerivAt_id t).const_mul 2) (mul_ne_zero (by norm_num) ht0)).exp
  apply (((hn.mul he).mul ((hasDerivAt_id t).pow k)).mul_const a).congr_deriv
  simp only [id_eq, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, mul_one]
  rw [Real.rpow_sub_one hbase]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem laplacian_const_mul_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f q) (c : ℝ) :
    laplacian (leviCivitaConnection g) g (fun y => c * f y) q = c * laplacian (leviCivitaConnection g) g f q := by
  exact laplacian_smul_at (leviCivitaConnection g) g c
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one g hf).mdifferentiableAt one_ne_zero)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (t : ℝ) (q : M) : ℝ :=
  (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-branchEnergy g B q / (2 * t)) *
    ∑ k ∈ Finset.range (N + 1), t ^ k *
      heatParametrixCoefficientInCoordinates g B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k q

theorem hasDerivAt_heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (q : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => B.heatParametrix N s q)
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) *
        ((branchEnergy g B q / (2 * t ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * t)) *
          (∑ k ∈ Finset.range (N + 1), t ^ k *
            heatParametrixCoefficientInCoordinates g B.hom B.inv
              (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k q) +
          ∑ k ∈ Finset.range (N + 1), (k : ℝ) * t ^ (k - 1) *
            heatParametrixCoefficientInCoordinates g B.hom B.inv
              (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) k q)) t := by
  let a := heatParametrixCoefficientInCoordinates g B.hom B.inv
    (fun v => paramDensity g B.hom v / paramDensity g B.hom 0)
  have hd := HasDerivAt.sum (u := Finset.range (N + 1)) (fun k _ =>
    hasDerivAt_gaussian_power (Module.finrank ℝ E) (branchEnergy g B q) (a k q) k ht)
  have hfun : (∑ k ∈ Finset.range (N + 1), fun s : ℝ =>
      (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * s)) * s ^ k * a k q) =
      fun s => B.heatParametrix N s q := by
    funext s
    simp only [Finset.sum_apply, heatParametrix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [a]
    ring
  rw [hfun] at hd
  apply hd.congr_deriv
  simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [a]
  ring

theorem contMDiffOn_heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source)
    (N : ℕ) (t : ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (B.heatParametrix N t) (B.dom ∩ B.inv ⁻¹' U) := by
  apply ContMDiffOn.mul
  · apply contMDiffOn_const.mul
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact ((Comparison.Volume.contMDiffOn_branchEnergy B).mono inter_subset_left).neg.div_const (2 * t)
  · intro q hq
    exact ContMDiffWithinAt.sum fun k _ => contMDiffWithinAt_const.mul
      (B.contMDiffOn_heatParametrixCoefficientInCoordinates hU hstar hsub k q hq)

private theorem laplacian_gaussian_mul
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f q) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    laplacian (leviCivitaConnection g) g (fun y => c * (Real.exp (-branchEnergy g B y / (2 * t)) * f y)) q =
      c * Real.exp (-branchEnergy g B q / (2 * t)) *
        (laplacian (leviCivitaConnection g) g f q -
          g.inner q (gradientFun g (branchEnergy g B) q) (gradientFun g f q) / t +
          (branchEnergy g B q / (2 * t ^ 2) -
            laplacian (leviCivitaConnection g) g (branchEnergy g B) q / (2 * t)) * f q) := by
  let b : ℝ := -(2 * t)⁻¹
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g B) q :=
    ((Comparison.Volume.contMDiffOn_branchEnergy B q hq).contMDiffAt
      (B.hom.open_target.mem_nhds hq)).of_le ENat.LEInfty.out
  have hb : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * branchEnergy g B y) q :=
    contMDiffAt_const.mul he
  have hform (y : M) : -branchEnergy g B y / (2 * t) = b * branchEnergy g B y := by
    dsimp only [b]
    ring
  simp_rw [hform]
  have hprod : ContMDiffAt I 𝓘(ℝ, ℝ) 2
      (fun y => Real.exp (b * branchEnergy g B y) * f y) q :=
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp q hb).mul hf
  rw [laplacian_const_mul_of_contMDiffAt g hprod c,
    laplacian_exp_mul (leviCivitaConnection g) g hb hf,
    laplacian_const_mul_of_contMDiffAt g he b]
  have hg : gradientFun g (fun y => b * branchEnergy g B y) q =
      b • gradientFun g (branchEnergy g B) q :=
    gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [branchEnergy_eikonal B hq]
  dsimp only [b]
  field_simp
  ring

private theorem heatParametrix_residual_scalar
    (c z e d b a l r k s t : ℝ) :
    c * z * ((e / (2 * t ^ 2) - d / (2 * t)) * s + k * s / t) * a -
        c * z * s * (l - r / t + (e / (2 * t ^ 2) - b / (2 * t)) * a) =
      c * z * (s / t * (r + (k + (b - d) / 2) * a) - s * l) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem heatParametrix_residual
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source)
    (N : ℕ) {q : M} (hq : q ∈ B.dom ∩ B.inv ⁻¹' U) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => B.heatParametrix N s q) t -
        laplacian (leviCivitaConnection g) g (B.heatParametrix N t) q =
      -(4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t ^ N *
        laplacian (leviCivitaConnection g) g
          (heatParametrixCoefficientInCoordinates g B.hom B.inv
            (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) N) q := by
  let a := heatParametrixCoefficientInCoordinates g B.hom B.inv
    (fun v => paramDensity g B.hom v / paramDensity g B.hom 0)
  let e := branchEnergy g B
  let d : ℝ := Module.finrank ℝ E
  let c : ℝ := (4 * Real.pi * t) ^ (-d / 2)
  let L : ℕ → ℝ := fun k => laplacian (leviCivitaConnection g) g (a k) q
  let R : ℕ → ℝ := fun k => g.inner q (gradientFun g e q) (gradientFun g (a k) q)
  let F : ℕ → ℝ → M → ℝ := fun k s y =>
    (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s)) * s ^ k * a k y
  have hV : IsOpen (B.dom ∩ B.inv ⁻¹' U) :=
    B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target hU
  have ha (k : ℕ) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (a k) q :=
    ((B.contMDiffOn_heatParametrixCoefficientInCoordinates hU hstar hsub k q hq).contMDiffAt
      (hV.mem_nhds hq)).of_le ENat.LEInfty.out
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q :=
    ((Comparison.Volume.contMDiffOn_branchEnergy B q hq.1).contMDiffAt
      (B.hom.open_target.mem_nhds hq.1)).of_le ENat.LEInfty.out
  have hF (k : ℕ) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F k t) q :=
    ((contMDiffAt_const.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
      (he.neg.div_const (2 * t)))).mul contMDiffAt_const).mul (ha k)
  have hD (k : ℕ) : HasDerivAt (fun s => F k s q)
      (c * Real.exp (-e q / (2 * t)) *
        ((e q / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) * a k q) t :=
    hasDerivAt_gaussian_power d (e q) (a k q) k ht
  have hL (k : ℕ) : laplacian (leviCivitaConnection g) g (F k t) q =
      c * Real.exp (-e q / (2 * t)) * t ^ k *
        (L k - R k / t + (e q / (2 * t ^ 2) - laplacian (leviCivitaConnection g) g e q / (2 * t)) * a k q) := by
    have hfun : F k t = fun y => (c * t ^ k) * (Real.exp (-e y / (2 * t)) * a k y) := by
      funext y
      dsimp only [F, c]
      ac_rfl
    rw [hfun, laplacian_gaussian_mul B hq.1 (ha k) (c * t ^ k) ht.ne']
    dsimp only [L, R, e]
    ac_rfl
  have htransport (k : ℕ) : R k + ((k : ℝ) +
      (laplacian (leviCivitaConnection g) g e q - d) / 2) * a k q =
      match k with | 0 => 0 | j + 1 => L j := by
    have hqexp : Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from B.inv q) = q :=
      B.right_inv hq.1
    have hk : MDifferentiableAt I 𝓘(ℝ, ℝ) (a k)
        (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from B.inv q)) := by
      rw [hqexp]
      exact (ha k).mdifferentiableAt (by norm_num)
    have hd := hasDerivAt_comp_intrinsicGeodesic B
      (u := (show TangentSpace I p from B.inv q)) (B.hom.map_target hq.1) hk
    have h := B.heatParametrixCoefficientInCoordinates_transport hU hstar hsub k hq.2
    change deriv (fun s => a k (Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p
      (show TangentSpace I p from B.inv q) s)) 1 + _ = _ at h
    rw [hd.deriv, hqexp] at h
    rw [g.symm q (gradientFun g (a k) q) (gradientFun g e q)] at h
    exact h
  let P : ℕ → ℝ := fun k => match k with | 0 => 0 | j + 1 => t ^ j * L j
  have hterm (k : ℕ) : deriv (fun s => F k s q) t - laplacian (leviCivitaConnection g) g (F k t) q =
      c * Real.exp (-e q / (2 * t)) * (P k - P (k + 1)) := by
    rw [(hD k).deriv, hL k]
    have hstep : t ^ k / t * (match k with | 0 => 0 | j + 1 => L j) = P k := by
      cases k with
      | zero => simp [P]
      | succ k => simp only [P, pow_succ, mul_div_cancel_right₀ _ ht.ne']
    have hp : (k : ℝ) * t ^ (k - 1) = (k : ℝ) * t ^ k / t := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ, mul_div_assoc, div_self ht.ne', mul_one]
    rw [hp]
    rw [heatParametrix_residual_scalar c (Real.exp (-e q / (2 * t))) (e q) d
      (laplacian (leviCivitaConnection g) g e q) (a k q) (L k) (R k) (k : ℝ) (t ^ k) t,
      htransport k, hstep]
  have hsum (s : ℝ) : B.heatParametrix N s = fun y => ∑ k ∈ Finset.range (N + 1), F k s y := by
    funext y
    simp only [heatParametrix, Finset.mul_sum, F, d, a]
    apply Finset.sum_congr rfl
    intro k _
    simp only [e, mul_assoc]
  have htime : (fun s => B.heatParametrix N s q) = fun s => ∑ k ∈ Finset.range (N + 1), F k s q := by
    funext s
    exact congrFun (hsum s) q
  have hderiv : deriv (fun s => ∑ k ∈ Finset.range (N + 1), F k s q) t =
      ∑ k ∈ Finset.range (N + 1), deriv (fun s => F k s q) t := by
    have hd := deriv_sum (fun k (_ : k ∈ Finset.range (N + 1)) => (hD k).differentiableAt)
    have hfun : (∑ i ∈ Finset.range (N + 1), fun s => F i s q) =
        (fun s => ∑ i ∈ Finset.range (N + 1), F i s q) := by
      funext s
      simp only [Finset.sum_apply]
    rw [hfun] at hd
    exact hd
  rw [htime, hderiv, hsum t, laplacian_finset_sum_at (leviCivitaConnection g) g _
    (fun k _ => ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (hF k)).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    (fun k _ => (gradientFun_contMDiffAt_one g (hF k)).mdifferentiableAt one_ne_zero),
    ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  simp only [P, zero_sub]
  dsimp only [c, d, e, L, a]
  simp only [mul_neg, neg_mul, mul_assoc]

end DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch
