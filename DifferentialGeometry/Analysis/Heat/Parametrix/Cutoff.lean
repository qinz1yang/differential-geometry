module

public import DifferentialGeometry.Analysis.Heat.Parametrix.Coefficient
public import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobianTransport
public import DifferentialGeometry.Geometry.Exponential.BranchEnergy
public import DifferentialGeometry.Geometry.Operator.LaplacianExponential
public import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent

@[expose] public section

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius expMapC2Radius_pos expMap_contMDiffAt_infty_of_norm_lt_radius mem_expMapDiffeo_source_of_norm_lt_radius)
open DifferentialGeometry.Geometry.Comparison.Volume DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential.Inverse Geometry.Connection Geometry.Operator
open DifferentialGeometry.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space (TangentBundle I M)] [T2Space M]

private theorem continuousOn_heatParametrixCoefficient_source
    (g : SmoothRiemannianMetric I M) (p : M) (k : ℕ) :
    ContinuousOn (fun v : E => Real.sqrt (normalJacobian g p v) *
      laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k)
        (DifferentialGeometry.Geometry.Exponential.expMap g p ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v)))
      (Metric.ball (0 : E) (expMapC2Radius g p)) := by
  let U := Metric.ball (0 : E) (expMapC2Radius g p)
  let V := (normalChartAt g p).source ∩ (normalChartAt g p) ⁻¹' U
  have hV : IsOpen V :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hΔ := (contMDiffOn_laplacian_leviCivita g hV
    (contMDiffOn_heatParametrixCoefficient g p k)).continuousOn
  apply (contDiffOn_normalJacobian g p).continuousOn.sqrt.mul
  apply hΔ.comp
  · intro v hv
    exact (expMap_contMDiffAt_infty_of_norm_lt_radius g p (by simpa using hv)).continuousAt.continuousWithinAt
  · intro v hv
    have hsrc := mem_expMapDiffeo_source_of_norm_lt_radius g p (by simpa using hv)
    have heq : expMapDiffeo g p v =
        DifferentialGeometry.Geometry.Exponential.expMap g p ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v) :=
      expMapDiffeo_apply_eq g p hsrc
    change DifferentialGeometry.Geometry.Exponential.expMap g p ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v) ∈ V
    rw [← heq]
    refine ⟨(expMapDiffeo g p).map_source hsrc, ?_⟩
    have hinv : normalChartAt g p (expMapDiffeo g p v) = v :=
      (expMapDiffeo g p).left_inv hsrc
    change normalChartAt g p (expMapDiffeo g p v) ∈ U
    rw [hinv]
    exact hv

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem hasDerivAt_heatParametrixCoefficient_zero_intrinsicGeodesic
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    HasDerivAt (fun t : ℝ => heatParametrixCoefficient g p 0
        (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t))
      ((Module.finrank ℝ E - laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) / 2 *
        heatParametrixCoefficient g p 0
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) 1 := by
  have hc := normalChartAt_intrinsicGeodesic g hEnorm p x
    (t := 1) (by simpa only [one_smul] using hx)
  rw [one_smul] at hc
  have hq : normalChartAt g p (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) = x := by
    rw [DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic_def]
    exact hc
  have hd := hasDerivAt_normalJacobian_inv_sqrt_intrinsicGeodesic B hx hB
  simpa only [heatParametrixCoefficient_zero, hq] using hd

theorem hasDerivAt_heatParametrixCoefficient_succ_intrinsicGeodesic
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (k : ℕ) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    HasDerivAt (fun t : ℝ => heatParametrixCoefficient g p (k + 1)
        (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t))
      (((Module.finrank ℝ E - laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) / 2 - (k + 1 : ℝ)) *
        heatParametrixCoefficient g p (k + 1)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) +
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x))) 1 := by
  let Q := fun v : E => Real.sqrt (normalJacobian g p v) *
    laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k)
      (DifferentialGeometry.Geometry.Exponential.expMap g p ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v))
  have hstar : StarConvex ℝ (0 : E) (Metric.ball 0 (expMapC2Radius g p)) :=
    (convex_ball (0 : E) (expMapC2Radius g p)).starConvex
      (Metric.mem_ball_self (expMapC2Radius_pos g p))
  have hI := hasDerivAt_radialIntegral_smul k Metric.isOpen_ball hstar
    (continuousOn_heatParametrixCoefficient_source g p k) (by simpa using hx)
  have h0 := hasDerivAt_normalJacobian_inv_sqrt_radial_one B hx hB
  have hd := h0.mul hI
  have hechart := normalChartAt_intrinsicGeodesic_eventuallyEq g hEnorm p x
    (t := 1) (by simpa only [one_smul] using hx)
  have heq : (fun t : ℝ => heatParametrixCoefficient g p (k + 1)
      (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t)) =ᶠ[𝓝 1]
      fun t : ℝ => (Real.sqrt (normalJacobian g p (t • x)))⁻¹ * radialIntegral k Q (t • x) := by
    filter_upwards [hechart] with t ht
    rw [heatParametrixCoefficient_succ, ht]
  have hq : normalChartAt g p (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) = x := by
    rw [DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic_def]
    simpa only [one_smul] using hechart.eq_of_nhds
  have ha : heatParametrixCoefficient g p (k + 1)
      (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) =
      (Real.sqrt (normalJacobian g p x))⁻¹ * radialIntegral k Q x := by
    rw [heatParametrixCoefficient_succ, hq]
  have hxexp : DifferentialGeometry.Geometry.Exponential.expMap g p ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm x) =
      DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x) :=
    congrFun (DifferentialGeometry.Geometry.Exponential.Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p) _
  have hpos := normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p hx)
  have hs : Real.sqrt (normalJacobian g p x) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  simp only [one_smul, Q, smul_eq_mul, hxexp, ha]
  field_simp
  ring

theorem heatParametrixCoefficient_transport
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (k : ℕ) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    deriv (fun t : ℝ => heatParametrixCoefficient g p k
        (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (show TangentSpace I p from x) t)) 1 +
      ((k : ℝ) + (laplacian (leviCivitaConnection g) g (branchEnergy g B)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) -
        Module.finrank ℝ E) / 2) *
        heatParametrixCoefficient g p k
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) =
      match k with
      | 0 => 0
      | j + 1 => laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p j)
          (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) := by
  cases k with
  | zero =>
    rw [(hasDerivAt_heatParametrixCoefficient_zero_intrinsicGeodesic B hx hB).deriv]
    simp only [Nat.cast_zero, zero_add]
    ring
  | succ k =>
    rw [(hasDerivAt_heatParametrixCoefficient_succ_intrinsicGeodesic B k hx hB).deriv]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

end DifferentialGeometry.Analysis.Heat.Parametrix
end
end

section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius mem_expMapDiffeo_source_of_norm_lt_radius)
open DifferentialGeometry.Geometry.Exponential.Inverse DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Volume Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def heatParametrix (g : SmoothRiemannianMetric I M)
    {hEnorm : IsMetricNorm g} {p : M} (B : Branch.ExponentialInverseBranch g hEnorm p)
    (N : ℕ) (t : ℝ) (q : M) : ℝ :=
  (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-branchEnergy g B q / (2 * t)) *
    ∑ k ∈ Finset.range (N + 1), t ^ k * heatParametrixCoefficient g p k q

theorem hasDerivAt_heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (N : ℕ) (q : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatParametrix g B N s q)
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) *
        ((branchEnergy g B q / (2 * t ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * t)) *
          (∑ k ∈ Finset.range (N + 1), t ^ k * heatParametrixCoefficient g p k q) +
          ∑ k ∈ Finset.range (N + 1),
            (k : ℝ) * t ^ (k - 1) * heatParametrixCoefficient g p k q)) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hbase : 4 * Real.pi * t ≠ 0 := by positivity
  have hn := ((hasDerivAt_id t).const_mul (4 * Real.pi)).rpow_const
    (p := -(Module.finrank ℝ E : ℝ) / 2) (Or.inl hbase)
  have he := ((hasDerivAt_const t (-branchEnergy g B q)).div
    ((hasDerivAt_id t).const_mul 2) (mul_ne_zero (by norm_num) ht0)).exp
  have hs : HasDerivAt
      (fun s => ∑ k ∈ Finset.range (N + 1), s ^ k * heatParametrixCoefficient g p k q)
      (∑ k ∈ Finset.range (N + 1),
        (k : ℝ) * t ^ (k - 1) * heatParametrixCoefficient g p k q) t := by
    have hsum := HasDerivAt.sum (u := Finset.range (N + 1))
      (fun k (_ : k ∈ Finset.range (N + 1)) =>
        ((hasDerivAt_id t).pow k).mul_const (heatParametrixCoefficient g p k q))
    convert! hsum using 1
    · ext s
      simp
    · simp only [id_eq, mul_one]
  apply ((hn.mul he).mul hs).congr_deriv
  simp only [id_eq, Pi.div_apply, Pi.mul_apply, mul_one]
  rw [Real.rpow_sub_one hbase]
  field_simp
  ring

theorem contMDiffOn_heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (N : ℕ) (t : ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (heatParametrix g B N t)
      (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))) := by
  apply ContMDiffOn.mul
  · apply contMDiffOn_const.mul
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact ((contMDiffOn_branchEnergy B).mono (fun _ h => by exact h.1)).neg.div_const (2 * t)
  · intro q hq
    exact ContMDiffWithinAt.sum fun k _ => contMDiffWithinAt_const.mul
      ((contMDiffOn_heatParametrixCoefficient g p k).mono (fun _ h => by exact h.2) q hq)

private theorem laplacian_heatParametrix_scalar
    (t L R V D A : ℝ) (ht0 : t ≠ 0) :
    L + 2 * (-(2 * t)⁻¹ * R) +
        (-(2 * t)⁻¹ * D + -(2 * t)⁻¹ * (-(2 * t)⁻¹ * (2 * V))) * A =
      L - R / t + (V / (2 * t ^ 2) - D / (2 * t)) * A := by
  field_simp
  ring

theorem laplacian_heatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (N : ℕ) {t : ℝ} (ht : 0 < t) {q : M}
    (hqB : q ∈ B.dom)
    (hqC : q ∈ (normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :
    laplacian (leviCivitaConnection g) g (heatParametrix g B N t) q =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) *
        ∑ k ∈ Finset.range (N + 1), t ^ k *
          (laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k) q -
            g.inner q (gradientFun g (branchEnergy g B) q)
              (gradientFun g (heatParametrixCoefficient g p k) q) / t +
            (branchEnergy g B q / (2 * t ^ 2) -
              laplacian (leviCivitaConnection g) g (branchEnergy g B) q / (2 * t)) *
              heatParametrixCoefficient g p k q) := by
  let c : ℝ := (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let b : ℝ := -(2 * t)⁻¹
  let e := branchEnergy g B
  let a := heatParametrixCoefficient g p
  let F : ℕ → M → ℝ := fun k y => c * (Real.exp (b * e y) * (t ^ k * a k y))
  have hV : IsOpen ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have ha : ∀ k, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (a k) q := fun k =>
    ((contMDiffOn_heatParametrixCoefficient g p k q hqC).contMDiffAt
      (hV.mem_nhds hqC)).of_le ENat.LEInfty.out
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q :=
    ((contMDiffOn_branchEnergy B q hqB).contMDiffAt
      (B.hom.open_target.mem_nhds hqB)).of_le ENat.LEInfty.out
  have hne {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f q) :
      ∀ᶠ y in 𝓝 q, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf).mono
      fun y hy => hy.mdifferentiableAt (by norm_num)
  have hmd {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f q) :
      MDiffAt (T% fun y => gradientFun g f y) q :=
    (gradientFun_contMDiffAt_one g hf).mdifferentiableAt one_ne_zero
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) q :=
    contMDiffAt_const.mul he
  have hexp : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => Real.exp (b * e y)) q :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp q hbe
  have htka (k : ℕ) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => t ^ k * a k y) q :=
    contMDiffAt_const.mul (ha k)
  have hF (k : ℕ) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F k) q :=
    contMDiffAt_const.mul (hexp.mul (htka k))
  have heq : heatParametrix g B N t = fun y => ∑ k ∈ Finset.range (N + 1), F k y := by
    funext y
    dsimp only [heatParametrix, F, c, b, e, a]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show -(2 * t)⁻¹ * branchEnergy g B y = -branchEnergy g B y / (2 * t) by ring]
    ring
  rw [heq, laplacian_finset_sum_at (leviCivitaConnection g) g _
    (fun k _ => hne (hF k)) (fun k _ => hmd (hF k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hkF : F k = (c * t ^ k) • (fun y => Real.exp (b * e y) * a k y) := by
    funext y
    change c * (Real.exp (b * e y) * (t ^ k * a k y)) =
      (c * t ^ k) * (Real.exp (b * e y) * a k y)
    ring
  let J : TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ := g.inner q
  have hinner_left (v w : TangentSpace I q) :
      J (b • v) w = b * J v w := by
    exact congrArg (fun A : TangentSpace I q →L[ℝ] ℝ => A w) (J.map_smul b v)
  have hinner_right (v w : TangentSpace I q) :
      J v (b • w) = b * J v w := by
    exact (J v).map_smul b w
  have hbeΔ := laplacian_smul_at (leviCivitaConnection g) g b (hne he) (hmd he)
  change laplacian (leviCivitaConnection g) g (fun y => b * e y) q =
    b * laplacian (leviCivitaConnection g) g e q at hbeΔ
  have hbeGrad := gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))
  change gradientFun g (fun y => b * e y) q = b • gradientFun g e q at hbeGrad
  have houter := laplacian_smul_at (leviCivitaConnection g) g (c * t ^ k)
    (hne (hexp.mul (ha k))) (hmd (hexp.mul (ha k)))
  change laplacian (leviCivitaConnection g) g
      ((c * t ^ k) • (fun y => Real.exp (b * e y) * a k y)) q =
    (c * t ^ k) * laplacian (leviCivitaConnection g) g
      (fun y => Real.exp (b * e y) * a k y) q at houter
  rw [hkF, houter, laplacian_exp_mul (leviCivitaConnection g) g hbe (ha k)]
  rw [hbeΔ, hbeGrad]
  rw [hinner_left, hinner_right, hinner_left]
  rw [show J (gradientFun g e q) (gradientFun g e q) = 2 * e q from DifferentialGeometry.Geometry.Exponential.branchEnergy_eikonal B hqB]
  have hex : b * e q = -branchEnergy g B q / (2 * t) := by dsimp [b, e]; ring
  rw [hex]
  have hscalar := laplacian_heatParametrix_scalar t
    (laplacian (leviCivitaConnection g) g (a k) q)
    (J (gradientFun g e q) (gradientFun g (a k) q))
    (e q) (laplacian (leviCivitaConnection g) g e q) (a k q) ht.ne'
  refine (congrArg (fun z : ℝ => (c * t ^ k) *
    (Real.exp (-branchEnergy g B q / (2 * t)) * z)) hscalar).trans ?_
  dsimp only [c, e, a, J]
  simp only [mul_assoc]
  rw [mul_left_comm (t ^ k) (Real.exp (-branchEnergy g B q / (2 * t)))]

theorem heatParametrix_residual
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (N : ℕ) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (hB : x ∈ B.hom.source)
    {t : ℝ} (ht : 0 < t) :
    let q := DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)
    deriv (fun s => heatParametrix g B N s q) t -
        laplacian (leviCivitaConnection g) g (heatParametrix g B N t) q =
      -(4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t ^ N *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p N) q := by
  let q := DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)
  change deriv (fun s => heatParametrix g B N s q) t -
    laplacian (leviCivitaConnection g) g (heatParametrix g B N t) q = _
  have ht0 : t ≠ 0 := ht.ne'
  have hqB : q ∈ B.dom := by
    rw [show q = B.hom x from B.hom_eq hB]
    exact B.hom.map_source hB
  have hsrc := mem_expMapDiffeo_source_of_norm_lt_radius g p hx
  have hqexp : expMapDiffeo g p x = q := by
    rw [expMapDiffeo_apply_eq g p hsrc]
    exact congrFun (DifferentialGeometry.Geometry.Exponential.Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p) _
  have hqC : q ∈ (normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) := by
    rw [← hqexp]
    refine ⟨(expMapDiffeo g p).map_source hsrc, ?_⟩
    change normalChartAt g p (expMapDiffeo g p x) ∈ Metric.ball 0 (expMapC2Radius g p)
    have hinv : normalChartAt g p (expMapDiffeo g p x) = x := (expMapDiffeo g p).left_inv hsrc
    rw [hinv]
    simpa using hx
  have hV : IsOpen ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  let C : ℕ → ℝ := fun k => heatParametrixCoefficient g p k q
  let L : ℕ → ℝ := fun k => laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p k) q
  let R : ℕ → ℝ := fun k => g.inner q (gradientFun g (branchEnergy g B) q)
    (gradientFun g (heatParametrixCoefficient g p k) q)
  let e := branchEnergy g B q
  let d : ℝ := Module.finrank ℝ E
  let le := laplacian (leviCivitaConnection g) g (branchEnergy g B) q
  have htransport (k : ℕ) : R k + ((k : ℝ) + (le - d) / 2) * C k =
      match k with | 0 => 0 | j + 1 => L j := by
    have hk : MDifferentiableAt I 𝓘(ℝ, ℝ) (heatParametrixCoefficient g p k) q :=
      ((contMDiffOn_heatParametrixCoefficient g p k q hqC).contMDiffAt
        (hV.mem_nhds hqC)).mdifferentiableAt (by simp)
    have hd := DifferentialGeometry.Geometry.Exponential.hasDerivAt_comp_intrinsicGeodesic B (u := (show TangentSpace I p from x)) hB hk
    have h := heatParametrixCoefficient_transport B k hx hB
    rw [hd.deriv] at h
    rw [g.symm q (gradientFun g (heatParametrixCoefficient g p k) q)
      (gradientFun g (branchEnergy g B) q)] at h
    exact h
  have hpow (k : ℕ) : (k : ℝ) * t ^ (k - 1) = (k : ℝ) * t ^ k / t := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have hsum :
      ((e / (2 * t ^ 2) - d / (2 * t)) *
        (∑ k ∈ Finset.range (N + 1), t ^ k * C k) +
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) * t ^ (k - 1) * C k) -
      (∑ k ∈ Finset.range (N + 1), t ^ k *
        (L k - R k / t + (e / (2 * t ^ 2) - le / (2 * t)) * C k)) =
      ∑ k ∈ Finset.range (N + 1),
        (t ^ k / t * (match k with | 0 => 0 | j + 1 => L j) - t ^ k * L k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hpow k, ← htransport k]
    field_simp
    ring
  have hcancel (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1),
        (t ^ k / t * (match k with | 0 => 0 | j + 1 => L j) - t ^ k * L k)) =
        -t ^ n * L n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [pow_succ]
      field_simp
      ring
  rw [(hasDerivAt_heatParametrix B N q ht).deriv,
    laplacian_heatParametrix B N ht hqB hqC, ← mul_sub]
  change (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-branchEnergy g B q / (2 * t)) *
      (((e / (2 * t ^ 2) - d / (2 * t)) *
        (∑ k ∈ Finset.range (N + 1), t ^ k * C k) +
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) * t ^ (k - 1) * C k) -
      (∑ k ∈ Finset.range (N + 1), t ^ k *
        (L k - R k / t + (e / (2 * t ^ 2) - le / (2 * t)) * C k))) = _
  rw [hsum, hcancel N]
  ring

end DifferentialGeometry.Analysis.Heat.Parametrix
end
end

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius mem_expMapDiffeo_source_of_norm_lt_radius)
open DifferentialGeometry.Geometry.Exponential.Inverse DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Volume Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def heatParametrixLocalDomain
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) : Set M :=
  B.dom ∩ ((normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))

private theorem isOpen_heatParametrixLocalDomain
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) : IsOpen (heatParametrixLocalDomain B) :=
  B.hom.open_target.inter (((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
    (normalChartAt g p).open_source Metric.isOpen_ball)

private theorem centre_mem_heatParametrixLocalDomain
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source) :
    p ∈ heatParametrixLocalDomain B := by
  have hz : B.hom 0 = p := by
    rw [← B.hom_eq hB]
    simp only [map_zero, DifferentialGeometry.Geometry.Exponential.expMapIntrinsic_zero]
  refine ⟨?_, normalChartAt_source g p, ?_⟩
  · change p ∈ B.hom.target
    have hm := B.hom.map_source hB
    simpa only [hz] using hm
  · change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
    rw [normalChartAt_centre]
    simpa using DifferentialGeometry.Geometry.Exponential.GaussLemma.expMapC2Radius_pos g p

theorem exists_heatParametrix_cutoff
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[nhds p] 1 ∧
      tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  obtain ⟨χ, hχ, hc, h1, hs, hb⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (K := {p}) isCompact_singleton (isOpen_heatParametrixLocalDomain B)
    (singleton_subset_iff.mpr (centre_mem_heatParametrixLocalDomain B hB))
  refine ⟨χ, hχ, hc, ?_, hs, hb⟩
  simpa only [nhdsSet_singleton] using h1

def cutoffHeatParametrix (g : SmoothRiemannianMetric I M)
    {hEnorm : IsMetricNorm g} {p : M} (B : Branch.ExponentialInverseBranch g hEnorm p)
    (χ : M → ℝ) (N : ℕ) (t : ℝ) (q : M) : ℝ :=
  χ q * heatParametrix g B N t q

theorem contMDiff_cutoffHeatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))) (N : ℕ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (cutoffHeatParametrix g B χ N t) := by
  apply contMDiff_of_tsupport
  intro q hq
  have hqχ : q ∈ tsupport χ :=
    tsupport_mul_subset_left hq
  have hqU := hs hqχ
  exact hχ.contMDiffAt.mul ((contMDiffOn_heatParametrix B N t q hqU).contMDiffAt
    ((isOpen_heatParametrixLocalDomain B).mem_nhds hqU))

theorem hasCompactSupport_cutoffHeatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hc : HasCompactSupport χ)
    (N : ℕ) (t : ℝ) : HasCompactSupport (cutoffHeatParametrix g B χ N t) :=
  hc.mul_right

private theorem contMDiffAt_heatParametrix_joint
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (N : ℕ) {t : ℝ} (ht : 0 < t) {q : M}
    (hq : q ∈ heatParametrixLocalDomain B) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => heatParametrix g B N z.1 z.2) (t, q) := by
  have he := (contMDiffOn_branchEnergy B q hq.1).contMDiffAt
    (B.hom.open_target.mem_nhds hq.1)
  have ha (k : ℕ) := (contMDiffOn_heatParametrixCoefficient g p k q hq.2).contMDiffAt
    ((((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball).mem_nhds hq.2)
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 4 * Real.pi * z.1) (t, q) :=
    contMDiffAt_const.mul contMDiffAt_fst
  have hbase : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (4 * Real.pi * z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (t, q) := by
    have hr := (Real.contDiffAt_rpow_const_of_ne (n := ∞)
      (p := -(Module.finrank ℝ E : ℝ) / 2) (by positivity : 4 * Real.pi * t ≠ 0)).contMDiffAt
    exact hr.comp (t, q) harg
  have hden : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1) (t, q) := contMDiffAt_const.mul contMDiffAt_fst
  have hneg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => -branchEnergy g B z.2) (t, q) :=
    (he.comp (t, q) contMDiffAt_snd).neg
  have hfrac := hneg.div₀ hden (by change 2 * t ≠ 0; positivity)
  have hexp := Real.contDiff_exp.contMDiff.contMDiffAt.comp (t, q) hfrac
  exact (hbase.mul hexp).mul (ContMDiffAt.sum fun k _ =>
    (contMDiffAt_fst.pow k).mul ((ha k).comp (t, q) contMDiffAt_snd))

theorem contMDiffOn_cutoffHeatParametrix_joint
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => cutoffHeatParametrix g B χ N z.1 z.2) (Ioi 0 ×ˢ univ) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hq : z.2 ∈ tsupport χ
  · exact (hχ.contMDiffAt.comp z contMDiffAt_snd).mul
      (contMDiffAt_heatParametrix_joint B N hz.1 (hs hq))
  · have he : χ =ᶠ[nhds z.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    have hz0 : (fun w : ℝ × M => cutoffHeatParametrix g B χ N w.1 w.2) =ᶠ[nhds z]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [he.comp_tendsto continuousAt_snd] with w hw
      change χ w.2 * heatParametrix g B N w.1 w.2 = 0
      rw [show χ w.2 = 0 from hw, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hz0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem laplacian_mul_of_contMDiffAt
    {g : SmoothRiemannianMetric I M} {χ v : M → ℝ} {q : M}
    (hχ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ q) (hv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ v q) :
    laplacian (leviCivitaConnection g) g (fun y => χ y * v y) q =
      χ q * laplacian (leviCivitaConnection g) g v q +
        v q * laplacian (leviCivitaConnection g) g χ q +
          2 * g.inner q (gradientFun g χ q) (gradientFun g v q) := by
  have hn {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f q) :
      ∀ᶠ y in nhds q, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
      (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out))).mono
      fun y hy => hy.mdifferentiableAt (by simp)
  exact laplacian_mul_at (leviCivitaConnection g) g (hn hχ) (hn hv)
    ((gradientFun_contMDiffAt g hχ).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hv).mdifferentiableAt (by simp))

theorem cutoffHeatParametrix_residual_on_domain
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (N : ℕ) {t : ℝ} (ht : 0 < t)
    {q : M} (hq : q ∈ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))) :
    deriv (fun s => cutoffHeatParametrix g B χ N s q) t -
        laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) q =
      χ q * (deriv (fun s => heatParametrix g B N s q) t -
        laplacian (leviCivitaConnection g) g (heatParametrix g B N t) q) -
        heatParametrix g B N t q * laplacian (leviCivitaConnection g) g χ q -
        2 * g.inner q (gradientFun g χ q) (gradientFun g (heatParametrix g B N t) q) := by
  have hv := (contMDiffOn_heatParametrix B N t q hq).contMDiffAt
    ((isOpen_heatParametrixLocalDomain B).mem_nhds hq)
  have hd := ((hasDerivAt_heatParametrix B N q ht).const_mul (χ q)).deriv
  have h0 := (hasDerivAt_heatParametrix B N q ht).deriv
  have hl := laplacian_mul_of_contMDiffAt (g := g) hχ.contMDiffAt hv
  change deriv (fun s => χ q * heatParametrix g B N s q) t -
    laplacian (leviCivitaConnection g) g (fun y => χ y * heatParametrix g B N t y) q = _
  rw [hd, hl, h0]
  ring

theorem cutoffHeatParametrix_residual_at_exp
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (N : ℕ) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (hB : x ∈ B.hom.source)
    {t : ℝ} (ht : 0 < t) :
    let q := DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)
    deriv (fun s => cutoffHeatParametrix g B χ N s q) t -
        laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) q =
      -χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t ^ N *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p N) q -
        heatParametrix g B N t q * laplacian (leviCivitaConnection g) g χ q -
        2 * g.inner q (gradientFun g χ q) (gradientFun g (heatParametrix g B N t) q) := by
  let q := DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from x)
  have hqB : q ∈ B.dom := by
    rw [show q = B.hom x from B.hom_eq hB]
    exact B.hom.map_source hB
  have hsrc := mem_expMapDiffeo_source_of_norm_lt_radius g p hx
  have hqexp : expMapDiffeo g p x = q := by
    rw [expMapDiffeo_apply_eq g p hsrc]
    exact congrFun (DifferentialGeometry.Geometry.Exponential.Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p) _
  have hqC : q ∈ (normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) := by
    rw [← hqexp]
    refine ⟨(expMapDiffeo g p).map_source hsrc, ?_⟩
    change normalChartAt g p (expMapDiffeo g p x) ∈ Metric.ball 0 (expMapC2Radius g p)
    have hinv : normalChartAt g p (expMapDiffeo g p x) = x :=
      (expMapDiffeo g p).left_inv hsrc
    rw [hinv]
    simpa using hx
  have h := cutoffHeatParametrix_residual_on_domain B hχ N ht ⟨hqB, hqC⟩
  dsimp only at h ⊢
  rw [heatParametrix_residual B N hx hB ht] at h
  exact h.trans (by ring)

theorem exists_heatParametrix_cutoff_in
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source)
    {V : Set M} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[nhds p] 1 ∧
      tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))) ∩
        (B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∩ V ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  have hpU := centre_mem_heatParametrixLocalDomain B hB
  have hz : B.inv p = 0 := by
    have hinv := B.left_inv hB
    simpa only [map_zero, DifferentialGeometry.Geometry.Exponential.expMapIntrinsic_zero] using hinv
  have hsmall : p ∈ B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) := by
    refine ⟨hpU.1, ?_⟩
    change B.inv p ∈ Metric.ball 0 (expMapC2Radius g p)
    rw [hz]
    simpa using DifferentialGeometry.Geometry.Exponential.GaussLemma.expMapC2Radius_pos g p
  have hopen : IsOpen (heatParametrixLocalDomain B ∩
      B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) ∩ V) := by
    have hh : IsOpen (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :=
      B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target Metric.isOpen_ball
    have hh' : IsOpen (heatParametrixLocalDomain B ∩
        (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))) :=
      (isOpen_heatParametrixLocalDomain B).inter hh
    have heq : heatParametrixLocalDomain B ∩
        (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) =
      heatParametrixLocalDomain B ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) := by
      ext q
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, h.1.1, h.2⟩
    rw [heq] at hh'
    exact hh'.inter hV
  obtain ⟨χ, hχ, hc, h1, hs, hb⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (K := {p}) isCompact_singleton hopen
    (singleton_subset_iff.mpr ⟨⟨hpU, hsmall.2⟩, hpV⟩)
  refine ⟨χ, hχ, hc, ?_, hs, hb⟩
  simpa only [nhdsSet_singleton] using h1

theorem cutoffHeatParametrix_residual_eq_zero_of_notMem_tsupport
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))) (N : ℕ) (t : ℝ)
    {q : M} (hq : q ∉ tsupport χ) :
    deriv (fun s => cutoffHeatParametrix g B χ N s q) t -
      laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) q = 0 := by
  have he : χ =ᶠ[nhds q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  have hz : χ q = 0 := he.eq_of_nhds
  have hf : cutoffHeatParametrix g B χ N t =ᶠ[nhds q] (fun _ => 0) := by
    filter_upwards [he] with y hy
    change χ y * heatParametrix g B N t y = 0
    rw [show χ y = 0 from hy, zero_mul]
  have hl := laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g
    (contMDiff_cutoffHeatParametrix B hχ hs N t).contMDiffAt contMDiffAt_const hf
  have htime : (fun s => cutoffHeatParametrix g B χ N s q) = (fun _ => 0) := by
    funext s
    change χ q * heatParametrix g B N s q = 0
    rw [hz, zero_mul]
  rw [htime, hl]
  simp only [deriv_const, laplacian_const, sub_self]

theorem cutoffHeatParametrix_residual
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))))
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (q : M) :
    deriv (fun s => cutoffHeatParametrix g B χ N s q) t -
        laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) q =
      -χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t ^ N *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p N) q -
        heatParametrix g B N t q * laplacian (leviCivitaConnection g) g χ q -
        2 * g.inner q (gradientFun g χ q) (gradientFun g (heatParametrix g B N t) q) := by
  let residualAt (z : M) : Prop :=
    deriv (fun s => cutoffHeatParametrix g B χ N s z) t -
        laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) z =
      -χ z * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B z / (2 * t)) * t ^ N *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p N) z -
        heatParametrix g B N t z * laplacian (leviCivitaConnection g) g χ z -
        2 * g.inner z (gradientFun g χ z) (gradientFun g (heatParametrix g B N t) z)
  change residualAt q
  by_cases hq : q ∈ tsupport χ
  · have hqB : q ∈ B.dom := (hs hq).1
    have hx : B.inv q ∈ B.hom.source := B.hom.map_target hqB
    have hres : residualAt
        (DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from B.inv q)) :=
      cutoffHeatParametrix_residual_at_exp B hχ N (hsmall q hq) hx ht
    exact (congrArg residualAt (B.right_inv hqB)).mp hres
  · have he : χ =ᶠ[nhds q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    have hz : χ q = 0 := he.eq_of_nhds
    have hgrad : gradientFun g χ q = 0 := by
      apply gradientFun_eq_zero_of_mfderiv_eq_zero
      exact he.mfderiv_eq.trans
        (mfderiv_const (I := I) (I' := 𝓘(ℝ, ℝ)) (x := q) (c := (0 : ℝ)))
    have hlzero : laplacian (leviCivitaConnection g) g χ q = 0 :=
      (laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g hχ.contMDiffAt
        (show ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) q from
          contMDiffAt_const) he).trans (laplacian_const (leviCivitaConnection g) g 0 q)
    have hi : g.inner q (gradientFun g χ q)
        (gradientFun g (heatParametrix g B N t) q) = 0 := by
      rw [hgrad]
      exact map_zero (g.inner q) |>.symm ▸ rfl
    change _ = _
    calc
      _ = 0 := cutoffHeatParametrix_residual_eq_zero_of_notMem_tsupport B hχ hs N t hq
      _ = _ := by simp only [hz, hlzero, hi, neg_zero, zero_mul, mul_zero, sub_zero]

def cutoffHeatParametrixResidual (g : SmoothRiemannianMetric I M)
    {hEnorm : IsMetricNorm g} {p : M} (B : Branch.ExponentialInverseBranch g hEnorm p)
    (χ : M → ℝ) (N : ℕ) (t : ℝ) (q : M) : ℝ :=
  -χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-branchEnergy g B q / (2 * t)) * t ^ N *
    laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p N) q -
    heatParametrix g B N t q * laplacian (leviCivitaConnection g) g χ q -
    2 * g.inner q (gradientFun g χ q) (gradientFun g (heatParametrix g B N t) q)

theorem cutoffHeatParametrix_isHeatForcedOnStationary
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))))
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    (N : ℕ) (D : Analysis.TimeInterval.RealTimeInterval) (hD : D.carrier ⊆ Ioi 0) :
    Parabolic.IsHeatForcedOnStationary D g
      (cutoffHeatParametrixResidual g B χ N) (cutoffHeatParametrix g B χ N) where
  jointSmooth := (contMDiffOn_cutoffHeatParametrix_joint B hχ hs N).mono
    (prod_mono (D.regular_subset.trans hD) Subset.rfl)
  jointCont := (contMDiffOn_cutoffHeatParametrix_joint B hχ hs N).continuousOn.mono
    (prod_mono hD Subset.rfl)
  sliceSmooth t _ := contMDiff_cutoffHeatParametrix B hχ hs N t
  equation t ht q := by
    have htpos := hD (D.regular_subset ht)
    have hd := (hasDerivAt_heatParametrix B N q htpos).const_mul (χ q)
    have hder : HasDerivAt (fun s => cutoffHeatParametrix g B χ N s q)
        (deriv (fun s => cutoffHeatParametrix g B χ N s q) t) t :=
      hd.differentiableAt.hasDerivAt
    apply hder.congr_deriv
    have hres := cutoffHeatParametrix_residual B hχ hs hsmall N htpos q
    change deriv (fun s => cutoffHeatParametrix g B χ N s q) t =
      laplacian (leviCivitaConnection g) g (cutoffHeatParametrix g B χ N t) q +
        cutoffHeatParametrixResidual g B χ N t q
    dsimp only [cutoffHeatParametrixResidual]
    exact sub_eq_iff_eq_add'.mp hres

end DifferentialGeometry.Analysis.Heat.Parametrix
