module

public import DifferentialGeometry.Geometry.Bundle.Section
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowGluing
public import DifferentialGeometry.Geometry.Manifold.IntegralCurve.Flow
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreInterior
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRadialField
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalTube
public import DifferentialGeometry.Geometry.Comparison.Soul.DistanceEscape
public import DifferentialGeometry.Geometry.Comparison.Soul.RadialNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.OutwardFieldTwoTargets
public import DifferentialGeometry.Geometry.Comparison.Soul.InwardMinimizingDirections
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulSubmanifold
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace M]
  [T2Space (TangentBundle I M)] [IsRiemannianManifold I M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
omit [FiniteDimensional ℝ E] in
theorem exists_unit_of_inner_neg (g : SmoothRiemannianMetric I M) (q : M)
    (W u₀ : TangentSpace I q) (hW : g.inner q W u₀ < 0) :
    ∃ c : ℝ, 0 < c ∧ g.inner q (c • W) (c • W) = 1 := by
  have hCS := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g q W u₀
  have hWW : 0 < g.inner q W W := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ g.inner q u₀ u₀ := DifferentialGeometry.metric_inner_self_nonneg g q u₀
    have h0 : g.inner q W W * g.inner q u₀ u₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hnn
    nlinarith [sq_pos_of_neg hW]
  refine ⟨(Real.sqrt (g.inner q W W))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hWW), ?_⟩
  rw [SmoothRiemannianMetric.metric_inner_smul_self, inv_pow, Real.sq_sqrt hWW.le, inv_mul_cancel₀ hWW.ne']

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem exists_unit_strict_outward_of_fields (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {S : Set M} (hSne : S.Nonempty)
    (hScomp : IsCompact S) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfields : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ W : (x : M) → TangentSpace I x,
      ∀ q : M, r / 8 ≤ infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
        intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q (W q) u < 0)
    (q : M) (hq : q ∉ S) :
    ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
      ∀ u : TangentSpace I q, g.inner q u u = 1 →
        intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q v u < 0 := by
  have hpos : 0 < infDist q S := (hScomp.isClosed.notMem_iff_infDist_pos hSne).mp hq
  set r : ℝ := min r₀ (8 * infDist q S) with hr
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have hq8 : r / 8 ≤ infDist q S := by
    have := min_le_right r₀ (8 * infDist q S)
    linarith
  obtain ⟨W, hWout⟩ := hfields r hr0 (min_le_left _ _)
  obtain ⟨n, hnS, hn⟩ := hScomp.exists_infDist_eq_dist hSne q
  have hqn : 0 < dist q n := by rw [← hn]; exact hpos
  obtain ⟨u₀, hu₀, hu₀n⟩ := Exponential.soul_unit_minimizing_initial (I := I) g hEnorm q n hqn
  have hneg : g.inner q (W q) u₀ < 0 :=
    hWout q hq8 u₀ hu₀ (by rw [hn, hu₀n]; exact hnS)
  obtain ⟨c, hc, hcunit⟩ := exists_unit_of_inner_neg g q (W q) u₀ hneg
  refine ⟨c • W q, hcunit, fun u hu hend => ?_⟩
  have hWu := hWout q hq8 u hu hend
  have hlin : g.inner q (c • W q) u = c * g.inner q (W q) u := by
    rw [(g.inner q).map_smul]
    rfl
  rw [hlin]
  exact mul_neg_of_pos_of_neg hc hWu

theorem exists_soul_strict_outward_tube [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧ PathConnectedSpace S ∧
      maxSliceDim I S < Module.finrank ℝ E ∧
      (∀ q : M, q ∉ S → ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
        ∀ u : TangentSpace I q, g.inner q u u = 1 →
          intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q v u < 0) ∧
      let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
      let _ := embeddedSliceChartedSpace hS
      let a := normalBundlePrebundle g hEnorm hconv hB
      let _ := a.totalSpaceTopology
      let _ := a.toFiberBundle
      let _ := a.toVectorBundle
      ∃ ε > 0, ∃ Φ : PartialDiffeomorph
          ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) I
          (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S)) M ∞,
        Φ.source = {z | Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ε} ∧
        Φ.target = {q | infDist q S < ε} ∧
        (Φ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) → M) = normalExp (I := I) g hEnorm S ∧
        (∀ s : S, (⟨s, 0⟩ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S)) ∈ Φ.source ∧ Φ ⟨s, 0⟩ = s.1) ∧
        ∀ z ∈ Φ.source, Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) = infDist (Φ z) S := by
  classical
  obtain ⟨S, hSne, hScomp, hconv, hB, hdim, r₀, hr₀, -, -, hfields⟩ :=
    exists_soul_set_with_radial_outward_field g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, IsTotallyConvex.pathConnectedSpace g hEnorm hconv hSne,
    hdim, ?_, exists_normal_tube g hEnorm hsec hSne hScomp hconv hB⟩
  exact exists_unit_strict_outward_of_fields g hEnorm hSne hScomp hr₀
    (fun r hr hrr₀ => by
      obtain ⟨V, -, -, hV⟩ := hfields r hr hrr₀
      exact ⟨fun x => V x, hV⟩)

theorem exists_soul_strict_outward_tube_of_finrank_three [NoncompactSpace M]
    (hdim3 : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex g S ∧ relBoundary I S = ∅ ∧
      maxSliceDim I S ≤ 2 ∧
      ∀ q : M, q ∉ S → ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
        ∀ u : TangentSpace I q, g.inner q u u = 1 →
          intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q v u < 0 := by
  obtain ⟨S, hconv, hB, hSne, hScomp, -, hdim, hstrict, -⟩ :=
    exists_soul_strict_outward_tube g hEnorm hsec p
  exact ⟨S, hSne, hScomp, hconv, hB, by omega, hstrict⟩

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.Soul

open DifferentialGeometry.Topology.VectorBundle

section Generic

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Vb : B → Type*} [TopologicalSpace (TotalSpace F Vb)]
  [∀ b, NormedAddCommGroup (Vb b)] [∀ b, InnerProductSpace ℝ (Vb b)]
  [FiberBundle F Vb] [VectorBundle ℝ F Vb]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

omit [VectorBundle ℝ F Vb] in
theorem discCoreRadius_flow_eq_add
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F Vb) N ∞) {ϕ : Flow ℝ N} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ)
    (hray : ∀ (q : B) (v : Vb q), ‖v‖ = 1 → ∀ t, ℓ < t →
      e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩))
    {x : N} (hx : ℓ < ‖(e.symm x).2‖) {t : ℝ} (ht : ℓ < ‖(e.symm x).2‖ + t) :
    ‖(e.symm (ϕ t x)).2‖ = ‖(e.symm x).2‖ + t := by
  rcases hz : e.symm x with ⟨q, w⟩
  have hxe : x = e ⟨q, w⟩ := by rw [← hz, e.apply_symm_apply]
  rw [hz] at hx ht
  change ℓ < ‖w‖ at hx
  change ℓ < ‖w‖ + t at ht
  change _ = ‖w‖ + t
  set r : ℝ := ‖w‖ with hr
  have hr0 : 0 < r := hℓ.trans_lt hx
  set v : Vb q := r⁻¹ • w with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, ← hr,
      inv_mul_cancel₀ hr0.ne']
  have hwv : w = r • v := by
    rw [hvdef, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have key : ϕ t x = e ⟨q, (r + t) • v⟩ := by
    rw [hray q v hv (r + t) ht, hxe, hwv, hray q v hv r hx, ← Flow.map_add]
    congr 1
    ring
  rw [key, e.symm_apply_apply]
  change ‖(r + t) • v‖ = r + t
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (hℓ.trans_lt ht)]

variable [IsContMDiffRiemannianBundle IB ∞ F Vb]

private theorem continuous_discCoreRadius
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F Vb) N ∞) :
    Continuous (fun x : N => ‖(e.symm x).2‖) := by
  have h := (contMDiff_fiberRadiusSquared.comp e.symm.contMDiff).continuous.sqrt
  simpa only [Function.comp_def, fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using h

theorem mvfderiv_discCoreRadius_eq_one_of_ray
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F Vb) N ∞) {ϕ : Flow ℝ N} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ)
    (hray : ∀ (q : B) (v : Vb q), ‖v‖ = 1 → ∀ t, ℓ < t →
      e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩))
    (W : (x : N) → TangentSpace IN x)
    (hW : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) IN (fun t => ϕ t x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (W x)))
    {x : N} (hx : ℓ < ‖(e.symm x).2‖) :
    mvfderiv (I := IN) (fun y : N => ‖(e.symm y).2‖) x (W x) = 1 := by
  have hcont := continuous_discCoreRadius e
  have hopen : IsOpen {y : N | 0 < ‖(e.symm y).2‖} := isOpen_lt continuous_const hcont
  have hxpos : 0 < ‖(e.symm x).2‖ := hℓ.trans_lt hx
  have hsub : {y : N | 0 < ‖(e.symm y).2‖} ⊆ {y : N | (e.symm y).2 ≠ 0} :=
    fun y hy => norm_pos_iff.mp hy
  have hdiff : MDifferentiableAt IN 𝓘(ℝ, ℝ) (fun y : N => ‖(e.symm y).2‖) x :=
    (((contMDiffOn_discCoreRadius_off_zero e).mono hsub).contMDiffAt
      (hopen.mem_nhds hxpos)).mdifferentiableAt (by norm_num)
  refine Topology.Manifold.mvfderiv_eq_one_of_translating hdiff (Flow.map_zero_apply ϕ x) (hW x) ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ - ‖(e.symm x).2‖ < t := eventually_gt_nhds (by linarith)
  filter_upwards [hev] with t ht
  exact discCoreRadius_flow_eq_add e hℓ hray hx (by linarith)

end Generic

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem normalBundle_totalSpace_finrank (S : Set M) :
    Module.finrank ℝ ((Fin (maxSliceDim I S) → ℝ) ×
      (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) = (Module.finrank ℝ E - 1) + 1 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have h1 := maxSliceDim_le (I := I) S
  have h2 := Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  omega

theorem normalFlow_radius_core_data (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {S : Set M} (hconv : IsTotallyConvex g S)
    (hB : relBoundary I S = ∅) (hScomp : IsCompact S) (V : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (ϕ : Flow ℝ M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hIntegral : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∀ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
      (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) →
      Continuous (fun x => ‖(e.symm x).2‖) ∧
      (∀ T, IsCompact {x | ‖(e.symm x).2‖ ≤ T}) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ‖(e.symm x).2‖) {x | 0 < ‖(e.symm x).2‖} ∧
      ∀ x, ℓ < ‖(e.symm x).2‖ → mvfderiv (I := I) (fun y => ‖(e.symm y).2‖) x (V x) = 1 := by
  intro hS _ a _ _ _ e he
  let _ := embeddedSlice_isManifold hS
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let _ := normalBundle_isContMDiffRiemannianBundle g hEnorm hconv hB
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  have hray : ∀ (q : S) (v : normalBundleFiber g S q), ‖v‖ = 1 → ∀ t, ℓ < t →
      e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩) := by
    intro q v hv t ht
    have hg : g.inner q.1 v.1 v.1 = 1 := by
      rw [← normalBundleFiber_inner_eq hEnorm q v v, real_inner_self_eq_norm_sq, hv, one_pow]
    rw [he, he]
    have htpos : 0 < t := hℓ.trans_lt ht
    have hnorm : ∀ s : ℝ, 0 ≤ s → Real.sqrt (g.inner q.1 (s • v).1 (s • v).1) = s := by
      intro s hs
      change Real.sqrt (g.inner q.1 (s • v.1) (s • v.1)) = s
      rw [SmoothRiemannianMetric.metric_inner_smul_self, hg, mul_one, Real.sqrt_sq hs]
    simp only [normalFlowMap, hnorm t htpos.le, hnorm ℓ hℓ, le_refl, ite_true, not_le.mpr ht,
      ite_false]
    congr 2
    change (⟨q, (ℓ / t) • t • v⟩ : TotalSpace _ (normalBundleFiber (I := I) g S)) = ⟨q, ℓ • v⟩
    rw [smul_smul, div_mul_cancel₀ ℓ htpos.ne']
  have hsub : {x : M | 0 < ‖(e.symm x).2‖} ⊆ {x : M | (e.symm x).2 ≠ 0} :=
    fun x hx => norm_pos_iff.mp hx
  refine ⟨continuous_discCoreRadius e,
    isCompact_discCore e, (contMDiffOn_discCoreRadius_off_zero e).mono hsub, ?_⟩
  intro x hx
  refine mvfderiv_discCoreRadius_eq_one_of_ray e hℓ hray (fun y => V y) (fun y => ?_) hx
  have h := hIntegral y 0
  have hV : (V (ϕ 0 y) : E) = V y := by rw [Flow.map_zero_apply]
  rw [hV] at h
  exact h


omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem normalFlowMap_ray (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (S : Set M) (ϕ : Flow ℝ M) {ℓ t : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓt : ℓ < t) (q : S) (v : normalBundleFiber (I := I) g S q)
    (hv : g.inner q.1 v.1 v.1 = 1) :
    normalFlowMap (I := I) g hEnorm S ϕ ℓ ⟨q, t • v⟩ =
      ϕ (t - ℓ) (normalFlowMap (I := I) g hEnorm S ϕ ℓ ⟨q, ℓ • v⟩) := by
  have ht : 0 < t := hℓ.trans_lt hℓt
  have hnorm : ∀ s : ℝ, 0 ≤ s → Real.sqrt (g.inner q.1 (s • v).1 (s • v).1) = s := by
    intro s hs
    change Real.sqrt (g.inner q.1 (s • v.1) (s • v.1)) = s
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hv, mul_one, Real.sqrt_sq hs]
  simp only [normalFlowMap, hnorm t ht.le, hnorm ℓ hℓ, le_refl, ite_true, not_le.mpr hℓt,
    ite_false]
  congr 2
  change (⟨q, (ℓ / t) • t • v⟩ : TotalSpace _ (normalBundleFiber (I := I) g S)) = ⟨q, ℓ • v⟩
  rw [smul_smul, div_mul_cancel₀ ℓ ht.ne']

theorem exists_point_outward_normalFlow_diffeomorph [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, g.inner q (V q) (V q) ≤ 4) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2) ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
        let _ := embeddedSliceChartedSpace hS
        let a := normalBundlePrebundle g hEnorm hconv hB
        let _ := a.totalSpaceTopology
        let _ := a.toFiberBundle
        let _ := a.toVectorBundle
        ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) ≃ₘ⟮
              (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
          (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
          ∀ q : S, e ⟨q, 0⟩ = q.1 := by
  classical
  obtain ⟨S, hSne, hScomp, hconv, hB, -, r₀, hr₀, hd, hradial, hfields⟩ :=
    exists_soul_set_with_radial_outward_field g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let NB := TotalSpace FN (normalBundleFiber g S)
  obtain ⟨ε, hε, Φ, hsource, htarget, hΦ, _, hradius⟩ :=
    exists_normal_tube g hEnorm hsec hSne hScomp hconv hB
  let r := min r₀ ε
  have hr : 0 < r := lt_min hr₀ hε
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  obtain ⟨W₀, hW₀bound, hW₀rad, hW₀out⟩ := hfields r hr hrr₀
  obtain ⟨A₀, A₁, hA₀, hA₀₁, -, X, hXbound, -, hXout⟩ :=
    DifferentialGeometry.Geometry.Comparison.Soul.exists_smooth_outward_field_two_targets (I := I) g hEnorm hsec p hScomp
  set T : Set M := {q : M | r / 4 ≤ infDist q S ∧ infDist q S ≤ r / 2} with hTdef
  have hT : IsCompact T :=
    (isCompact_infDist_sublevel g hEnorm hScomp hSne (r / 2)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_infDist_pt S)).inter
        (isClosed_le (continuous_infDist_pt S) continuous_const)) (fun _ hq => hq.2)
  obtain ⟨RT, hRT⟩ := hT.isBounded.subset_closedBall p
  set R' : ℝ := max A₁ RT + 1 with hR'def
  have hA₁R' : A₁ < R' := by simp only [hR'def]; linarith [le_max_left A₁ RT]
  have hTR' : T ⊆ closedBall p R' := fun q hq =>
    _root_.Metric.closedBall_subset_closedBall (by simp only [hR'def]; linarith [le_max_right A₁ RT]) (hRT hq)
  have hdisj : Disjoint (closedBall p R') (ball p (R' + 1))ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr (closedBall_subset_ball (by linarith))
  obtain ⟨χ, hχzero, hχone, hχrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
      isClosed_closedBall isOpen_ball.isClosed_compl hdisj
  have hχ0 : ∀ q ∈ closedBall p R', χ q = 0 := fun q hq => hχzero.self_of_nhdsSet q hq
  have hχ1 : ∀ q ∉ ball p (R' + 1), χ q = 1 := fun q hq => hχone.self_of_nhdsSet q hq
  have hsmooth : ContMDiff I I.tangent ∞
      (T% fun q => (1 - χ q) • W₀ q + χ q • X q) :=
    ((contMDiff_const.sub χ.contMDiff).smul_section W₀.contMDiff).add_section
      (χ.contMDiff.smul_section X.contMDiff)
  let V : Cₛ^∞⟮I; E, TangentSpace I⟯ := ⟨fun q => (1 - χ q) • W₀ q + χ q • X q, hsmooth⟩
  have hVapply : ∀ q, V q = (1 - χ q) • W₀ q + χ q • X q := fun _ => rfl
  have hVW₀ : ∀ q, χ q = 0 → V q = W₀ q := by
    intro q hq
    rw [hVapply, hq, sub_zero, one_smul, zero_smul, add_zero]
  have hVX : ∀ q, χ q = 1 → V q = X q := by
    intro q hq
    rw [hVapply, hq, sub_self, zero_smul, one_smul, zero_add]
  have hVbound : ∀ q, g.inner q (V q) (V q) ≤ 4 := by
    intro q
    have h0 := (hχrange q).1
    have h1 : 0 ≤ 1 - χ q := sub_nonneg.mpr (hχrange q).2
    have hvar : g.inner q (V q) (V q) =
        (1 - χ q) * g.inner q (W₀ q) (W₀ q) + χ q * g.inner q (X q) (X q) -
          (1 - χ q) * χ q * g.inner q (W₀ q - X q) (W₀ q - X q) := by
      rw [hVapply]
      simp only [map_add, map_smul, add_apply, _root_.smul_apply, smul_eq_mul,
        map_sub, sub_apply, g.symm q (X q) (W₀ q)]
      ring
    have hpos := mul_nonneg (mul_nonneg h1 h0) (DifferentialGeometry.metric_inner_self_nonneg g q (W₀ q - X q))
    have hW := mul_le_mul_of_nonneg_left (hW₀bound q) h1
    have hX := mul_le_mul_of_nonneg_left (hXbound q).le h0
    nlinarith
  have hVout : ∀ q : M, r / 8 ≤ infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q (V q) u < 0 := by
    intro q hq u hu hend
    have hW := hW₀out q hq u hu hend
    by_cases hχq : χ q = 0
    · rw [hVW₀ q hχq]
      exact hW
    · have hfar : A₁ ≤ dist p q := by
        by_contra hlt
        push Not at hlt
        exact hχq (hχ0 q (by rw [mem_closedBall, dist_comm]; linarith))
      have hXu := hXout q hfar u (Or.inr ⟨hu, hend⟩)
      have hpos : 0 < χ q := lt_of_le_of_ne (hχrange q).1 (Ne.symm hχq)
      have h1 : 0 ≤ 1 - χ q := sub_nonneg.mpr (hχrange q).2
      rw [hVapply]
      simp only [map_add, map_smul, add_apply, _root_.smul_apply, smul_eq_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 hW.le]
  have hVpoint : ∀ q, R' + 1 ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
      g.inner q (V q) w ≤ -(1 / 4) := by
    intro q hq w hw
    rw [hVX q (hχ1 q (by rw [mem_ball, dist_comm]; linarith))]
    exact hXout q (by linarith) w (Or.inl hw)
  have hr8 : 0 < r / 8 := by positivity
  obtain ⟨ϕ, hϕsmooth, hIntegral, -⟩ := exists_complete_infDist_escape_flow g hEnorm hScomp hSne
    V 2 (by norm_num) (fun q => by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hVbound q)
    hr8 hVout
  let ℓ := 3 * r / 8
  let δ := r / 16
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδℓ : δ < ℓ := by dsimp only [δ, ℓ]; linarith
  have hℓδε : ℓ + δ < ε := by dsimp only [δ, ℓ]; linarith
  have hℓmem : ℓ ∈ Ioo (r / 4) (r / 2) := by
    dsimp only [ℓ]
    constructor <;> linarith
  have hdAnn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => infDist q S)
      {q | r / 4 < infDist q S ∧ infDist q S < r / 2} :=
    hd.mono (fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have hVAnn (q : M) (hqlo : r / 4 < infDist q S) (hqhi : infDist q S < r / 2) :
      V q = gradientFun g (fun x => infDist x S) q := by
    have hqT : q ∈ T := ⟨hqlo.le, hqhi.le⟩
    rw [hVW₀ q (hχ0 q (hTR' hqT))]
    exact hW₀rad.self_of_nhdsSet q hqT
  have houtℓ (q : M) (hq : ℓ ≤ infDist q S) (u : TangentSpace I q)
      (hu : g.inner q u u = 1)
      (hend : intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S) :
      g.inner q (V q) u < 0 :=
    hVout q (by dsimp only [ℓ] at hq; linarith) u hu hend
  obtain ⟨e, he, hezero⟩ := exists_normalFlow_diffeomorph g hEnorm hSne hScomp hconv hB
    hℓ hδ hδℓ hℓδε V V.contMDiff.continuous ϕ hϕsmooth hIntegral houtℓ
    Φ hsource htarget hΦ hradius (by
      intro z hzlo hzhi
      let R := Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
      have hRmem : R ∈ Ioo (r / 4) (r / 2) := by
        change ℓ - δ < R at hzlo
        change R < ℓ + δ at hzhi
        dsimp only [ℓ, δ] at hzlo hzhi
        constructor <;> linarith
      have hR : 0 < R := by linarith [hRmem.1]
      let v : normalSpace g S z.proj.1 := R⁻¹ • z.snd
      have hR2 : R ^ 2 = g.inner z.proj.1 z.snd.1 z.snd.1 :=
        Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z.proj.1 z.snd.1)
      have hv : g.inner z.proj.1 v.1 v.1 = 1 := by
        change g.inner z.proj.1 (R⁻¹ • z.snd.1) (R⁻¹ • z.snd.1) = 1
        rw [SmoothRiemannianMetric.metric_inner_smul_self, ← hR2]
        field_simp [hR.ne']
      have hcal : ∀ t ∈ Ioo (r / 4) (r / 2),
          infDist (intrinsicGeodesic g hEnorm z.proj.1 v.1 t) S = t := by
        intro t ht
        exact hradial z.proj v hv t (by linarith [ht.1]) (by linarith [ht.2])
      have hflow := flow_eq_intrinsicGeodesic_on_annulus g hEnorm hScomp hSne
        z.proj.1 v.1 hv (by positivity : 0 ≤ r / 4) hdAnn hcal V hVAnn ϕ hIntegral hℓmem hRmem
      have hparam (t : ℝ) : intrinsicGeodesic g hEnorm z.proj.1 v.1 t =
          normalExp g hEnorm S (⟨z.proj, (t / R) • z.snd⟩ : NB) := by
        rw [← expMapIntrinsic_smul_eq_intrinsicGeodesic]
        change expMapIntrinsic g hEnorm z.proj.1 (t • (R⁻¹ • z.snd.1)) =
          expMapIntrinsic g hEnorm z.proj.1 ((t / R) • z.snd.1)
        rw [smul_smul, div_eq_mul_inv]
      have hparamR : intrinsicGeodesic g hEnorm z.proj.1 v.1 R = normalExp g hEnorm S z := by
        simpa only [div_self hR.ne', one_smul] using hparam R
      change ϕ (R - ℓ) (normalExp g hEnorm S ⟨z.proj, (ℓ / R) • z.snd⟩) =
        normalExp g hEnorm S z
      rw [← hparam ℓ, ← hparamR]
      exact hflow)
  exact ⟨V, ϕ, ℓ, hℓ, R' + 1, by linarith, hVbound, hϕsmooth, hIntegral, hVpoint, e, he, hezero⟩

theorem exists_point_outward_normalFlow_radius [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, g.inner q (V q) (V q) ≤ 4) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2) ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        ∃ u : M → ℝ, Continuous u ∧ (∀ T, IsCompact {x | u x ≤ T}) ∧ (∀ x, 0 ≤ u x) ∧
          (∀ q ∈ S, u q = 0) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u {x | 0 < u x} ∧
          (∀ x, ℓ < u x → mvfderiv (I := I) u x (V x) = 1) ∧
          let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
          let _ := embeddedSliceChartedSpace hS
          let a := normalBundlePrebundle g hEnorm hconv hB
          let _ := a.totalSpaceTopology
          let _ := a.toFiberBundle
          let _ := a.toVectorBundle
          ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
              (normalBundleFiber g S) ≃ₘ⟮
                (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                  𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
            (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
            (∀ q : S, e ⟨q, 0⟩ = q.1) ∧ ∀ x, u x = ‖(e.symm x).2‖ := by
  obtain ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hVB, hϕ, hIntegral, hVdir, hdata⟩ :=
    exists_point_outward_normalFlow_diffeomorph g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hVB, hϕ, hIntegral, hVdir, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  obtain ⟨e, he, hezero⟩ := hdata
  obtain ⟨hcont, hcpt, hsmooth, hdu⟩ :=
    normalFlow_radius_core_data g hEnorm hconv hB hScomp V ϕ hℓ.le hIntegral e he
  refine ⟨fun x => ‖(e.symm x).2‖, hcont, hcpt, fun x => norm_nonneg _, ?_, hsmooth, hdu, ?_⟩
  · intro q hq
    change ‖(e.symm (⟨q, hq⟩ : S).1).2‖ = 0
    rw [← hezero ⟨q, hq⟩, e.symm_apply_apply]
    exact norm_zero
  · exact ⟨e, he, hezero, fun x => rfl⟩

theorem exists_point_outward_normalFlow_openCore [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
      (∀ q, g.inner q (V q) (V q) ≤ 4) ∧
      (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
        g.inner q (V q) w ≤ -(1 / 4)) ∧
      ∃ u : M → ℝ, Continuous u ∧ (∀ T, IsCompact {x | u x ≤ T}) ∧ (∀ x, 0 ≤ u x) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u {x | 0 < u x} ∧
        (∀ x, ℓ < u x → mvfderiv (I := I) u x (V x) = 1) ∧
        ∀ T : ℝ, 0 < T → ∃ Ψ : PartialDiffeomorph I I M M ∞,
          Ψ.source = interior {x | u x ≤ T} ∧ Ψ.target = univ := by
  obtain ⟨S, hconv, hB, -, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hVB, -, -, hVdir, u, hu, hucpt, hu0, -,
    hsmooth, hdu, hdata⟩ := exists_point_outward_normalFlow_radius g hEnorm hsec p
  refine ⟨V, ℓ, hℓ, A₂, hA₂, hVB, hVdir, u, hu, hucpt, hu0, hsmooth, hdu, fun T hT => ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let _ := normalBundle_isContMDiffRiemannianBundle g hEnorm hconv hB
  obtain ⟨e, -, -, hue⟩ := hdata
  obtain ⟨Ψ, hΨs, hΨt⟩ := exists_partialDiffeomorph_discCore_interior e hT
  have hset : {x | ‖(e.symm x).2‖ ≤ T} = {x | u x ≤ T} := by
    ext x
    simp only [mem_ofPred_eq, hue x]
  refine ⟨Ψ.trans e.toPartialDiffeomorph, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΨs, hset]
    exact inter_eq_left.mpr fun x _ => mem_univ _
  · apply eq_univ_of_forall
    intro y
    refine ⟨mem_univ y, ?_⟩
    change e.symm y ∈ Ψ.target
    rw [hΨt]
    exact mem_univ _

theorem exists_soul_normalFlow_map_data [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧ PathConnectedSpace S ∧
      maxSliceDim I S < Module.finrank ℝ E ∧
      (∀ q : M, q ∉ S → ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
        ∀ u : TangentSpace I q, g.inner q u u = 1 →
          intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q v u < 0) ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, g.inner q (V q) (V q) ≤ 4) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2) ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        (∀ q : M, ℓ / 3 ≤ infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
          intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q (V q) u < 0) ∧
        (∃ a b : ℝ, 0 < a ∧ a < ℓ ∧ ℓ < b ∧
          ∀ᶠ q in 𝓝ˢ {q : M | a ≤ infDist q S ∧ infDist q S ≤ b},
            V q = gradientFun g (fun x => infDist x S) q) ∧
        let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
        let _ := embeddedSliceChartedSpace hS
        let a := normalBundlePrebundle g hEnorm hconv hB
        let _ := a.totalSpaceTopology
        let _ := a.toFiberBundle
        let _ := a.toVectorBundle
        (∃ ε : ℝ, ℓ < ε ∧ ∃ Φ : PartialDiffeomorph
            ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
              𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) I
            (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
              (normalBundleFiber g S)) M ∞,
          Φ.source = {z | Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) < ε} ∧
          Φ.target = {q | infDist q S < ε} ∧
          (Φ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
              (normalBundleFiber g S) → M) = normalExp (I := I) g hEnorm S ∧
          ∀ z ∈ Φ.source, Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) = infDist (Φ z) S) ∧
        ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) ≃ₘ⟮
              (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
          (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
          (∀ s : S, e ⟨s, 0⟩ = s.1) ∧
          (∀ z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
              (normalBundleFiber g S),
            Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) ≤ ℓ →
              e z = normalExp (I := I) g hEnorm S z) ∧
          ∀ (s : S) (v : normalBundleFiber (I := I) g S s), g.inner s.1 v.1 v.1 = 1 →
            ∀ t : ℝ, ℓ < t → e ⟨s, t • v⟩ = ϕ (t - ℓ) (e ⟨s, ℓ • v⟩) := by
  classical
  obtain ⟨S, hSne, hScomp, hconv, hB, hdim, r₀, hr₀, hd, hradial, hfields⟩ :=
    exists_soul_set_with_radial_outward_field g hEnorm hsec p
  have hstrict := exists_unit_strict_outward_of_fields g hEnorm hSne hScomp hr₀
    (fun r hr hrr₀ => by
      obtain ⟨W, -, -, hW⟩ := hfields r hr hrr₀
      exact ⟨fun x => W x, hW⟩)
  refine ⟨S, hconv, hB, hSne, hScomp, IsTotallyConvex.pathConnectedSpace g hEnorm hconv hSne,
    hdim, hstrict, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let NB := TotalSpace FN (normalBundleFiber g S)
  obtain ⟨ε, hε, Φ, hsource, htarget, hΦ, -, hradius⟩ :=
    exists_normal_tube g hEnorm hsec hSne hScomp hconv hB
  let r := min r₀ ε
  have hr : 0 < r := lt_min hr₀ hε
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  obtain ⟨W₀, hW₀bound, hW₀rad, hW₀out⟩ := hfields r hr hrr₀
  obtain ⟨A₀, A₁, hA₀, hA₀₁, -, X, hXbound, -, hXout⟩ :=
    Comparison.Soul.exists_smooth_outward_field_two_targets (I := I) g hEnorm hsec p hScomp
  set T : Set M := {q : M | r / 4 ≤ infDist q S ∧ infDist q S ≤ r / 2} with hTdef
  have hT : IsCompact T :=
    (isCompact_infDist_sublevel g hEnorm hScomp hSne (r / 2)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_infDist_pt S)).inter
        (isClosed_le (continuous_infDist_pt S) continuous_const)) (fun _ hq => hq.2)
  obtain ⟨RT, hRT⟩ := hT.isBounded.subset_closedBall p
  set R' : ℝ := max A₁ RT + 1 with hR'def
  have hA₁R' : A₁ < R' := by simp only [hR'def]; linarith [le_max_left A₁ RT]
  have hTR' : T ⊆ closedBall p R' := fun q hq =>
    _root_.Metric.closedBall_subset_closedBall (by simp only [hR'def]; linarith [le_max_right A₁ RT]) (hRT hq)
  have hdisj : Disjoint (closedBall p R') (ball p (R' + 1))ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr (closedBall_subset_ball (by linarith))
  obtain ⟨χ, hχzero, hχone, hχrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
      isClosed_closedBall isOpen_ball.isClosed_compl hdisj
  have hχ0 : ∀ q ∈ closedBall p R', χ q = 0 := fun q hq => hχzero.self_of_nhdsSet q hq
  have hχ1 : ∀ q ∉ ball p (R' + 1), χ q = 1 := fun q hq => hχone.self_of_nhdsSet q hq
  have hsmooth : ContMDiff I I.tangent ∞
      (T% fun q => (1 - χ q) • W₀ q + χ q • X q) :=
    ((contMDiff_const.sub χ.contMDiff).smul_section W₀.contMDiff).add_section
      (χ.contMDiff.smul_section X.contMDiff)
  let V : Cₛ^∞⟮I; E, TangentSpace I⟯ := ⟨fun q => (1 - χ q) • W₀ q + χ q • X q, hsmooth⟩
  have hVapply : ∀ q, V q = (1 - χ q) • W₀ q + χ q • X q := fun _ => rfl
  have hVW₀ : ∀ q, χ q = 0 → V q = W₀ q := by
    intro q hq
    rw [hVapply, hq, sub_zero, one_smul, zero_smul, add_zero]
  have hVX : ∀ q, χ q = 1 → V q = X q := by
    intro q hq
    rw [hVapply, hq, sub_self, zero_smul, one_smul, zero_add]
  have hVbound : ∀ q, g.inner q (V q) (V q) ≤ 4 := by
    intro q
    have h0 := (hχrange q).1
    have h1 : 0 ≤ 1 - χ q := sub_nonneg.mpr (hχrange q).2
    have hvar : g.inner q (V q) (V q) =
        (1 - χ q) * g.inner q (W₀ q) (W₀ q) + χ q * g.inner q (X q) (X q) -
          (1 - χ q) * χ q * g.inner q (W₀ q - X q) (W₀ q - X q) := by
      rw [hVapply]
      simp only [map_add, map_smul, add_apply, _root_.smul_apply, smul_eq_mul,
        map_sub, sub_apply, g.symm q (X q) (W₀ q)]
      ring
    have hpos := mul_nonneg (mul_nonneg h1 h0) (DifferentialGeometry.metric_inner_self_nonneg g q (W₀ q - X q))
    have hW := mul_le_mul_of_nonneg_left (hW₀bound q) h1
    have hX := mul_le_mul_of_nonneg_left (hXbound q).le h0
    nlinarith
  have hVout : ∀ q : M, r / 8 ≤ infDist q S → ∀ u : TangentSpace I q, g.inner q u u = 1 →
      intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q (V q) u < 0 := by
    intro q hq u hu hend
    have hW := hW₀out q hq u hu hend
    by_cases hχq : χ q = 0
    · rw [hVW₀ q hχq]
      exact hW
    · have hfar : A₁ ≤ dist p q := by
        by_contra hlt
        push Not at hlt
        exact hχq (hχ0 q (by rw [mem_closedBall, dist_comm]; linarith))
      have hXu := hXout q hfar u (Or.inr ⟨hu, hend⟩)
      have hpos : 0 < χ q := lt_of_le_of_ne (hχrange q).1 (Ne.symm hχq)
      have h1 : 0 ≤ 1 - χ q := sub_nonneg.mpr (hχrange q).2
      rw [hVapply]
      simp only [map_add, map_smul, add_apply, _root_.smul_apply, smul_eq_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 hW.le]
  have hVpoint : ∀ q, R' + 1 ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p q,
      g.inner q (V q) w ≤ -(1 / 4) := by
    intro q hq w hw
    rw [hVX q (hχ1 q (by rw [mem_ball, dist_comm]; linarith))]
    exact hXout q (by linarith) w (Or.inl hw)
  have hVgrad : ∀ᶠ q in 𝓝ˢ T, V q = gradientFun g (fun x => infDist x S) q := by
    have hχT : ∀ᶠ q in 𝓝ˢ T, χ q = 0 := hχzero.filter_mono (nhdsSet_mono hTR')
    filter_upwards [hχT, hW₀rad] with q hq hqrad
    rw [hVW₀ q hq]
    exact hqrad
  have hr8 : 0 < r / 8 := by positivity
  obtain ⟨ϕ, hϕsmooth, hIntegral, -⟩ := exists_complete_infDist_escape_flow g hEnorm hScomp hSne
    V 2 (by norm_num) (fun q => by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hVbound q)
    hr8 hVout
  let ℓ := 3 * r / 8
  let δ := r / 16
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδℓ : δ < ℓ := by dsimp only [δ, ℓ]; linarith
  have hℓδε : ℓ + δ < ε := by dsimp only [δ, ℓ]; linarith
  have hℓmem : ℓ ∈ Ioo (r / 4) (r / 2) := by
    dsimp only [ℓ]
    constructor <;> linarith
  have hdAnn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => infDist q S)
      {q | r / 4 < infDist q S ∧ infDist q S < r / 2} :=
    hd.mono (fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have hVAnn (q : M) (hqlo : r / 4 < infDist q S) (hqhi : infDist q S < r / 2) :
      V q = gradientFun g (fun x => infDist x S) q := by
    have hqT : q ∈ T := ⟨hqlo.le, hqhi.le⟩
    rw [hVW₀ q (hχ0 q (hTR' hqT))]
    exact hW₀rad.self_of_nhdsSet q hqT
  have houtℓ (q : M) (hq : ℓ ≤ infDist q S) (u : TangentSpace I q)
      (hu : g.inner q u u = 1)
      (hend : intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S) :
      g.inner q (V q) u < 0 :=
    hVout q (by dsimp only [ℓ] at hq; linarith) u hu hend
  obtain ⟨e, he, hezero⟩ := exists_normalFlow_diffeomorph g hEnorm hSne hScomp hconv hB
    hℓ hδ hδℓ hℓδε V V.contMDiff.continuous ϕ hϕsmooth hIntegral houtℓ
    Φ hsource htarget hΦ hradius (by
      intro z hzlo hzhi
      let R := Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
      have hRmem : R ∈ Ioo (r / 4) (r / 2) := by
        change ℓ - δ < R at hzlo
        change R < ℓ + δ at hzhi
        dsimp only [ℓ, δ] at hzlo hzhi
        constructor <;> linarith
      have hR : 0 < R := by linarith [hRmem.1]
      let v : normalSpace g S z.proj.1 := R⁻¹ • z.snd
      have hR2 : R ^ 2 = g.inner z.proj.1 z.snd.1 z.snd.1 :=
        Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z.proj.1 z.snd.1)
      have hv : g.inner z.proj.1 v.1 v.1 = 1 := by
        change g.inner z.proj.1 (R⁻¹ • z.snd.1) (R⁻¹ • z.snd.1) = 1
        rw [SmoothRiemannianMetric.metric_inner_smul_self, ← hR2]
        field_simp [hR.ne']
      have hcal : ∀ t ∈ Ioo (r / 4) (r / 2),
          infDist (intrinsicGeodesic g hEnorm z.proj.1 v.1 t) S = t := by
        intro t ht
        exact hradial z.proj v hv t (by linarith [ht.1]) (by linarith [ht.2])
      have hflow := flow_eq_intrinsicGeodesic_on_annulus g hEnorm hScomp hSne
        z.proj.1 v.1 hv (by positivity : 0 ≤ r / 4) hdAnn hcal V hVAnn ϕ hIntegral hℓmem hRmem
      have hparam (t : ℝ) : intrinsicGeodesic g hEnorm z.proj.1 v.1 t =
          normalExp g hEnorm S (⟨z.proj, (t / R) • z.snd⟩ : NB) := by
        rw [← expMapIntrinsic_smul_eq_intrinsicGeodesic]
        change expMapIntrinsic g hEnorm z.proj.1 (t • (R⁻¹ • z.snd.1)) =
          expMapIntrinsic g hEnorm z.proj.1 ((t / R) • z.snd.1)
        rw [smul_smul, div_eq_mul_inv]
      have hparamR : intrinsicGeodesic g hEnorm z.proj.1 v.1 R = normalExp g hEnorm S z := by
        simpa only [div_self hR.ne', one_smul] using hparam R
      change ϕ (R - ℓ) (normalExp g hEnorm S ⟨z.proj, (ℓ / R) • z.snd⟩) =
        normalExp g hEnorm S z
      rw [← hparam ℓ, ← hparamR]
      exact hflow)
  refine ⟨V, ϕ, ℓ, hℓ, R' + 1, by linarith, hVbound, hϕsmooth, hIntegral, hVpoint,
    fun q hq => hVout q (by dsimp only [ℓ] at hq; linarith), ⟨r / 4, r / 2, by positivity,
      hℓmem.1, hℓmem.2, hVgrad⟩, ⟨ε, by linarith, Φ, hsource, htarget, hΦ, hradius⟩,
    e, he, hezero, ?_, ?_⟩
  · intro z hz
    rw [he z]
    simp only [normalFlowMap, hz, ite_true]
  · intro s v hv t ht
    rw [he, he]
    exact normalFlowMap_ray g hEnorm S ϕ hℓ.le ht s v hv

end DifferentialGeometry.Geometry.Comparison.Soul
