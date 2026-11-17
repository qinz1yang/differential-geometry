module

public import DifferentialGeometry.Geometry.Bundle.Section
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowGluing
public import DifferentialGeometry.Geometry.Manifold.IntegralCurve.Flow
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Topology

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

open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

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

end DifferentialGeometry.Geometry.Topology
