module

public import DifferentialGeometry.Geometry.Metric.BallComparison
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreInterior
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.PointDistanceCoreApplications
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.PointDistanceCoreBinding
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Manifold

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]
  {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]
  {Vb : B → Type*} [TopologicalSpace (TotalSpace F Vb)]
  [∀ b, NormedAddCommGroup (Vb b)] [∀ b, InnerProductSpace ℝ (Vb b)]
  [FiberBundle F Vb] [VectorBundle ℝ F Vb] [IsContMDiffRiemannianBundle IB ∞ F Vb]

theorem eventually_open_ball_bundle_type {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {ζ : N → ℝ} {εN : ℝ≥0} (hεN : (εN : ℝ) ≤ 1 / 64)
    (hclose : ∀ x, |ζ x - dist (n : N) x| < 1 / 80)
    (hlip : LipschitzWith εN (fun x => ζ x - dist (n : N) x))
    {Wζ : Set N} (hWζ : IsOpen Wζ)
    (hcollarW : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → x ∈ Wζ)
    (hζW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ Wζ)
    (V : (x : N) → TangentSpace I x)
    (hVB : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → g.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 →
      ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hNorm (n : N) x, g.inner x (V x) w ≤ -(1 / 4))
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F Vb) N ∞) {c : ℝ} (hc : 0 < c)
    {u : N → ℝ} (hue : ∀ x, u x = c * ‖(e.symm x).2‖)
    {T₀ : ℝ} (hT₀pos : 0 < T₀) (hT₀ : {x | u x ≤ T₀} ⊆ Metric.ball (n : N) (1 / 2))
    {Wu : Set N} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x))
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 32)
    (η : ∀ i, M i → ℝ) (eη : ℕ → ℝ)
    (hη : ∀ᶠ i in atTop, eη i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < eη i) ∧
      LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
      ∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
            (gradientFun (I := I) (gSeq i) (η i) x)) :
    ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph I (IB.prod 𝓘(ℝ, F)) (M i) (TotalSpace F Vb) ∞,
        Ψ.source = Metric.ball (j i n) ρ ∧ Ψ.target = univ := by
  have hrad := continuous_discCoreRadius e
  have hu : Continuous u := (continuous_const.mul hrad).congr fun x => (hue x).symm
  have hucpt : ∀ T, IsCompact {x | u x ≤ T} := by
    intro T
    have hset : {x | u x ≤ T} = {x | ‖(e.symm x).2‖ ≤ T / c} := by
      ext x
      change u x ≤ T ↔ ‖(e.symm x).2‖ ≤ T / c
      rw [hue, le_div_iff₀ hc, mul_comm]
    rw [hset]
    exact isCompact_discCore e (T / c)
  have hsub : {x : N | 0 < u x} ⊆ {x : N | (e.symm x).2 ≠ 0} := by
    intro x hx
    have hx' : 0 < c * ‖(e.symm x).2‖ := by rw [← hue]; exact hx
    exact norm_pos_iff.mp (pos_of_mul_pos_right hx' hc.le)
  have hupos : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u {x | 0 < u x} := by
    have h := ((contDiff_const (c := c)).mul contDiff_id).contMDiff.comp_contMDiffOn
      ((contMDiffOn_discCoreRadius_off_zero e).mono hsub)
    exact h.congr fun x _ => (hue x).trans (by rfl)
  have hWu' : IsOpen (Wu ∩ {x | 0 < u x}) := hWu.inter (isOpen_lt continuous_const hu)
  have hWuT' : {x | T₀ ≤ u x} ⊆ Wu ∩ {x | 0 < u x} := fun x hx =>
    ⟨hWuT hx, lt_of_lt_of_le hT₀pos hx⟩
  obtain ⟨_, -, -, hM⟩ := eventually_core_isotopies_of_point_distance_core g hNorm U n hbuffer hSeq
    gSeq hSeqNorm j hj hmetric hconv hεN hclose hlip hWζ hcollarW hζW V hVB hVdir hu hucpt hT₀ hWu'
    hWuT' (hupos.mono inter_subset_right) (hVW.mono inter_subset_left) huV hε η eη hη
  obtain ⟨-, -, hD2, -, -, T₁, hT₁, hiso⟩ := point_distance_core_isotopy_discCore g hNorm (n : N)
    hεN hclose hlip hWζ hcollarW hζW V hVB hVdir e hc hue hT₀pos hT₀ hWu hWuT hVW huV
  obtain ⟨-, -, -, -, -, -, ed, -, hDdisc⟩ :=
    hiso ((T₀ + T₁) / 2) ⟨by linarith only [hT₁], by linarith only [hT₁]⟩
  obtain ⟨Ψb, hΨbs, hΨbt⟩ :=
    exists_partialDiffeomorph_discCore_interior ed (T := (T₀ + T₁) / 2 / c)
      (div_pos (by linarith only [hT₀pos, hT₁]) hc)
  rw [← hDdisc] at hΨbs
  have hDU : {x | ζ x ≤ 1} ⊆ U := fun x hx =>
    hbuffer (_root_.Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 10)
      (Metric.ball_subset_closedBall (hD2 hx)))
  filter_upwards [hM, hη] with i hi hηi ρ hρ
  obtain ⟨heη, hclη, hlipη, Wi, hWi, hCWi, hηWi, hgradη⟩ := hηi
  obtain ⟨Hs, -, hHs⟩ := hi ρ hρ
  obtain ⟨J, hJs, hJt, -⟩ := DifferentialGeometry.Geometry.Metric.exists_open_distance_ball_diffeomorph hdim (gSeq i) (hSeqNorm i)
    (by linarith only [hε] : (ε : ℝ) < 1 / 4) heη hclη hlipη hWi hCWi hηWi hgradη hρ
  let ι := openSubtypePartialDiffeomorph I U ⟨n⟩
  let Φ := ι.symm.trans (j i)
  have hDΦ : {x | ζ x ≤ 1} ⊆ Φ.source := by
    intro x hx
    rw [PartialDiffeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [PartialDiffeomorph.symm_source, openSubtypePartialDiffeomorph_target]
      exact hDU hx
    · rw [mem_preimage, hj i]
      exact mem_univ _
  have hΦD : Φ '' {x | ζ x ≤ 1} = (j i : U → M i) '' (Subtype.val ⁻¹' {x | ζ x ≤ 1}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hDU hx⟩, hx, ?_⟩
      change j i ⟨x, hDU hx⟩ = j i (ι.symm x)
      rw [openSubtypePartialDiffeomorph_symm_apply I U ⟨n⟩ (hDU hx)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.1, hx, ?_⟩
      change j i (ι.symm x.1) = j i x
      rw [openSubtypePartialDiffeomorph_symm_apply I U ⟨n⟩ x.2]
  obtain ⟨Ψa, hΨas, hΨat, -⟩ := Topology.Manifold.exists_partialDiffeomorph_interior_of_core_isotopies Φ hDΦ
    (Hs 1) (by rw [hΦD]; exact hHs) J hJs hJt (Diffeomorph.refl I N ∞)
    (by rw [Diffeomorph.coe_refl, image_id])
  refine ⟨Ψa.symm.trans Ψb, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_source, hΨat]
    refine inter_eq_left.mpr fun y hy => ?_
    have hy' : y ∈ Ψa.target := by rw [hΨat]; exact hy
    change Ψa.symm y ∈ Ψb.source
    rw [hΨbs, ← hΨas]
    exact Ψa.toPartialEquiv.map_target hy'
  · apply eq_univ_of_forall
    intro w
    have hw : w ∈ Ψb.target := by rw [hΨbt]; exact mem_univ w
    refine ⟨hw, ?_⟩
    change Ψb.symm w ∈ Ψa.symm.target
    rw [PartialDiffeomorph.symm_target, hΨas, ← hΨbs]
    exact Ψb.toPartialEquiv.map_target hw

section

open DifferentialGeometry.Geometry.Comparison.Soul

variable [ConnectedSpace N] [T2Space (TangentBundle I N)]

theorem eventually_open_ball_soul_normal_type {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {ζ : N → ℝ} {εN : ℝ≥0} (hεN : (εN : ℝ) ≤ 1 / 64)
    (hclose : ∀ x, |ζ x - dist (n : N) x| < 1 / 80)
    (hlip : LipschitzWith εN (fun x => ζ x - dist (n : N) x))
    {Wζ : Set N} (hWζ : IsOpen Wζ)
    (hcollarW : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → x ∈ Wζ)
    (hζW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ Wζ)
    {S : Set N} (hconvS : SoulConvexCore.IsTotallyConvex g S) (hB : Comparison.relBoundary I S = ∅) (hScomp : IsCompact S)
    (V : Cₛ^∞⟮I; E, TangentSpace I⟯) (ϕ : Flow ℝ N) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hIntegral : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    (hVB : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → g.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 →
      ∀ w ∈ inwardMinimizingDirections (I := I) g hNorm (n : N) x, g.inner x (V x) w ≤ -(1 / 4))
    {T₀ : ℝ} (hℓT₀ : ℓ < T₀)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 32)
    (η : ∀ i, M i → ℝ) (eη : ℕ → ℝ)
    (hη : ∀ᶠ i in atTop, eη i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < eη i) ∧
      LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
      ∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
            (gradientFun (I := I) (gSeq i) (η i) x)) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hNorm hconvS hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hNorm hconvS hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∀ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ N,
      (∀ z, e z = normalFlowMap (I := I) g hNorm S ϕ ℓ z) →
      {x | ‖(e.symm x).2‖ ≤ T₀} ⊆ Metric.ball (n : N) (1 / 2) →
      ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
        ∃ Ψ : PartialDiffeomorph I ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) (M i)
            (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
              (normalBundleFiber g S)) ∞,
          Ψ.source = Metric.ball (j i n) ρ ∧ Ψ.target = univ := by
  intro hS _ a _ _ _ e he hT₀
  let _ := normalBundle_isContMDiffRiemannianBundle g hNorm hconvS hB
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  obtain ⟨-, -, -, hdu⟩ :=
    normalFlow_radius_core_data g hNorm hconvS hB hScomp V ϕ hℓ hIntegral e he
  exact eventually_open_ball_bundle_type hdim g hNorm U n hbuffer hSeq gSeq hSeqNorm j hj hmetric
    hconv hεN hclose hlip hWζ hcollarW hζW (fun x => V x) hVB hVdir e one_pos
    (u := fun x => ‖(e.symm x).2‖) (fun x => (one_mul _).symm) (hℓ.trans_lt hℓT₀) hT₀
    isOpen_univ (subset_univ _) V.contMDiff.contMDiffOn
    (fun x hx => by rw [hdu x (lt_of_lt_of_le hℓT₀ hx)]; exact one_pos) hε η eη hη

end

end DifferentialGeometry.Geometry.Collapse
