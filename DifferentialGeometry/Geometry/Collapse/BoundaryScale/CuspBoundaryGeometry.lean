module

public import DifferentialGeometry.Analysis.Calculus.Inverse.HalfSpaceLocalOnto
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductUpperDistance
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp
public import DifferentialGeometry.Geometry.Measure.CuspAngleDensity
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCuspAngleComparison

open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Parametric DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Collapse

local notation "E₂" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

universe u

def cuspAngleParam (v : E₃) : CuspHalfSpace :=
  (Measure.torusAngleParam (cuspCoordEquiv v).1, halfSpaceOneLift (v 2))

theorem cuspAngleParam_height (v : E₃) : (cuspAngleParam v).2.val 0 = max (v 2) 0 := rfl

theorem contMDiffOn_cuspAngleParam :
    ContMDiffOn 𝓘(ℝ, E₃) halfCollarModel ∞ cuspAngleParam {v | 0 ≤ v 2} := by
  have h1 : ContMDiff 𝓘(ℝ, E₃) torusModel ∞ (fun v : E₃ => Measure.torusAngleParam (cuspCoordEquiv v).1) :=
    Measure.contMDiff_torusAngleParam.comp
      ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap).contDiff.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ, ℝ) ∞ (fun v : E₃ => v 2) :=
    (by fun_prop : ContDiff ℝ ∞ (fun v : E₃ => v 2)).contMDiff
  exact h1.contMDiffOn.prodMk (contMDiffOn_halfSpaceOneLift.comp h2.contMDiffOn fun v hv => hv)

theorem hasMFDerivAt_cuspAngleParam {v : E₃} (hv : 0 < v 2) :
    HasMFDerivAt 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v
      (((mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam (cuspCoordEquiv v).1).comp
          ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))).comp
          (EuclideanSpace.proj (2 : Fin 3)))) := by
  have hL1 : HasMFDerivAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₂) (fun v : E₃ => (cuspCoordEquiv v).1) v
      ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap) :=
    ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap).hasFDerivAt.hasMFDerivAt
  have hφ : HasMFDerivAt 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam (cuspCoordEquiv v).1
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam (cuspCoordEquiv v).1) :=
    (Measure.contMDiff_torusAngleParam.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL2 : HasMFDerivAt 𝓘(ℝ, E₃) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (2 : Fin 3) : E₃ → ℝ) v
      (EuclideanSpace.proj (2 : Fin 3)) :=
    HasFDerivAt.hasMFDerivAt (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (2 : Fin 3) : E₃ →L[ℝ] ℝ))
  have hL3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift (v 2)
      (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))) := by
    refine (hasMFDerivAt_halfSpaceOneLift hv).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
      (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
    ext i
    fin_cases i
    rfl
  exact (hφ.comp v hL1).prodMk (hL3.comp v hL2)

theorem mfderiv_cuspAngleParam_fst {v : E₃} (hv : 0 < v 2) (x : E₃) :
    (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x).1 =
      mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam (cuspCoordEquiv v).1 (cuspCoordEquiv x).1 := by
  rw [(hasMFDerivAt_cuspAngleParam hv).mfderiv]
  rfl

theorem mfderiv_cuspAngleParam_snd {v : E₃} (hv : 0 < v 2) (x : E₃) :
    (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x).2 0 = x 2 := by
  rw [(hasMFDerivAt_cuspAngleParam hv).mfderiv]
  change (x 2 • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))).ofLp 0 = x 2
  simp

theorem metric_inner_mfderiv_cuspAngleParam (Hc : HyperbolicCusp) {v : E₃} (hv : 0 < v 2)
    (x y : E₃) :
    Hc.metric.inner (cuspAngleParam v) (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x)
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v y) =
      cuspModelForm Hc.torusMetric (cuspCoordEquiv v).1 (v 2) (cuspCoordEquiv x)
        (cuspCoordEquiv y) := by
  rw [Hc.metric_formula, cuspModelForm_apply, mfderiv_cuspAngleParam_fst hv,
    mfderiv_cuspAngleParam_fst hv, mfderiv_cuspAngleParam_snd hv, mfderiv_cuspAngleParam_snd hv,
    cuspAngleParam_height, max_eq_left hv.le, cuspCoordEquiv_apply_snd, cuspCoordEquiv_apply_snd]
  rw [add_comm]
  rfl

theorem finrank_euclideanSpace_three_div_two :
    (Module.finrank ℝ E₃ : ℝ) / 2 = 3 / 2 := by
  simp

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.mdifferentiableAt_toFun (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) : MDifferentiableAt halfCollarModel W.model e.toFun p :=
  (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)

theorem cuspAngleParam_mem_cuspDomain {v : E₃} (hv : v 2 < cuspDepth) :
    cuspAngleParam v ∈ cuspDomain := by
  change max (v 2) 0 < cuspDepth
  exact max_lt hv (by norm_num [cuspDepth])

theorem CuspEmbedding.paramDensity_cuspAngle_bounds (e : CuspEmbedding W g K δ X) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) {v : E₃} (hv0 : 0 < v 2) (hv : v 2 < cuspDepth) :
    (1 - δ) ^ ((3 : ℝ) / 2) * (cuspAngleConstant * (Real.exp (-v 2) *
        paramDensity e.cusp.torusMetric Measure.torusAngleParam (cuspCoordEquiv v).1)) ≤
        paramDensity g (e.toFun ∘ cuspAngleParam) v ∧
      paramDensity g (e.toFun ∘ cuspAngleParam) v ≤ (1 + δ) ^ ((3 : ℝ) / 2) *
        (cuspAngleConstant * (Real.exp (-v 2) *
          paramDensity e.cusp.torusMetric Measure.torusAngleParam (cuspCoordEquiv v).1)) := by
  set gT := e.cusp.torusMetric
  set u := (cuspCoordEquiv v).1
  set B : LinearMap.BilinForm ℝ E₃ :=
    (cuspModelForm gT u (v 2)).compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap
    with hB
  have hBapp : ∀ x y : E₃, B x y = cuspModelForm gT u (v 2) (cuspCoordEquiv x) (cuspCoordEquiv y) :=
    fun x y => rfl
  have hsqrt : Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E₃) B).det =
      cuspAngleConstant * (Real.exp (-v 2) * paramDensity gT Measure.torusAngleParam u) :=
    sqrt_det_toMatrix_cuspModelForm_comp gT u (v 2)
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hBapp, hBapp, cuspModelForm_apply, cuspModelForm_apply, gT.symm]
    ring
  have hpos : ∀ x, 0 ≤ B x x := by
    intro x
    rw [hBapp, cuspModelForm_apply]
    have := metric_inner_self_nonneg gT (Measure.torusAngleParam u)
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u (cuspCoordEquiv x).1)
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le this) (mul_self_nonneg _)
  have hp := cuspAngleParam_mem_cuspDomain hv
  have hparam : MDifferentiableAt 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v :=
    (hasMFDerivAt_cuspAngleParam hv0).mdifferentiableAt
  have hchain : ∀ x : E₃, mfderiv 𝓘(ℝ, E₃) W.model (e.toFun ∘ cuspAngleParam) v x =
      mfderiv halfCollarModel W.model e.toFun (cuspAngleParam v)
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x) := by
    intro x
    rw [mfderiv_comp v (e.mdifferentiableAt_toFun hp) hparam]
    rfl
  let D : E₃ →L[ℝ] TangentSpace W.model (e.toFun (cuspAngleParam v)) :=
    mfderiv 𝓘(ℝ, E₃) W.model (e.toFun ∘ cuspAngleParam) v
  let Bpull : LinearMap.BilinForm ℝ E₃ :=
    ((g.inner (e.toFun (cuspAngleParam v))).toBilinForm).comp D.toLinearMap D.toLinearMap
  have hBpull : ∀ x y : E₃, Bpull x y = g.inner (e.toFun (cuspAngleParam v))
      (mfderiv 𝓘(ℝ, E₃) W.model (e.toFun ∘ cuspAngleParam) v x)
      (mfderiv 𝓘(ℝ, E₃) W.model (e.toFun ∘ cuspAngleParam) v y) := by
    intro x y
    dsimp [Bpull, D]
    rfl
  have hmain : ∀ x : E₃, (1 - δ) * B x x ≤ Bpull x x ∧ Bpull x x ≤ (1 + δ) * B x x := by
    intro x
    refine DifferentialGeometry.Analysis.smul_le_of_abs_sub_le_of_nonneg
      (H := B) (B := Bpull) hpos ?_ x
    intro y z
    have h := e.abs_pullback_inner_sub_le hp
      (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v y)
      (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v z)
    rw [← hchain y, ← hchain z] at h
    simpa only [hBpull y z, hBpull y y, hBpull z z,
      metric_inner_mfderiv_cuspAngleParam e.cusp hv0 y z,
      metric_inner_mfderiv_cuspAngleParam e.cusp hv0 y y,
      metric_inner_mfderiv_cuspAngleParam e.cusp hv0 z z,
      hBapp y z, hBapp y y, hBapp z z] using h
  constructor
  · have h := rpow_mul_sqrt_det_le_paramDensity g (e.toFun ∘ cuspAngleParam) v hsymm hpos
      (sub_nonneg.mpr hδ.le) (fun x => (hmain x).1)
    rwa [finrank_euclideanSpace_three_div_two, hsqrt] at h
  · have h := paramDensity_le_rpow_mul_sqrt_det g (e.toFun ∘ cuspAngleParam) v hsymm
      (by linarith : (0 : ℝ) ≤ 1 + δ) (fun x => (hmain x).2)
    rwa [finrank_euclideanSpace_three_div_two, hsqrt] at h

end DifferentialGeometry.Geometry.Collapse

end MoveCuspAngleComparison

section MoveCuspBoundaryOpenness

open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem BoundaryScale.range_model_eq_of_isBoundaryPoint (W : CompactCarrier.{u}) {y : W.Carrier}
    (hy : W.model.IsBoundaryPoint y) :
    range W.model = {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} := by
  obtain ⟨k⟩ := W
  cases k with
  | closed =>
    exfalso
    rw [ModelWithCorners.isBoundaryPoint_iff] at hy
    change _ ∈ frontier (range (𝓡 3)) at hy
    rw [ModelWithCorners.range_eq_univ, frontier_univ] at hy
    exact hy
  | withBoundary => exact range_modelWithCornersEuclideanHalfSpace 3

theorem CuspEmbedding.image_mem_nhds_of_height_zero {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {S : Set CuspHalfSpace} (hS : IsOpen S) (hSd : S ⊆ cuspDomain)
    {p : CuspHalfSpace} (hpS : p ∈ S) (hz : p.2.val 0 = 0) :
    e.toFun '' S ∈ 𝓝 (e.toFun p) := by
  have hp : p ∈ cuspDomain := hSd hpS
  have hby : W.model.IsBoundaryPoint (e.toFun p) := (e.boundary_preimage hp).mpr hz
  have hrangeT := BoundaryScale.range_model_eq_of_isBoundaryPoint W hby
  set φ := extChartAt halfCollarModel p with hφ
  set ψ := extChartAt W.model (e.toFun p) with hψ
  set F : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 3) := ψ ∘ e.toFun ∘ φ.symm with hF
  have hcont : ContinuousOn e.toFun cuspDomain := e.contMDiffOn.continuousOn
  have hD : IsOpen (S ∩ e.toFun ⁻¹' ψ.source) :=
    (hcont.mono hSd).isOpen_inter_preimage hS (isOpen_extChartAt_source (e.toFun p))
  have hpD : p ∈ S ∩ e.toFun ⁻¹' ψ.source := ⟨hpS, mem_extChartAt_source (e.toFun p)⟩
  have hR : φ.target ∩ φ.symm ⁻¹' (S ∩ e.toFun ⁻¹' ψ.source) ∈
      𝓝[range halfCollarModel] (φ p) :=
    inter_mem (extChartAt_target_mem_nhdsWithin p)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hD.mem_nhds hpD)))
  obtain ⟨O, hO, hpO, hOR⟩ := mem_nhdsWithin.mp hR
  let ℓ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  let n : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) :=
    ((0, 0), EuclideanSpace.single 0 1)
  let μ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hn : ℓ n = 1 := by simp [ℓ, n]
  have hμ : μ ≠ 0 := by
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    simp [μ] at this
  have hrangeS : range halfCollarModel = {x | 0 ≤ ℓ x} := range_halfCollarModel
  have hmem : ∀ x ∈ O, 0 ≤ ℓ x →
      x ∈ φ.target ∧ φ.symm x ∈ S ∧ e.toFun (φ.symm x) ∈ ψ.source := by
    intro x hxO hx
    have h := hOR ⟨hxO, by rw [hrangeS]; exact hx⟩
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hsmooth : ∀ x ∈ O, 0 ≤ ℓ x → ContDiffWithinAt ℝ 1 F (range halfCollarModel) x := by
    intro x hxO hx
    obtain ⟨hxt, hxS, hxψ⟩ := hmem x hxO hx
    have hq : ContMDiffAt halfCollarModel W.model 1 e.toFun (φ.symm x) :=
      ((e.contMDiffOn (φ.symm x) (hSd hxS)).contMDiffAt
        (isOpen_cuspDomain.mem_nhds (hSd hxS))).of_le (by exact_mod_cast Nat.le_add_left 1 K)
    have hxs := φ.map_target hxt
    rw [hφ, extChartAt_source] at hxs
    have hys := hxψ
    rw [hψ, extChartAt_source] at hys
    have h2 := ((contMDiffAt_iff_of_mem_source hxs hys).mp hq).2
    rw [← hφ, ← hψ, φ.right_inv hxt] at h2
    exact h2
  have hCD : ContDiffOn ℝ 1 F (range halfCollarModel ∩ O) := fun x hx =>
    (hsmooth x hx.2 (by have h := hx.1; rw [hrangeS] at h; exact h)).mono inter_subset_left
  have hUD : UniqueDiffOn ℝ (range halfCollarModel ∩ O) := halfCollarModel.uniqueDiffOn.inter hO
  set f' := fderivWithin ℝ F (range halfCollarModel ∩ O) with hf'
  have hf : ∀ x ∈ O, 0 ≤ ℓ x → HasFDerivWithinAt F (f' x) {x | 0 ≤ ℓ x} x := by
    intro x hxO hx
    have hxR : x ∈ range halfCollarModel ∩ O := ⟨by rw [hrangeS]; exact hx, hxO⟩
    have h := ((hCD.differentiableOn one_ne_zero) x hxR).hasFDerivWithinAt
    rw [hasFDerivWithinAt_inter (hO.mem_nhds hxO)] at h
    exact h.mono hrangeS.symm.subset
  have hpR : φ p ∈ range halfCollarModel ∩ O := ⟨extChartAt_target_subset_range p
    (mem_extChartAt_target p), hpO⟩
  have hcf' : ContinuousWithinAt f' {x | 0 ≤ ℓ x} (φ p) := by
    have h := (hCD.continuousOn_fderivWithin hUD le_rfl) (φ p) hpR
    rw [continuousWithinAt_inter (hO.mem_nhds hpO)] at h
    exact h.mono hrangeS.symm.subset
  have hmd : MDifferentiableAt halfCollarModel W.model e.toFun p :=
    ((e.contMDiffOn p hp).contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have hf'p : f' (φ p) = mfderiv halfCollarModel W.model e.toFun p := by
    rw [hmd.mfderiv, hf', fderivWithin_inter (hO.mem_nhds hpO)]
    rfl
  have hinj : Injective (mfderiv halfCollarModel W.model e.toFun p) := e.immersion p hp
  have hdim : Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) := mfderiv halfCollarModel W.model e.toFun p
  let A := (L.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hA : f' (φ p) = (A : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [hf'p]
    exact ContinuousLinearMap.ext fun v => rfl
  have hpos : ∀ x ∈ O, 0 ≤ ℓ x → 0 ≤ μ (F x) := by
    intro x hxO hx
    obtain ⟨-, -, hxψ⟩ := hmem x hxO hx
    have h := extChartAt_target_subset_range (e.toFun p) (ψ.map_source hxψ)
    rw [hrangeT] at h
    exact h
  have hbdry : ∀ x ∈ O, ℓ x = 0 → μ (F x) = 0 := by
    intro x hxO hx
    obtain ⟨hxt, hxS, hxψ⟩ := hmem x hxO hx.ge
    have hzq : (φ.symm x).2.val 0 = 0 := by
      rw [← extChartAt_halfCollarModel_height p, φ.right_inv hxt]
      exact hx
    have hb := (e.boundary_preimage (hSd hxS)).mpr hzq
    have hni : ¬ W.model.IsInteriorPoint (e.toFun (φ.symm x)) :=
      (W.model.isBoundaryPoint_iff_not_isInteriorPoint _).mp hb
    have hiff : W.model.IsInteriorPoint (e.toFun (φ.symm x)) ↔
        extChartAt W.model (e.toFun p) (e.toFun (φ.symm x)) ∈ interior (range W.model) := by
      have hw' : e.toFun (φ.symm x) ∈ (chartAt W.kind.Space (e.toFun p)).source := by
        rwa [extChartAt_source] at hxψ
      rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas W.kind.Space (e.toFun p)) hw']
      constructor
      · exact fun h => interior_mono (extChartAt_target_subset_range (e.toFun p)) h
      · exact fun h => (chartAt W.kind.Space (e.toFun p)).mem_interior_extend_target
          ((chartAt W.kind.Space (e.toFun p)).map_source hw') h
    rw [hiff, hrangeT,
      ← range_modelWithCornersEuclideanHalfSpace 3,
      interior_range_modelWithCornersEuclideanHalfSpace] at hni
    have h0 := hpos x hxO hx.ge
    change ¬ 0 < (ψ (e.toFun (φ.symm x))) 0 at hni
    change 0 ≤ (ψ (e.toFun (φ.symm x))) 0 at h0
    change (ψ (e.toFun (φ.symm x))) 0 = 0
    linarith [not_lt.mp hni]
  have himg := DifferentialGeometry.Analysis.image_mem_nhdsWithin_halfSpace hn hμ hO hpO
    (by rw [← hz]; rfl) hf hcf' hA hpos hbdry
  have hFp : F (φ p) = ψ (e.toFun p) := by
    simp only [hF, comp_apply, φ.left_inv (mem_extChartAt_source p)]
  rw [hFp] at himg
  have hT : {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ μ y} = range W.model := hrangeT.symm
  rw [hT, ← map_extChartAt_nhds] at himg
  filter_upwards [himg, (isOpen_extChartAt_source (I := W.model) (e.toFun p)).mem_nhds
    (mem_extChartAt_source (I := W.model) (e.toFun p))] with w hw hwψ
  obtain ⟨x, ⟨hx, hxO⟩, hxw⟩ := hw
  obtain ⟨-, hxS, hxψ⟩ := hmem x hxO hx
  refine ⟨φ.symm x, hxS, ψ.injOn hxψ hwψ ?_⟩
  exact hxw

theorem CuspEmbedding.isOpen_image {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {S : Set CuspHalfSpace} (hS : IsOpen S)
    (hSd : S ⊆ cuspDomain) : IsOpen (e.toFun '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨p, hp, rfl⟩
  rcases (p.2.property : 0 ≤ p.2.val 0).eq_or_lt with h0 | hpos
  · exact e.image_mem_nhds_of_height_zero hS hSd hp h0.symm
  · let U : Set CuspHalfSpace := S ∩ {q | 0 < q.2.val 0}
    have hU : IsOpen U := hS.inter (isOpen_lt continuous_const (by fun_prop))
    have hUint : U ⊆ halfCollarModel.interior CuspHalfSpace := by
      intro q hq
      exact cusp_isInteriorPoint_of_height_pos hq.2
    have hf : ContMDiffOn halfCollarModel W.model 1 e.toFun U := by
      refine (e.contMDiffOn.of_le ?_).mono ?_
      · exact_mod_cast Nat.le_add_left 1 K
      · intro q hq
        exact hSd hq.1
    have hinj : InjOn e.toFun U := by
      intro q hq q' hq' hqq'
      have hsub : (⟨q, hSd hq.1⟩ : cuspDomain) = ⟨q', hSd hq'.1⟩ :=
        e.isEmbedding.injective (a₁ := ⟨q, hSd hq.1⟩) (a₂ := ⟨q', hSd hq'.1⟩) hqq'
      exact congrArg Subtype.val hsub
    have himm : ∀ q ∈ U, Function.Injective (mfderiv halfCollarModel W.model e.toFun q) :=
      fun q hq => e.immersion q (hSd hq.1)
    have hdim : Module.finrank ℝ
        ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Module.finrank_prod]
    have hopen : IsOpen (e.toFun '' U) :=
      DifferentialGeometry.Topology.Manifold.image_of_injective_immersion
        hU hUint hf hinj himm hdim
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨p, ⟨hp, hpos⟩, rfl⟩) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.1, rfl⟩)

end DifferentialGeometry.Geometry.Collapse

end MoveCuspBoundaryOpenness
