module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspAngleDensity
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductUpperDistance
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Collapse

local notation "E₂" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

universe u

def cuspAngleParam (v : E₃) : CuspHalfSpace :=
  (torusAngleParam (cuspCoordEquiv v).1, halfSpaceOneLift (v 2))

theorem cuspAngleParam_height (v : E₃) : (cuspAngleParam v).2.val 0 = max (v 2) 0 := rfl

theorem contMDiffOn_cuspAngleParam :
    ContMDiffOn 𝓘(ℝ, E₃) halfCollarModel ∞ cuspAngleParam {v | 0 ≤ v 2} := by
  have h1 : ContMDiff 𝓘(ℝ, E₃) torusModel ∞ (fun v : E₃ => torusAngleParam (cuspCoordEquiv v).1) :=
    contMDiff_torusAngleParam.comp
      ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap).contDiff.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ, ℝ) ∞ (fun v : E₃ => v 2) :=
    (by fun_prop : ContDiff ℝ ∞ (fun v : E₃ => v 2)).contMDiff
  exact h1.contMDiffOn.prodMk (contMDiffOn_halfSpaceOneLift.comp h2.contMDiffOn fun v hv => hv)

theorem hasMFDerivAt_halfSpaceOneLift_of_pos {t : ℝ} (ht : 0 < t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t
      (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))) := by
  have h := hasMFDerivAt_halfPoint_affine 0 1 t (by simpa using ht)
  have heq : (fun r : ℝ => halfSpacePoint (max (0 + r * 1) 0) (le_max_right _ _)) = halfSpaceOneLift := by
    funext r
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    change max (0 + r * 1) 0 = max r 0
    simp
  rwa [heq] at h

theorem hasMFDerivAt_cuspAngleParam {v : E₃} (hv : 0 < v 2) :
    HasMFDerivAt 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v
      (((mfderiv 𝓘(ℝ, E₂) torusModel torusAngleParam (cuspCoordEquiv v).1).comp
          ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))).comp
          (EuclideanSpace.proj (2 : Fin 3)))) := by
  have hL1 : HasMFDerivAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₂) (fun v : E₃ => (cuspCoordEquiv v).1) v
      ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap) :=
    ((ContinuousLinearMap.fst ℝ E₂ ℝ).comp cuspCoordEquiv.toContinuousLinearMap).hasFDerivAt.hasMFDerivAt
  have hφ : HasMFDerivAt 𝓘(ℝ, E₂) torusModel torusAngleParam (cuspCoordEquiv v).1
      (mfderiv 𝓘(ℝ, E₂) torusModel torusAngleParam (cuspCoordEquiv v).1) :=
    (contMDiff_torusAngleParam.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL2 : HasMFDerivAt 𝓘(ℝ, E₃) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (2 : Fin 3) : E₃ → ℝ) v
      (EuclideanSpace.proj (2 : Fin 3)) :=
    HasFDerivAt.hasMFDerivAt (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (2 : Fin 3) : E₃ →L[ℝ] ℝ))
  exact (hφ.comp v hL1).prodMk ((hasMFDerivAt_halfSpaceOneLift_of_pos hv).comp v hL2)

theorem mfderiv_cuspAngleParam_fst {v : E₃} (hv : 0 < v 2) (x : E₃) :
    (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x).1 =
      mfderiv 𝓘(ℝ, E₂) torusModel torusAngleParam (cuspCoordEquiv v).1 (cuspCoordEquiv x).1 := by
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
        paramDensity e.cusp.torusMetric torusAngleParam (cuspCoordEquiv v).1)) ≤
        paramDensity g (e.toFun ∘ cuspAngleParam) v ∧
      paramDensity g (e.toFun ∘ cuspAngleParam) v ≤ (1 + δ) ^ ((3 : ℝ) / 2) *
        (cuspAngleConstant * (Real.exp (-v 2) *
          paramDensity e.cusp.torusMetric torusAngleParam (cuspCoordEquiv v).1)) := by
  set gT := e.cusp.torusMetric
  set u := (cuspCoordEquiv v).1
  set B : LinearMap.BilinForm ℝ E₃ :=
    (cuspModelForm gT u (v 2)).compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap
    with hB
  have hBapp : ∀ x y : E₃, B x y = cuspModelForm gT u (v 2) (cuspCoordEquiv x) (cuspCoordEquiv y) :=
    fun x y => rfl
  have hsqrt : Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E₃) B).det =
      cuspAngleConstant * (Real.exp (-v 2) * paramDensity gT torusAngleParam u) :=
    sqrt_det_toMatrix_cuspModelForm_comp gT u (v 2)
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hBapp, hBapp, cuspModelForm_apply, cuspModelForm_apply, gT.symm]
    ring
  have hpos : ∀ x, 0 ≤ B x x := by
    intro x
    rw [hBapp, cuspModelForm_apply]
    have := metric_inner_self_nonneg gT (torusAngleParam u)
      (mfderiv 𝓘(ℝ, E₂) torusModel torusAngleParam u (cuspCoordEquiv x).1)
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
    have hxx : |Bpull x x - B x x| ≤ δ * B x x := by
      have h := e.abs_pullback_inner_sub_le hp
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x)
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x)
      rw [← hchain x] at h
      rw [← hBpull x x, metric_inner_mfderiv_cuspAngleParam e.cusp hv0 x x, ← hBapp x x,
        mul_assoc, Real.mul_self_sqrt (hpos x)] at h
      exact h
    by_cases hx : B x x = 0
    · rw [hx] at hxx ⊢
      simp only [mul_zero, sub_zero] at hxx ⊢
      constructor <;> nlinarith [abs_le.mp hxx]
    · have hxpos : 0 < B x x := lt_of_le_of_ne (hpos x) (Ne.symm hx)
      let L : Submodule ℝ E₃ := Submodule.span ℝ {x}
      let H : LinearMap.BilinForm ℝ L := B.compl₁₂ L.subtype L.subtype
      let B' : LinearMap.BilinForm ℝ L := Bpull.compl₁₂ L.subtype L.subtype
      have hH : ∀ y : L, y ≠ 0 → 0 < H y y := by
        intro y hy
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.2
        have hyx : (y : E₃) = a • x := ha.symm
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hy (Subtype.ext (by simpa using hyx))
        have hHyy : H y y = a ^ 2 * B x x := by
          simp only [H, LinearMap.compl₁₂_apply, Submodule.subtype_apply, hyx, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        rw [hHyy]
        nlinarith [sq_pos_of_ne_zero ha0, hxpos]
      have hbound : ∀ y z : L,
          |B' y z - H y z| ≤ δ * Real.sqrt (H y y) * Real.sqrt (H z z) := by
        intro y z
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.2
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp z.2
        have hyx : (y : E₃) = a • x := ha.symm
        have hzx : (z : E₃) = b • x := hb.symm
        have hHyy : H y y = a ^ 2 * B x x := by
          simp only [H, LinearMap.compl₁₂_apply, Submodule.subtype_apply, hyx, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        have hHzz : H z z = b ^ 2 * B x x := by
          simp only [H, LinearMap.compl₁₂_apply, Submodule.subtype_apply, hzx, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        have hByz : B' y z = a * b * Bpull x x := by
          simp only [B', LinearMap.compl₁₂_apply, Submodule.subtype_apply, hyx, hzx, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        have hHyz : H y z = a * b * B x x := by
          simp only [H, LinearMap.compl₁₂_apply, Submodule.subtype_apply, hyx, hzx, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        rw [hByz, hHyz, hHyy, hHzz]
        have habs : |a * b * Bpull x x - a * b * B x x| =
            |a * b| * |Bpull x x - B x x| := by
          rw [← mul_sub, abs_mul]
        rw [habs]
        calc
          |a * b| * |Bpull x x - B x x| ≤ |a * b| * (δ * B x x) :=
            mul_le_mul_of_nonneg_left hxx (abs_nonneg _)
          _ = δ * Real.sqrt (a ^ 2 * B x x) * Real.sqrt (b ^ 2 * B x x) := by
            rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b),
              Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
            conv_lhs => rw [abs_mul, ← Real.mul_self_sqrt (hpos x)]
            ring
      have h := DifferentialGeometry.Analysis.smul_le_of_abs_sub_le
        (H := H) (B := B') hH hbound ⟨x, Submodule.mem_span_singleton_self x⟩
      simpa only [H, B', LinearMap.compl₁₂_apply, Submodule.subtype_apply, Subtype.coe_mk] using h
  constructor
  · have h := rpow_mul_sqrt_det_le_paramDensity g (e.toFun ∘ cuspAngleParam) v hsymm hpos
      (sub_nonneg.mpr hδ.le) (fun x => (hmain x).1)
    rwa [finrank_euclideanSpace_three_div_two, hsqrt] at h
  · have h := paramDensity_le_rpow_mul_sqrt_det g (e.toFun ∘ cuspAngleParam) v hsymm
      (by linarith : (0 : ℝ) ≤ 1 + δ) (fun x => (hmain x).2)
    rwa [finrank_euclideanSpace_three_div_two, hsqrt] at h

end DifferentialGeometry.Geometry.Collapse
