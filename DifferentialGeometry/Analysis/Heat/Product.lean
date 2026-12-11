module

public import DifferentialGeometry.Geometry.Operator.Family.Basic

public section

set_option autoImplicit false

section

namespace DifferentialGeometry.Analysis.Heat

open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalar_time_space_product_evolution
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (c : Real -> Real) (h : M -> Real) (F : Real -> M -> Real)
    (c' dF LF : Real)
    (hc : HasDerivAt c c' t)
    (hFtime : HasDerivAt (fun r : Real => F r x) dF t)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h)
    (hFsmooth : ContMDiff I 𝓘(Real, Real) ∞ (F t))
    (hcross : (G.metric t).inner x
      (gradientFun (I := I) (G.metric t) h x)
      (gradientFun (I := I) (G.metric t) (F t) x) = 0)
    (hFheat : dF - Family.laplacianAt (I := I) G t (F t) x = LF) :
    let q := fun r y => c r * (h y * F r y)
    let d := c' * (h x * F t x) + c t * (h x * dF)
    HasDerivAt (fun r : Real => q r x) d t ∧
      d - Family.laplacianAt (I := I) G t (q t) x =
        (c' * h x - c t * Family.laplacianAt (I := I) G t h x) * F t x +
          c t * h x * LF := by
  dsimp only
  let q := fun r y => c r * (h y * F r y)
  let d := c' * (h x * F t x) + c t * (h x * dF)
  have htime : HasDerivAt (fun r : Real => q r x) d t := by
    convert (hc.mul (hFtime.const_mul (h x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) using 1
  refine ⟨htime, ?_⟩
  have hprod : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => h y * F t y) := hh.mul hFsmooth
  have hlapProduct := Family.laplacianAt_mul_of_scalarRegular (I := I) (x := x) G t
    (hh.mdifferentiable (by simp))
    (hFsmooth.mdifferentiable (by simp))
    (fun y => gradientFun_mdiffAt (I := I) (G.metric t) hh y)
    (fun y => gradientFun_mdiffAt (I := I) (G.metric t) hFsmooth y)
  have hlapScale := Family.laplacianAt_smul (I := I) G t (c t)
    (hprod.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hprod x)
  have hcross' : (G.metric t).inner x
      (Family.gradientAt (I := I) G t h x) (Family.gradientAt (I := I) G t (F t) x) = 0 := by
    simpa only [Family.gradientAt] using hcross
  have hlap : Family.laplacianAt (I := I) G t (q t) x =
      c t * (h x * Family.laplacianAt (I := I) G t (F t) x +
        F t x * Family.laplacianAt (I := I) G t h x) := by
    change Family.laplacianAt (I := I) G t
      ((c t) • fun y : M => h y * F t y) x = _
    rw [hlapScale, hlapProduct, hcross']
    ring
  rw [hlap]
  linear_combination c t * h x * hFheat


theorem scalar_time_space_product_evolution_within
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ}
    {t : ℝ} {x : M} {T : Set ℝ}
    (c : ℝ → ℝ) (φ : ℝ → M → ℝ) (F : ℝ → M → ℝ)
    (c' dφ dF LF : ℝ)
    (hc : HasDerivWithinAt c c' T t)
    (hφtime : HasDerivWithinAt (fun r : ℝ => φ r x) dφ T t)
    (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) x)
    (hFtime : HasDerivWithinAt (fun r : ℝ => F r x) dF T t)
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) x)
    (hcross : (G.metric t).inner x (Family.gradientAt (I := I) G t (φ t) x)
      (Family.gradientAt (I := I) G t (F t) x) = 0)
    (hFheat : dF - Family.laplacianAt (I := I) G t (F t) x = LF) :
    let q := fun r y => c r * (φ r y * F r y)
    let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
    HasDerivWithinAt (fun r : ℝ => q r x) d T t ∧
      d - Family.laplacianAt (I := I) G t (q t) x =
        (c' * φ t x - c t * Family.laplacianAt (I := I) G t (φ t) x + c t * dφ) * F t x +
          c t * φ t x * LF := by
  dsimp only
  let q := fun r y => c r * (φ r y * F r y)
  let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
  have htime : HasDerivWithinAt (fun r : ℝ => q r x) d T t := by
    have hprod : HasDerivWithinAt (fun r : ℝ => φ r x * F r x)
        (dφ * F t x + φ t x * dF) T t := hφtime.mul hFtime
    have hmul : HasDerivWithinAt (fun r : ℝ => c r * (φ r x * F r x))
        (c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)) T t :=
      hc.mul hprod
    simpa only [q, d] using hmul
  refine ⟨htime, ?_⟩
  have hφnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hφ
  have hFnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hF
  have hφmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y :=
    hφnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hFmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y :=
    hFnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hprodmdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => φ t z * F t z) y :=
    (hφmdiff.and hFmdiff).mono fun y hy => hy.1.mul hy.2
  have hgradφ : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hφ).mdifferentiableAt (by simp)
  have hgradF : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (F t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hF).mdifferentiableAt (by simp)
  have hgradprod : MDiffAt
      (T% fun y : M => gradientFun (I := I) (G.metric t) (fun z : M => φ t z * F t z) y) x :=
    mdifferentiableAt_gradientFun_mul (I := I) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
  have hlapScale : Family.laplacianAt (I := I) G t (q t) x =
      c t * Family.laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x := by
    have h := Family.laplacianAt_smul_at (I := I) G t (c t) hprodmdiff hgradprod
    change Family.laplacianAt (I := I) G t (fun y : M => c t * (φ t y * F t y)) x =
      c t * Family.laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x at h
    simpa only [q] using h
  have hlapMul : Family.laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x =
      φ t x * Family.laplacianAt (I := I) G t (F t) x +
        F t x * Family.laplacianAt (I := I) G t (φ t) x +
          2 * (G.metric t).inner x
            (Family.gradientAt (I := I) G t (φ t) x) (Family.gradientAt (I := I) G t (F t) x) := by
    have h := laplacian_mul_at (I := I) (G.connection t) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
    simpa only [Family.laplacianAt, Family.gradientAt] using h
  have hlap : Family.laplacianAt (I := I) G t (q t) x =
      c t * (φ t x * Family.laplacianAt (I := I) G t (F t) x +
        F t x * Family.laplacianAt (I := I) G t (φ t) x) := by
    rw [hlapScale, hlapMul, hcross]
    ring
  rw [hlap]
  linear_combination (c t * φ t x) * hFheat

end DifferentialGeometry.Analysis.Heat
