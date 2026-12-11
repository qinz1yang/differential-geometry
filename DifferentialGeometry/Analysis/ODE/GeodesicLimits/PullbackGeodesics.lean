module

public import DifferentialGeometry.Analysis.ODE.GeodesicLimits.MetricChristoffel
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientTransition
public import DifferentialGeometry.Analysis.ODE.SprayNaturality

public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology Metric
open DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ContinuousDualEquiv F]

theorem hasDerivWithinAt_pushforward_geodesic {U V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {b c : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : F → F}
    (hb : ContDiffOn ℝ 1 b U) (hbsymm : ∀ y ∈ U, ∀ u v : F, b y u v = b y v u)
    (hbco : ∀ y ∈ U, IsCoercive (b y)) (hψ : ContDiffOn ℝ 2 ψ V) (hψVU : MapsTo ψ V U)
    (hψinv : ∀ x ∈ V, (fderiv ℝ ψ x).IsInvertible)
    (hpull : ∀ x ∈ V, ∀ u v : F, c x u v = b (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v))
    {x x' : ℝ → F} {s : Set ℝ} (hxV : ∀ t ∈ s, x t ∈ V)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (x' t) s t)
    (hx' : ∀ t ∈ s, HasDerivWithinAt x'
      (-(raisedKoszulOp (c (x t)) (fderiv ℝ c (x t)) (x' t) (x' t))) s t) :
    ∀ t ∈ s, HasDerivWithinAt (fun t => ψ (x t)) (fderiv ℝ ψ (x t) (x' t)) s t ∧
      HasDerivWithinAt (fun t => fderiv ℝ ψ (x t) (x' t))
        (-(raisedKoszulOp (b (ψ (x t))) (fderiv ℝ b (ψ (x t)))
          (fderiv ℝ ψ (x t) (x' t)) (fderiv ℝ ψ (x t) (x' t)))) s t := by
  have hcurve : IsIntegralCurveOn (fun t => (x t, x' t))
      (fun _ z => (z.2, -raisedKoszulOp (c z.1) (fderiv ℝ c z.1) z.2 z.2)) s :=
    fun t ht => HasDerivWithinAt.prodMk (hx t ht) (hx' t ht)
  have hpush := DifferentialGeometry.Analysis.ODE.isIntegralCurveOn_tangentLift_of_second_order
    (A := fun y => raisedKoszulOp (c y) (fderiv ℝ c y))
    (C := fun y => raisedKoszulOp (b y) (fderiv ℝ b y)) hcurve
    (fun t ht => hψ.contDiffAt (hV.mem_nhds (hxV t ht)))
    (fun t ht v => by
      rw [DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.fderiv_fderiv_eq_raisedKoszulOp_of_pullback hV hU hb hbsymm hbco hψ hψVU hψinv hpull
        (hxV t ht) v v]
      exact sub_add_cancel _ _)
  intro t ht
  have h := hpush t ht
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ)
    (p := (ψ (x t), fderiv ℝ ψ (x t) (x' t)))).comp_hasDerivWithinAt t h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ)
    (p := (ψ (x t), fderiv ℝ ψ (x t) (x' t)))).comp_hasDerivWithinAt t h
  exact ⟨h1, h2⟩

theorem tendstoUniformlyOn_of_pullback_geodesics {U : Set F} (hU : IsOpen U)
    (b : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ) (bInf : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hb : ∀ i, ContDiffOn ℝ 1 (b i) U) (hbsymm : ∀ i, ∀ y ∈ U, ∀ u v : F, b i y u v = b i y v u)
    (hbco : ∀ i, ∀ y ∈ U, IsCoercive (b i y)) (hbInf : ContDiffOn ℝ 2 bInf U)
    (hco : ∀ y ∈ U, IsCoercive (bInf y))
    (hconv : ∀ C : Set F, IsCompact C → C ⊆ U → MapCPConvergenceOn C 1 b bInf)
    (V : ℕ → Set F) (hV : ∀ i, IsOpen (V i)) (c : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ) (ψ : ℕ → F → F)
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) (V i)) (hψVU : ∀ i, MapsTo (ψ i) (V i) U)
    (hψinv : ∀ i, ∀ x ∈ V i, (fderiv ℝ (ψ i) x).IsInvertible)
    (hpull : ∀ i, ∀ x ∈ V i, ∀ u v : F,
      c i x u v = b i (ψ i x) (fderiv ℝ (ψ i) x u) (fderiv ℝ (ψ i) x v))
    {t₀ t₁ : ℝ} (x x' : ℕ → ℝ → F) (hxV : ∀ i, ∀ t ∈ Icc t₀ t₁, x i t ∈ V i)
    (hx : ∀ i, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (x i) (x' i t) (Icc t₀ t₁) t)
    (hx' : ∀ i, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (x' i)
      (-(raisedKoszulOp (c i (x i t)) (fderiv ℝ (c i) (x i t)) (x' i t) (x' i t))) (Icc t₀ t₁) t)
    (cInf cInf' : ℝ → F) (hcU : ∀ t ∈ Icc t₀ t₁, cInf t ∈ U)
    (hc : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt cInf (cInf' t) (Icc t₀ t₁) t)
    (hc' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt cInf'
      (-(raisedKoszulOp (bInf (cInf t)) (fderiv ℝ bInf (cInf t)) (cInf' t) (cInf' t))) (Icc t₀ t₁) t)
    (h0 : Tendsto (fun i => ψ i (x i t₀)) atTop (𝓝 (cInf t₀)))
    (h0' : Tendsto (fun i => fderiv ℝ (ψ i) (x i t₀) (x' i t₀)) atTop (𝓝 (cInf' t₀))) :
    TendstoUniformlyOn (fun i t => ψ i (x i t)) cInf atTop (Icc t₀ t₁) ∧
      TendstoUniformlyOn (fun i t => fderiv ℝ (ψ i) (x i t) (x' i t)) cInf' atTop (Icc t₀ t₁) := by
  have hpush := fun i => hasDerivWithinAt_pushforward_geodesic hU (hV i) (hb i) (hbsymm i)
    (hbco i) (hψ i) (hψVU i) (hψinv i) (hpull i) (hxV i) (hx i) (hx' i)
  exact tendstoUniformlyOn_of_metric_tendsto hU b bInf hb hbInf hco hconv cInf cInf' hcU hc hc'
    (fun i t => ψ i (x i t)) (fun i t => fderiv ℝ (ψ i) (x i t) (x' i t))
    (fun i t ht => (hpush i t ht).1) (fun i t ht => (hpush i t ht).2) h0 h0'

end DifferentialGeometry.Analysis.ODE.GeodesicLimits

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem tendstoUniformlyOn_translated_lines (a p v : ℕ → F) (pInf vInf : F)
    (ha : Tendsto a atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 pInf))
    (hv : Tendsto v atTop (𝓝 vInf)) (T : ℝ) :
    TendstoUniformlyOn (fun i t => (p i + t • v i) + a i) (fun t => pInf + t • vInf) atTop
        (Icc 0 T) ∧
      TendstoUniformlyOn (fun i t => fderiv ℝ (fun y => y + a i) (p i + t • v i) (v i))
        (fun _ => vInf) atTop (Icc 0 T) := by
  have hsymm : ∀ (y u w : F), (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) u w =
      (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) w u := fun _ u w => by
    simp only [innerSL_apply_apply]; exact real_inner_comm w u
  have hconv : ∀ C : Set F, IsCompact C → C ⊆ univ →
      MapCPConvergenceOn C 1 (fun (_ : ℕ) (_ : F) => (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ))
        (fun _ => innerSL ℝ) := fun C _ _ ε hε =>
    ⟨0, fun k _ r _ x _ => by simp [mapDerivNorm, hε.le]⟩
  have hline : ∀ (q w : F) (t : ℝ), HasDerivWithinAt (fun t : ℝ => q + t • w) w (Icc 0 T) t :=
    fun q w t => by simpa using ((hasDerivWithinAt_id t (Icc 0 T)).smul_const w).const_add q
  have hconst : ∀ (q w : F) (t : ℝ), HasDerivWithinAt (fun _ : ℝ => w)
      (-(raisedKoszulOp ((fun _ : F => (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) q)
        (fderiv ℝ (fun _ : F => (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) q) w w)) (Icc 0 T) t :=
    fun q w t => by
      rw [raisedKoszulOp_innerSL_fderiv_const]
      simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) T) w
  have hD : ∀ (i : ℕ) (y : F), fderiv ℝ (fun y => y + a i) y = ContinuousLinearMap.id ℝ F :=
    fun i y => by rw [fderiv_add_const, fderiv_fun_id]
  refine tendstoUniformlyOn_of_pullback_geodesics isOpen_univ (fun _ _ => innerSL ℝ)
    (fun _ => innerSL ℝ) (fun _ => contDiffOn_const) (fun _ y _ => hsymm y)
    (fun _ _ _ => isCoercive_innerSL) contDiffOn_const (fun _ _ => isCoercive_innerSL) hconv
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ _ => innerSL ℝ) (fun i y => y + a i)
    (fun i => (contDiff_id.add contDiff_const).contDiffOn) (fun _ _ _ => mem_univ _)
    (fun i y _ => ⟨ContinuousLinearEquiv.refl ℝ F, by rw [hD]; rfl⟩)
    (fun i y _ u w => by rw [hD]; rfl)
    (fun i t => p i + t • v i) (fun i _ => v i) (fun _ _ _ => mem_univ _)
    (fun i t _ => hline (p i) (v i) t) (fun i t _ => hconst _ (v i) t)
    (fun t => pInf + t • vInf) (fun _ => vInf) (fun _ _ => mem_univ _)
    (fun t _ => hline pInf vInf t) (fun t _ => hconst _ vInf t) ?_ ?_
  · simpa using hp.add ha
  · simpa [hD] using hv

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
