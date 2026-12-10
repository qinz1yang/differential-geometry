module

public import DifferentialGeometry.Geometry.Curvature.SplittingFactorCurvature

public section

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section General

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

theorem exactSplitting_curvature_and_product
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y))
    (hsec : ∀ (x : M) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    (∀ (p : F × {x : M // (e x).fst = 0}) (v w : TangentSpace IP p),
      g.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p)
        (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p v)
        (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p w) =
      inner ℝ v.1 w.1 + (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).inner p.2 v.2 w.2) ∧
    ∀ (z : {x : M // (e x).fst = 0}) (v w : TangentSpace IZ z),
      0 ≤ (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).sectionalCurvature z v w := by
  exact ⟨DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph_metric g hr hnorm e,
    Curvature.inducedMetric_sectionalCurvature_nonneg g hr hnorm e hsec⟩


theorem splittingProductDiffeomorph_apply
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ p : F × {x : M // (e x).fst = 0},
      DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p = DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorProductEquiv e (toLp 2 p) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  intro p
  change (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e).toEquiv p = _
  rw [DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph_toEquiv]
  rfl

theorem splittingProductDiffeomorph_vertical
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (p : F × {x : M // (e x).fst = 0}) (a : F) (s : ℝ),
      DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e (p.1 + s • a, p.2) =
        g.expMap (⟨DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p,
          s • DifferentialGeometry.Geometry.Metric.Splitting.splittingFrame g e (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p) a⟩ :
            TangentBundle I M) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  intro p a s
  rw [DifferentialGeometry.Geometry.Metric.Splitting.expMap_splittingFrame g hr hnorm e, splittingProductDiffeomorph_apply g hr hnorm e,
    splittingProductDiffeomorph_apply g hr hnorm e, DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorProductEquiv_apply,
    DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorProductEquiv_apply, e.apply_symm_apply]
  rfl

theorem mfderiv_splittingProductDiffeomorph_fst
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (p : F × {x : M // (e x).fst = 0}) (a : F),
      mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p ((a, 0) : F × P) =
        DifferentialGeometry.Geometry.Metric.Splitting.splittingFrame g e (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p) a := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold g hr hnorm e
  intro p a
  let Ψ := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e
  let x := Ψ p
  let w : E := DifferentialGeometry.Geometry.Metric.Splitting.splittingFrame g e x a
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let c : ℝ → F × {x : M // (e x).fst = 0} := fun s => (p.1 + s • a, p.2)
  have hc0 : c 0 = p := by simp [c]
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s : ℝ => p.1 + s • a) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight a) := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p.1).hasFDerivAt
    simp only [one_smul] at h
    exact h.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) IZ (fun _ : ℝ => p.2) 0 0 := hasMFDerivAt_const _ _
  have hcd := h1.prodMk h2
  have hΨd : MDifferentiableAt IP I Ψ p := Ψ.contMDiff.mdifferentiableAt (by simp)
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => s • w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).hasFDerivAt
    simp only [one_smul] at h
    exact h.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, E) I (fun v : E => g.expMap (⟨x, v⟩ : TangentBundle I M))
      ((0 : ℝ) • w) (ContinuousLinearMap.id ℝ E) :=
    (zero_smul ℝ w).symm ▸ g.hasMFDerivAt_expMap_zero hr1 x
  have hΨc : HasMFDerivAt IP I Ψ (c 0) (mfderiv IP I Ψ p) := by
    rw [hc0]
    exact hΨd.hasMFDerivAt
  have hcomp1 := hΨc.comp 0 hcd
  have hcomp2 := hexp.comp 0 hlin
  have heq : (Ψ : F × {x : M // (e x).fst = 0} → M) ∘ c =
      (fun v : E => g.expMap (⟨x, v⟩ : TangentBundle I M)) ∘ (fun s : ℝ => s • w) :=
    funext fun s => splittingProductDiffeomorph_vertical g hr hnorm e p a s
  rw [← heq] at hcomp2
  have hu := congrArg (fun L => L 1) (hcomp1.mfderiv.symm.trans hcomp2.mfderiv)
  have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight a).prod (0 : ℝ →L[ℝ] P) 1 = ((a, 0) : F × P) := by
    simp
  have hR : (ContinuousLinearMap.id ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w) 1 = w := by
    simp
  change mfderiv IP I Ψ p ((a, 0) : F × P) = w
  rw [← hL, ← hR]
  exact hu

theorem splittingProduct_vertical_unit
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    ∀ (p : F × {x : M // (e x).fst = 0}) (u : F),
      g.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p)
          (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p ((u, 0) : F × P))
          (mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p ((u, 0) : F × P)) =
        ‖u‖ ^ 2 ∧
      ∀ s : ℝ, DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e (p.1 + s • u, p.2) =
        g.expMap (⟨DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e p,
          s • mfderiv IP I (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph g hr hnorm e) p ((u, 0) : F × P)⟩ :
            TangentBundle I M) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  intro p u
  rw [mfderiv_splittingProductDiffeomorph_fst g hr hnorm e p u]
  refine ⟨?_, splittingProductDiffeomorph_vertical g hr hnorm e p u⟩
  rw [DifferentialGeometry.Geometry.Metric.Splitting.inner_splittingFrame g hr hnorm e, real_inner_self_eq_norm_sq]

end General

section RealLine

theorem realFrame_exactSplitting_regularity :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (r := 2) DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric le_rfl
      DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric_enorm DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (r := 2) DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric le_rfl
      DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric_enorm DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}
    CompleteSpace {x : ℝ // (DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0} x).fst = 0} ∧
      ∀ p : ℝ × {x : ℝ // (DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0} x).fst = 0},
        DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (r := 2) DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric le_rfl DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric_enorm
            DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0} p =
          DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}.symm (toLp 2 (p.1, (DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0} p.2.val).snd)) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (r := 2) DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric le_rfl
    DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric_enorm DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (r := 2) DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric le_rfl
    DifferentialGeometry.Geometry.Metric.Splitting.realFrameMetric_enorm DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}
  exact ⟨DifferentialGeometry.Geometry.Metric.Splitting.completeSpace_splittingFactor DifferentialGeometry.Geometry.Metric.Splitting.realFrameSplitting.{0}, fun p => rfl⟩

end RealLine

end DifferentialGeometry.Geometry.Metric.Approximation
