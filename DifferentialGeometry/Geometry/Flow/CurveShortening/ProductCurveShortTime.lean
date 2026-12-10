module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSolutionCorrespondence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.TerminalSolutionExtension

open DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

section

def LocalExistence (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ t₀ ∈ Ico a b, ∀ c₀ : ProductCurve M, c₀.SmoothOn (I := I) {t₀} →
    c₀.ImmersedOn (I := I) {t₀} →
    ∃ τ > 0, t₀ + τ ≤ b ∧ ∃ c : ProductCurve M,
      c.IsSolutionOn (I := I) B.family.metric lambda (Icc t₀ (t₀ + τ)) ∧
      ∀ z, c.map z t₀ = c₀.map z t₀

omit [CompleteSpace E] in
theorem map_curvature_eq (c : ProductCurve M) (A : QuotientProductAtlas I M) [T2Space M]
    [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      c.curvature (I := I) g lambda x t := by
  let := A.charts
  let := A.smoothManifold
  have hvec := c.map_curvatureVector_eq (I := I) A g lambda hlambda hc hU x t ht
  have hprod : (quotientProductMetric A (g t) lambda hlambda).inner
        (productCoverProjection (M := M) (c.coverLift x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.curvatureVector g lambda x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.curvatureVector g lambda x t)) =
      c.inner g lambda x t (c.curvatureVector g lambda x t)
        (c.curvatureVector g lambda x t) := by
    refine (localPullMetric_inner (quotientProductMetric A (g t) lambda hlambda)
      (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)
      (c.coverLift x t) (c.curvatureVector g lambda x t)
      (c.curvatureVector g lambda x t)).symm.trans ?_
    rw [quotientProductMetric_localPull A (g t) lambda hlambda,
      coverProductMetric_inner (g t) lambda hlambda (c.coverLift x t)
        (c.curvatureVector g lambda x t) (c.curvatureVector g lambda x t)]
    simp only [ProductCurve.inner]
    rfl
  have hstep := (c.coverProjection_lift x t) ▸ hvec ▸ hprod
  have hsq : c.map.curvatureSq (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      c.curvatureSq (I := I) g lambda x t := by
    simp only [ProductCurve.curvatureSq, ProductCurve.normSq, CurveMap.curvatureSq,
      CurveMap.normSq]
    exact hstep
  rw [CurveMap.curvature, ProductCurve.curvature, hsq]

omit [CompleteSpace E] in
theorem localExistence_of_quotientCurveLocalExistence (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless]
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : SmoothMetricWindow (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      curveShorteningLocalExistence (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) Bhat →
      LocalExistence B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H t₀ ht₀ c₀ hsm₀ himm₀
  have hmap : c₀.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) {t₀} :=
    c₀.smoothOn_map (I := I) A hsm₀
  have himmMap : c₀.map.ImmersedOn (I := I.prod 𝓘(ℝ, ℝ)) {t₀} :=
    (c₀.map_immersedOn_iff (I := I) A hsm₀).mpr himm₀
  let d₀ : SmoothImmersion (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :=
    SmoothImmersion.slice (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      c₀.map hmap himmMap t₀ (by simp)
  obtain ⟨τ, hτ, hτb, c, hc, hinit⟩ := H t₀ ht₀ d₀
  have hc' : c.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda)
      (Icc t₀ (t₀ + τ)) := by
    rw [← hBhat]
    exact hc
  have hsu : t₀ < t₀ + τ := by linarith
  obtain ⟨ĉ, hĉsol, hĉmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda c hsu (Icc t₀ (t₀ + τ)) (Or.inr rfl) hc'
  exact ⟨τ, hτ, hτb, ĉ, hĉsol,
    fun z => (hĉmap z t₀ ⟨le_rfl, by linarith⟩).trans (hinit z)⟩

end



variable [IsEmpty M]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem isEmpty_of_isEmpty : IsEmpty (ProductCurve M) :=
  ⟨fun c => (inferInstance : IsEmpty M).elim (c.map 0 0).1⟩

omit [CompleteSpace E] in
theorem localExistence_of_isEmpty
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) :
    LocalExistence B lambda := by
  intro t₀ ht₀ c₀
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c₀).elim



end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve
