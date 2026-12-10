module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional

@[expose] public section

section MetricFamily

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Perelman.LGeometry.Cost

open DifferentialGeometry (SmoothRiemannianMetric)

universe u

noncomputable def reducedAction {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ) (τ : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ s in (0 : ℝ)..τ,
    Real.sqrt s *
      (metricScalarAt (g (t₀ - s)) (γ s) +
        DifferentialGeometry.Geometry.riemannianCurveSpeed (g (t₀ - s)) γ s ^ 2)

noncomputable def reducedLength {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ)
    (admissible : (ℝ → M) → Prop) (p : M) (τ : ℝ) (x : M) : ℝ :=
  sInf {r : ℝ | ∃ γ : ℝ → M,
    admissible γ ∧ γ 0 = p ∧ γ τ = x ∧ reducedAction g t₀ τ γ = r}

noncomputable def reducedVolume {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ)
    (admissible : (ℝ → M) → Prop) (p : M) (τ : ℝ) (V : Set M) : ℝ≥0∞ :=
  ∫⁻ x in V, ENNReal.ofReal
    ((4 * Real.pi * τ) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(reducedLength g t₀ admissible p τ x) / (2 * Real.sqrt τ)))
    ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M)
      (g (t₀ - τ)))

end DifferentialGeometry.RicciFlow.Perelman.LGeometry.Cost
end
end MetricFamily

section SmoothAttainment

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_contMDiff_lCost_minimizer
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T τ : ℝ) (hτ : 0 < τ) (hreg : Icc (T - τ) T ⊆ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ (Real.sqrt τ) = y) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α 0 = x ∧ α (Real.sqrt τ) = y ∧
      lLength S T (squareRootReparametrization α) 0 τ = lCost S T x y τ := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    have hconst (β : ℝ → M) (hβ : ContMDiff 𝓘(ℝ, ℝ) I 1 β) (hβ0 : β 0 = x) : β = fun _ => x := by
      funext t
      exact ((IsLocallyConstant.iff_continuous β).mpr hβ.continuous).apply_eq_of_preconnectedSpace t 0 |>.trans hβ0
    have hy : y = x := h₁.symm.trans (congrFun (hconst α₀ hα₀ h₀) (Real.sqrt τ))
    let α : ℝ → M := fun _ => x
    refine ⟨α,contMDiff_const,rfl,hy.symm,?_⟩
    unfold lCost
    have hset : {r : ℝ | ∃ β : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 β ∧ β 0 = x ∧ β (Real.sqrt τ) = y ∧
          lLength S T (squareRootReparametrization β) 0 τ = r} =
        {lLength S T (squareRootReparametrization α) 0 τ} := by
      ext r
      constructor
      · rintro ⟨β,hβ,hβ0,_,hr⟩
        rw [hconst β hβ hβ0] at hr
        exact hr.symm
      · intro hr
        exact ⟨α,contMDiff_const,rfl,hy.symm,hr.symm⟩
    rw [hset,csInf_singleton]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hback (s : ℝ) (hs : s ∈ Icc (0:ℝ) (Real.sqrt τ)) : T-s^2 ∈ Icc (T - τ) T := by
    have hsq : s^2 ≤ τ := (sq_le_sq₀ hs.1 (Real.sqrt_nonneg τ)).mpr hs.2 |>.trans_eq (Real.sq_sqrt hτ.le)
    exact ⟨by linarith,by linarith [sq_nonneg s]⟩
  obtain ⟨Z,hmin,hend⟩ := exists_lMinimizingVector S hS T (T - τ) T τ hτ
    (hreg.trans D.regular_subset) hback x y α₀ hα₀ h₀ h₁
    (fun s hs => hreg (hback s hs))
  obtain ⟨hdom,hcost⟩ := (mem_lMinDomain S T x Z τ).mp hmin
  obtain ⟨_,_,hroot⟩ := (mem_lExpPosDom S T x Z τ).mp hdom
  obtain ⟨ρ,hρ,hρid,_,hρrange⟩ := exists_lRegularizedDomain_smoothClamp S T x Z
    (Real.sqrt_pos.mpr hτ) hroot
  let α : ℝ → M := fun s => lRegularizedCurve S D T x Z (ρ s)
  have hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α := by
    rw [← contMDiffOn_univ]
    exact (lRegularizedCurve_smoothOn S hS T x).comp
      (contMDiff_const.prodMk hρ.contMDiff).contMDiffOn (fun s _ => hρrange s)
  have hαeq : EqOn α (lRegularizedCurve S D T x Z) (Icc (0:ℝ) (Real.sqrt τ)) := by
    intro s hs
    exact congrArg (lRegularizedCurve S D T x Z) (hρid hs)
  have hα0 : α 0 = x := (hαeq ⟨le_rfl,Real.sqrt_nonneg τ⟩).trans (lRegularizedCurve_zero S T x Z)
  have hα1 : α (Real.sqrt τ) = y := (hαeq ⟨Real.sqrt_nonneg τ,le_rfl⟩).trans hend
  refine ⟨α,hα,hα0,hα1,?_⟩
  rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T α τ hτ.le]
  have heq : lRegularizedAction S T α 0 (Real.sqrt τ) =
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt τ) := by
    apply lRegularizedAction_congr
    intro s hs
    have hs' : s ∈ Ioo (0:ℝ) (Real.sqrt τ) := by
      simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hs
    exact hαeq ⟨hs'.1.le,hs'.2.le⟩
  rw [heq,← lLength_squareRootReparametrization_eq_lRegularizedAction S T (lRegularizedCurve S D T x Z) τ hτ.le]
  exact hcost.trans (congrArg (fun z => lCost S T x z τ) hend)

end DifferentialGeometry.RicciFlow.Perelman
end
end SmoothAttainment

section MetricAction

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.LGeometry.Cost

open DifferentialGeometry.Geometry.Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]

theorem reducedAction_eq_lLength
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M)) (T τ : ℝ) (γ : ℝ → M) :
    reducedAction S.metric T τ γ = lLength S T γ 0 τ := by
  unfold reducedAction lLength lDensity lSpeedSq DifferentialGeometry.Geometry.Metric.Defs.lVelocity
  congr 1
  funext s
  change Real.sqrt s * (_ + Real.sqrt _ ^ 2) = _
  rw [Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg _ _ _)]
  rfl

def isRegularizedAdmissible (γ : ℝ → M) : Prop :=
  ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 1 α ∧ squareRootReparametrization α = γ

theorem reducedLength_eq_lCost
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M)) (T τ : ℝ) (x y : M) :
    reducedLength S.metric T isRegularizedAdmissible x τ y = lCost S T x y τ := by
  unfold reducedLength lCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨γ,⟨α,hα,rfl⟩,h0,h1,hr⟩
    refine ⟨α,hα,?_,h1,?_⟩
    · simpa only [squareRootReparametrization,Real.sqrt_zero] using h0
    · rwa [reducedAction_eq_lLength] at hr
  · rintro ⟨α,hα,h0,h1,hr⟩
    refine ⟨squareRootReparametrization α,⟨α,hα,rfl⟩,?_,h1,?_⟩
    · simpa only [squareRootReparametrization,Real.sqrt_zero] using h0
    · rwa [reducedAction_eq_lLength]

variable [T2Space M] [CompactSpace M]

theorem exists_reducedAction_minimizer_of_regular_interval {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M)) (hS : IsSolutionOn S D)
    (T τ : ℝ) (hτ : 0 < τ) (hreg : Icc (T - τ) T ⊆ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ (Real.sqrt τ) = y) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ α ∧ α 0 = x ∧ α (Real.sqrt τ) = y ∧
      isRegularizedAdmissible (squareRootReparametrization α) ∧
      reducedAction S.metric T τ (squareRootReparametrization α) =
        reducedLength S.metric T isRegularizedAdmissible x τ y := by
  obtain ⟨α,hα,h0,h1,hmin⟩ := exists_contMDiff_lCost_minimizer S hS T τ hτ hreg x y α₀ hα₀ h₀ h₁
  refine ⟨α,hα,h0,h1,⟨α,hα.of_le (by simp),rfl⟩,?_⟩
  rw [reducedAction_eq_lLength,reducedLength_eq_lCost]
  exact hmin

end DifferentialGeometry.RicciFlow.Perelman.LGeometry.Cost
end
end MetricAction

