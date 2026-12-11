module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Integration.Lp.Multiplication
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
local instance instBorelSpaceMulLp : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M]

local instance isFiniteMeasureRiemannianVolumeMeasure
    (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma exists_phiSupBound
    (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, |((φ : M → ℝ) x)| ≤ C := by
  classical
  have hcont : Continuous (fun x : M => |((φ : M → ℝ) x)|) :=
    continuous_abs.comp φ.contMDiff.continuous
  have hCpt := (isCompact_univ (X := M)).image hcont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  have hxC : |((φ : M → ℝ) x)| ≤ C₀ := hC₀ ⟨x, Set.mem_univ _, rfl⟩
  exact hxC.trans (le_max_left _ _)

noncomputable def phiSupBound
    (φ : C^∞⟮I, M; ℝ⟯) : ℝ :=
  Classical.choose (exists_phiSupBound (I := I) (M := M) φ)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma phiSupBound_nonneg
    (φ : C^∞⟮I, M; ℝ⟯) :
    0 ≤ phiSupBound (I := I) (M := M) φ :=
  (Classical.choose_spec
    (exists_phiSupBound (I := I) (M := M) φ)).1

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma abs_phi_le_phiSupBound
    (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    |((φ : M → ℝ) x)| ≤ phiSupBound (I := I) (M := M) φ :=
  (Classical.choose_spec
    (exists_phiSupBound (I := I) (M := M) φ)).2 x

lemma memLp_phi_mul_lp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemLp (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact (MeasureTheory.Lp.memLp (MeasureTheory.continuousMapMulLp
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩ f)).ae_eq
    (MeasureTheory.continuousMapMulLp_apply_coeFn
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩ f)

noncomputable def smoothMulLpFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (memLp_phi_mul_lp (I := I) (M := M) g φ f).toLp _

lemma smoothMulLpFun_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (smoothMulLpFun (I := I) (M := M) g φ f :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) :=
  MemLp.coeFn_toLp _

theorem smoothMulLpFun_eq_continuousMapMulLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpFun (I := I) (M := M) g φ f =
      MeasureTheory.continuousMapMulLp
        (riemannianVolumeMeasure (I := I) (M := M) g)
        ⟨φ, φ.contMDiff.continuous⟩ f := by
  apply MeasureTheory.Lp.ext
  filter_upwards [smoothMulLpFun_coeFn (I := I) (M := M) g φ f,
    MeasureTheory.continuousMapMulLp_apply_coeFn
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩ f] with x hφ hgen
  rw [hφ, hgen]
  rfl

theorem smoothMulLpFun_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f₁ f₂ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpFun (I := I) (M := M) g φ (f₁ + f₂) =
      smoothMulLpFun (I := I) (M := M) g φ f₁ +
        smoothMulLpFun (I := I) (M := M) g φ f₂ := by
  rw [smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ (f₁ + f₂),
    smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f₁,
    smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f₂]
  exact map_add (MeasureTheory.continuousMapMulLp
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩) f₁ f₂

theorem smoothMulLpFun_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpFun (I := I) (M := M) g φ (c • f) =
      c • smoothMulLpFun (I := I) (M := M) g φ f := by
  rw [smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ (c • f),
    smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f]
  exact map_smul (MeasureTheory.continuousMapMulLp
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩) c f

noncomputable def smoothMulLpLin
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun f := smoothMulLpFun (I := I) (M := M) g φ f
  map_add' f₁ f₂ := smoothMulLpFun_add (I := I) (M := M) g φ f₁ f₂
  map_smul' c f := smoothMulLpFun_smul (I := I) (M := M) g φ c f

@[simp] lemma smoothMulLpLin_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpLin (I := I) (M := M) g φ f =
      smoothMulLpFun (I := I) (M := M) g φ f := rfl

theorem smoothMulLpLin_eq_continuousMapMulLp_toLinearMap
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    smoothMulLpLin (I := I) (M := M) g φ =
      (MeasureTheory.continuousMapMulLp
        (riemannianVolumeMeasure (I := I) (M := M) g)
        ⟨φ, φ.contMDiff.continuous⟩).toLinearMap := by
  apply LinearMap.ext
  intro f
  rw [smoothMulLpLin_apply]
  exact smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f

theorem norm_smoothMulLpFun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖smoothMulLpFun (I := I) (M := M) g φ f‖ ≤
      phiSupBound (I := I) (M := M) φ * ‖f‖ := by
  rw [smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f]
  exact MeasureTheory.norm_continuousMapMulLp_apply_le_of_bound
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩
    (abs_phi_le_phiSupBound (I := I) (M := M) φ) f

theorem smoothMulLpFun_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x : M, |((φ : M → ℝ) x)| ≤ C) ∧
      ∀ (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)),
        ‖smoothMulLpFun (I := I) (M := M) g φ f‖ ≤ C * ‖f‖ :=
  ⟨phiSupBound (I := I) (M := M) φ,
    phiSupBound_nonneg (I := I) (M := M) φ,
    abs_phi_le_phiSupBound (I := I) (M := M) φ,
    norm_smoothMulLpFun_le (I := I) (M := M) g φ⟩

noncomputable def smoothMulLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (smoothMulLpLin (I := I) (M := M) g φ).mkContinuous
    (phiSupBound (I := I) (M := M) φ)
    (fun f => norm_smoothMulLpFun_le (I := I) (M := M) g φ f)

@[simp] lemma smoothMulLp_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLp (I := I) (M := M) g φ f =
      smoothMulLpFun (I := I) (M := M) g φ f := rfl

theorem smoothMulLp_eq_continuousMapMulLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    smoothMulLp (I := I) (M := M) g φ =
      MeasureTheory.continuousMapMulLp
        (riemannianVolumeMeasure (I := I) (M := M) g)
        ⟨φ, φ.contMDiff.continuous⟩ := by
  apply ContinuousLinearMap.ext
  intro f
  rw [smoothMulLp_apply]
  exact smoothMulLpFun_eq_continuousMapMulLp (I := I) (M := M) g φ f

theorem smoothMulLp_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x : M, |((φ : M → ℝ) x)| ≤ C) ∧
      ‖smoothMulLp (I := I) (M := M) g φ‖ ≤ C := by
  refine ⟨phiSupBound (I := I) (M := M) φ,
    phiSupBound_nonneg (I := I) (M := M) φ,
    abs_phi_le_phiSupBound (I := I) (M := M) φ, ?_⟩
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ]
  exact ContinuousLinearMap.opNorm_le_bound _
    (phiSupBound_nonneg (I := I) (M := M) φ)
    (fun f => MeasureTheory.norm_continuousMapMulLp_apply_le_of_bound
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩
      (abs_phi_le_phiSupBound (I := I) (M := M) φ) f)

theorem smoothMulLp_apply_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (smoothMulLp (I := I) (M := M) g φ f :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ]
  exact MeasureTheory.continuousMapMulLp_apply_coeFn
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩ f

theorem smoothMulLp_injective
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g), φ x ≠ 0) :
    Function.Injective (smoothMulLp (I := I) (M := M) g φ) := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ]
  exact MeasureTheory.continuousMapMulLp_injective
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩ hφ

theorem norm_smoothMulLp_le_of_bound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ x : M, |φ x| ≤ C) :
    ‖smoothMulLp (I := I) (M := M) g φ‖ ≤ C := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ]
  exact ContinuousLinearMap.opNorm_le_bound _ hC
    (fun f => MeasureTheory.norm_continuousMapMulLp_apply_le_of_bound
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩ hφ f)

private theorem dist_smoothMulLp_le_continuousMap_dist
    (g : SmoothRiemannianMetric I M) (φ ψ : C^∞⟮I, M; ℝ⟯) :
    dist (smoothMulLp (I := I) (M := M) g φ)
        (smoothMulLp (I := I) (M := M) g ψ) ≤
      dist (⟨φ, φ.contMDiff.continuous⟩ : C(M, ℝ))
        (⟨ψ, ψ.contMDiff.continuous⟩ : C(M, ℝ)) := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ,
    smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g ψ]
  exact MeasureTheory.dist_continuousMapMulLp_le
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩ ⟨ψ, ψ.contMDiff.continuous⟩

theorem continuousOn_smoothMulLp_apply
    (g : SmoothRiemannianMetric I M) {K : Set ℝ}
    (φ : ℝ → C^∞⟮I, M; ℝ⟯)
    (hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2)
      (K ×ˢ (Set.univ : Set M)))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContinuousOn f K) :
    ContinuousOn (fun t => smoothMulLp (I := I) (M := M) g (φ t) (f t)) K := by
  let Φ : ℝ → C(M, ℝ) := fun t => ⟨φ t, (φ t).contMDiff.continuous⟩
  have hΦ : ContinuousOn Φ K := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    change ContinuousOn (fun p : ℝ × M => φ p.1 p.2)
      (K ×ˢ (Set.univ : Set M))
    exact hφ
  have hmul : ContinuousOn
      (fun t => smoothMulLp (I := I) (M := M) g (φ t)) K := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousOn_iff.mp hΦ) t ht ε hε
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    exact (dist_smoothMulLp_le_continuousMap_dist
      (I := I) (M := M) g (φ s) (φ t)).trans_lt (hclose s hs hst)
  exact hmul.clm_apply hf

theorem smoothMulLp_mul
    (g : SmoothRiemannianMetric I M) (φ ψ : C^∞⟮I, M; ℝ⟯) :
    (smoothMulLp (I := I) (M := M) g φ).comp
        (smoothMulLp (I := I) (M := M) g ψ) =
      smoothMulLp (I := I) (M := M) g (φ * ψ) := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g φ,
    smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g ψ,
    smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g (φ * ψ)]
  change (MeasureTheory.continuousMapMulLp
      (riemannianVolumeMeasure (I := I) (M := M) g)
      ⟨φ, φ.contMDiff.continuous⟩).comp
      (MeasureTheory.continuousMapMulLp
        (riemannianVolumeMeasure (I := I) (M := M) g)
        ⟨ψ, ψ.contMDiff.continuous⟩) =
    MeasureTheory.continuousMapMulLp
      (riemannianVolumeMeasure (I := I) (M := M) g)
      (⟨φ, φ.contMDiff.continuous⟩ * ⟨ψ, ψ.contMDiff.continuous⟩)
  exact MeasureTheory.continuousMapMulLp_mul
    (riemannianVolumeMeasure (I := I) (M := M) g)
    ⟨φ, φ.contMDiff.continuous⟩ ⟨ψ, ψ.contMDiff.continuous⟩

@[simp] theorem smoothMulLp_one
    (g : SmoothRiemannianMetric I M) :
    smoothMulLp (I := I) (M := M) g 1 =
      ContinuousLinearMap.id ℝ
        (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
  rw [smoothMulLp_eq_continuousMapMulLp (I := I) (M := M) g 1]
  exact MeasureTheory.continuousMapMulLp_one
    (riemannianVolumeMeasure (I := I) (M := M) g)



end DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar

end
