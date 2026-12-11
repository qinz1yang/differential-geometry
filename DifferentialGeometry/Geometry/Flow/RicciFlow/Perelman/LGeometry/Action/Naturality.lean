module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
public import DifferentialGeometry.Geometry.Metric.WeightedLength

public section

set_option autoImplicit false


namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry

universe uM uN uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

section Pullback

variable [SigmaCompactSpace M]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]

omit [SigmaCompactSpace M] in
theorem lDensity_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (alpha : Real → M) (s : Real) :
    lDensity (solutionOnPullback (I := I) S Φ) T alpha s =
      lDensity S T (fun r => Φ (alpha r)) s := by
  unfold lDensity lSpeedSq
  rw [scalar_pullback (I := I) S Φ]
  rw [show (solutionOnPullback (I := I) S Φ).metric (T - s) =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric (T - s)) Φ from rfl]
  exact weightedDensity_pullback (g := fun t => S.metric (T - t))
    Φ (fun t x => S.scalar (T - t) x) alpha s

omit [SigmaCompactSpace M] in
theorem lLength_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (alpha : Real → M) (a b : Real) :
    lLength (solutionOnPullback (I := I) S Φ) T alpha a b =
      lLength S T (fun r => Φ (alpha r)) a b := by
  unfold lLength
  rw [show (∫ s in a..b, lDensity (solutionOnPullback (I := I) S Φ) T alpha s) =
      ∫ s in a..b, weightedDensity
        (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric (T - t)) Φ)
        (fun t x => S.scalar (T - t) (Φ x)) alpha s from by
    apply intervalIntegral.integral_congr
    intro s _
    rw [lDensity_pullback S Φ T alpha s]
    change weightedDensity (fun t => S.metric (T - t))
        (fun t x => S.scalar (T - t) x) (Φ ∘ alpha) s =
      weightedDensity (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric (T - t)) Φ)
        (fun t x => S.scalar (T - t) (Φ x)) alpha s
    exact (weightedDensity_pullback (g := fun t => S.metric (T - t))
      Φ (fun t x => S.scalar (T - t) x) alpha s).symm]
  change weightedLength (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric (T - t)) Φ)
      (fun t x => S.scalar (T - t) (Φ x)) alpha a b =
    weightedLength (fun t => S.metric (T - t))
      (fun t x => S.scalar (T - t) x) (Φ ∘ alpha) a b
  exact weightedLength_pullback (g := fun t => S.metric (T - t))
    Φ (fun t x => S.scalar (T - t) x) alpha a b

end Pullback

theorem lDensity_restrictOpen
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U : TopologicalSpace.Opens M)
    (T : Real) (gamma : Real → U) (s : Real) :
    lDensity (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := I) S U) T gamma s =
      lDensity S T (fun r => (gamma r : M)) s := by
  unfold lDensity lSpeedSq
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.scalar_restrictOpen]
  exact weightedDensity_restrictOpen (g := fun t => S.metric (T - t))
    (f := fun t x => S.scalar (T - t) x) U gamma s

theorem lLength_restrictOpen
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U : TopologicalSpace.Opens M)
    (T : Real) (gamma : Real → U) (a b : Real) :
    lLength (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := I) S U) T gamma a b =
      lLength S T (fun s => (gamma s : M)) a b := by
  unfold lLength
  rw [show (∫ s in a..b,
      lDensity (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := I) S U) T gamma s) =
      ∫ s in a..b, weightedDensity (fun t => (S.metric (T - t)).restrictOpen U)
        (fun t x => S.scalar (T - t) (x : M)) gamma s from by
    apply intervalIntegral.integral_congr
    intro s _
    rw [lDensity_restrictOpen S U T gamma s]
    change weightedDensity (fun t => S.metric (T - t))
        (fun t x => S.scalar (T - t) x) (fun r => (gamma r : M)) s =
      weightedDensity (fun t => (S.metric (T - t)).restrictOpen U)
        (fun t x => S.scalar (T - t) (x : M)) gamma s
    exact (weightedDensity_restrictOpen (g := fun t => S.metric (T - t))
      (f := fun t x => S.scalar (T - t) x) U gamma s).symm]
  change weightedLength (fun t => (S.metric (T - t)).restrictOpen U)
      (fun t x => S.scalar (T - t) (x : M)) gamma a b =
    weightedLength (fun t => S.metric (T - t))
      (fun t x => S.scalar (T - t) x) (fun r => (gamma r : M)) a b
  exact weightedLength_restrictOpen (g := fun t => S.metric (T - t))
    (f := fun t x => S.scalar (T - t) x) U gamma a b

section CrossModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N]

theorem lDensity_pullback_cross
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (s : ℝ) :
    lDensity (S.pullback Φ) T alpha s =
      lDensity S T (fun r => Φ (alpha r)) s := by
  unfold lDensity lSpeedSq
  rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar]
  rw [show (S.pullback Φ).metric (T - s) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric (T - s)) Φ from rfl]
  exact weightedDensity_pullback_cross (M := M)
    (g := fun t => S.metric (T - t))
    Φ (fun t x => S.scalar (T - t) x) alpha s

theorem lLength_pullback_cross
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (a b : ℝ) :
    lLength (S.pullback Φ) T alpha a b =
      lLength S T (fun r => Φ (alpha r)) a b := by
  unfold lLength
  rw [show (∫ s in a..b, lDensity (S.pullback Φ) T alpha s) =
      ∫ s in a..b, weightedDensity
        (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric (T - t)) Φ)
        (fun t x => S.scalar (T - t) (Φ x)) alpha s from by
    apply intervalIntegral.integral_congr
    intro s _
    rw [lDensity_pullback_cross S Φ T alpha s]
    change weightedDensity (fun t => S.metric (T - t))
        (fun t x => S.scalar (T - t) x) (Φ ∘ alpha) s =
      weightedDensity (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric (T - t)) Φ)
        (fun t x => S.scalar (T - t) (Φ x)) alpha s
    exact (weightedDensity_pullback_cross (M := M)
      (g := fun t => S.metric (T - t))
      Φ (fun t x => S.scalar (T - t) x) alpha s).symm]
  change weightedLength (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric (T - t)) Φ)
      (fun t x => S.scalar (T - t) (Φ x)) alpha a b =
    weightedLength (fun t => S.metric (T - t))
      (fun t x => S.scalar (T - t) x) (Φ ∘ alpha) a b
  exact weightedLength_pullback_cross (M := M)
    (g := fun t => S.metric (T - t))
    Φ (fun t x => S.scalar (T - t) x) alpha a b

end CrossModel

end DifferentialGeometry.RicciFlow.Perelman


namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space M] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRegularizedLagrangian_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (s : ℝ) :
    lRegularizedLagrangian (S.pullback Phi) T alpha s =
      lRegularizedLagrangian S T (Phi ∘ alpha) s := by
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ alpha) s =
      mfderiv I J Phi (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
    change (mfderiv 𝓘(ℝ, ℝ) J (Phi ∘ alpha) s) 1 = _
    rw [Phi.mfderiv_comp (by decide)]
    rfl
  simp only [lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar, hvel]
  congr 1

theorem lRegularizedAction_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (a b : ℝ) :
    lRegularizedAction (S.pullback Phi) T alpha a b =
      lRegularizedAction S T (Phi ∘ alpha) a b := by
  unfold lRegularizedAction
  congr 1
  funext s
  exact lRegularizedLagrangian_pullback S Phi T alpha s

theorem lRegularizedCostC1_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T a b : ℝ) (x y : M) :
    lRegularizedCostC1 (S.pullback Phi) T a b x y =
      lRegularizedCostC1 S T a b (Phi x) (Phi y) := by
  unfold lRegularizedCostC1
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi ∘ alpha, (Phi.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · exact congrArg Phi hstart
    · exact congrArg Phi hend
    · rw [← lRegularizedAction_pullback S Phi]
      exact hact
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi.symm ∘ alpha, (Phi.symm.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hstart
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hend
    · rw [lRegularizedAction_pullback S Phi]
      have heq : Phi ∘ (Phi.symm ∘ alpha) = alpha := by
        funext s
        exact Phi.apply_symm_apply (alpha s)
      rw [heq]
      exact hact

theorem lCost_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (x y : M) (tau : ℝ) :
    lCost (S.pullback Phi) T x y tau = lCost S T (Phi x) (Phi y) tau := by
  have hlength (alpha : ℝ → M) (a b : ℝ) :
      lLength (S.pullback Phi) T alpha a b =
        lLength S T (Phi ∘ alpha) a b := by
    unfold lLength
    congr 1
    funext s
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ alpha) s =
        mfderiv I J Phi (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
      change (mfderiv 𝓘(ℝ, ℝ) J (Phi ∘ alpha) s) 1 = _
      rw [Phi.mfderiv_comp (by decide)]
      rfl
    simp only [lDensity, lSpeedSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar, hvel]
    congr 2
  unfold lCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi ∘ alpha, (Phi.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · exact congrArg Phi hstart
    · exact congrArg Phi hend
    · rw [show squareRootReparametrization (Phi ∘ alpha) =
        Phi ∘ squareRootReparametrization alpha from rfl, ← hlength]
      exact hact
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi.symm ∘ alpha, (Phi.symm.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hstart
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hend
    · rw [hlength]
      have heq : Phi ∘ squareRootReparametrization (Phi.symm ∘ alpha) =
          squareRootReparametrization alpha := by
        funext s
        exact Phi.apply_symm_apply _
      rw [heq]
      exact hact

end DifferentialGeometry.RicciFlow.Perelman

end
