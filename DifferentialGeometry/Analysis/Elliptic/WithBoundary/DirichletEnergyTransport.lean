module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem integral_dirichletEnergy_eq_of_partialIsometry
    (Φ : PartialDiffeomorph I J M N ∞) (j : N → M)
    (g : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    (hiso : ∀ z ∈ Φ.source, ∀ v w : TangentSpace I z,
      g.inner z v w = gN.inner (Φ z) (mfderiv I J (Φ : M → N) z v)
        (mfderiv I J (Φ : M → N) z w))
    (hj : ∀ y ∈ Φ.target, j y = Φ.symm y)
    (V : M → ℝ) (hV : Continuous V)
    (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (hfs : tsupport f ⊆ Φ.target)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (heq : EqOn e (fun x => f (Φ x)) Φ.source)
    (hes : tsupport e ⊆ Φ.source) :
    (∫ x, (g.inner x (gradFun g e x) (gradFun g e x) + V x * e x ^ 2)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    ∫ y, (gN.inner y (gradFun gN f y) (gradFun gN f y) + V (j y) * f y ^ 2)
      ∂(riemannianVolumeMeasure (I := J) (M := N) gN) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let μN := riemannianVolumeMeasure (I := J) (M := N) gN
  let A : M → ℝ := fun x =>
    g.inner x (gradFun g e x) (gradFun g e x) + V x * e x ^ 2
  let B : N → ℝ := fun y =>
    gN.inner y (gradFun gN f y) (gradFun gN f y) + V (j y) * f y ^ 2
  change (∫ x, A x ∂μ) = ∫ y, B y ∂μN
  have hAΦ : ∀ z ∈ Φ.source, A z = B (Φ z) := by
    intro z hz
    have hφ : MDifferentiableAt I J (Φ : M → N) z := Φ.mdifferentiableAt (by simp) hz
    have hsurj : Function.Surjective (mfderiv I J (Φ : M → N) z) :=
      ((Φ.isLocalDiffeomorphAt (I := I) (J := J) (n := ∞) hz).mfderivToContinuousLinearEquiv
        (by simp)).surjective
    have hf' : MDifferentiableAt J 𝓘(ℝ, ℝ) f (Φ z) := hf.mdifferentiableAt (by simp)
    have hevent : e =ᶠ[𝓝 z] (fun x : M => f (Φ x)) :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz) heq
    have hgrad : gradFun g e z = gradFun g (fun x : M => f (Φ x)) z := by
      have hderiv : (mfderiv I 𝓘(ℝ, ℝ) e z : E →L[ℝ] ℝ) =
          mfderiv I 𝓘(ℝ, ℝ) (fun x : M => f (Φ x)) z := hevent.mfderiv_eq
      simp only [gradFun_def, hderiv]
    have hnorm : g.inner z (gradFun g e z) (gradFun g e z) =
        gN.inner (Φ z) (gradFun gN f (Φ z)) (gradFun gN f (Φ z)) := by
      have h1 : normGradSqFun g e z = normGradSqFun g (fun x : M => f (Φ x)) z := by
        simp only [normGradSqFun_def, hgrad]
      simpa only [normGradSqFun_def] using
        h1.trans (normGradSqFun_comp_of_pullback_inner g gN hφ (hiso z hz) hsurj hf')
    have hjz : j (Φ z) = z := by
      rw [hj (Φ z) (Φ.map_source' hz)]
      exact Φ.left_inv' hz
    have hez : e z = f (Φ z) := heq hz
    change g.inner z (gradFun g e z) (gradFun g e z) + V z * e z ^ 2 =
      gN.inner (Φ z) (gradFun gN f (Φ z)) (gradFun gN f (Φ z)) +
        V (j (Φ z)) * f (Φ z) ^ 2
    rw [hnorm, hjz, hez]
  have hAoff : ∀ z : M, z ∉ Φ.source → A z = 0 := by
    intro z hz
    have hzt : z ∉ tsupport e := fun h => hz (hes h)
    have hz0 : e z = 0 := image_eq_zero_of_notMem_tsupport hzt
    have hgrad0 : gradFun g e z = 0 := by
      by_contra hne
      exact hzt (support_gradFun_subset g e hne)
    change g.inner z (gradFun g e z) (gradFun g e z) + V z * e z ^ 2 = 0
    rw [hgrad0, hz0]
    simp
  have hBoff : ∀ y : N, y ∉ Φ.target → B y = 0 := by
    intro y hy
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hfs h))
    have hgrad0 : gradFun gN f y = 0 := by
      by_contra hne
      exact hy (hfs (support_gradFun_subset gN f hne))
    change gN.inner y (gradFun gN f y) (gradFun gN f y) + V (j y) * f y ^ 2 = 0
    rw [hgrad0, hfy]
    simp
  have hAcont : Continuous A := by
    have h1 : Continuous (normGradSqFun g e) := normGradSqFun_continuous (I := I) g he
    exact h1.add (hV.mul (he.continuous.pow 2))
  have hmeas : AEMeasurable Φ.symm (μN.restrict Φ.target) :=
    Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
  have hvol : μ.restrict Φ.source = Measure.map Φ.symm (μN.restrict Φ.target) := by
    have h := riemannianVolumeMeasure_partialIsometry (I := I) (M := M) (J := J) (N := N)
      g gN (PartialDiffeomorph.ofLE Φ (by simp)) hiso
    simpa only [PartialDiffeomorph.ofLE, PartialDiffeomorph.symm, μ, μN] using h
  calc
    (∫ x, A x ∂μ) = ∫ x in Φ.source, A x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hAoff).symm
    _ = ∫ x, A x ∂(Measure.map Φ.symm (μN.restrict Φ.target)) := by rw [hvol]
    _ = ∫ y, A (Φ.symm y) ∂(μN.restrict Φ.target) :=
      integral_map hmeas hAcont.aestronglyMeasurable
    _ = ∫ y in Φ.target, A (Φ.symm y) ∂μN := rfl
    _ = ∫ y in Φ.target, B y ∂μN := by
      refine setIntegral_congr_fun Φ.open_target.measurableSet ?_
      intro y hy
      have h := hAΦ (Φ.symm y) (Φ.map_target' hy)
      have hΦy : Φ (Φ.symm y) = y := Φ.right_inv' hy
      rw [hΦy] at h
      exact h
    _ = ∫ y, B y ∂μN := setIntegral_eq_integral_of_forall_compl_eq_zero hBoff

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry
