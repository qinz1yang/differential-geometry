module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.FunctionExtension
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary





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
    have h := Integration.Measure.riemannianVolumeMeasure_partialIsometry (I := I) (M := M) (J := J) (N := N)
      g gN (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE Φ (by simp)) hiso
    simpa only [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE, PartialDiffeomorph.symm, μ, μN] using h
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





end DifferentialGeometry.Analysis.Elliptic.WithBoundary
end
end


set_option autoImplicit false
noncomputable section
open DifferentialGeometry Set MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

local notation "D" =>
  (TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball :
    TopologicalSpace.Opens ℂ)
local notation "C" => DifferentialGeometry.Topology.ClosedCell 2
local instance CompactDiskStabilityTransport.instChartedSpaceEuclideanHalfSpaceOfNatNatClosedCell : ChartedSpace (EuclideanHalfSpace 2) C :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1
local instance CompactDiskStabilityTransport.instIsManifoldRealEuclideanSpaceFinOfNatNatEuclideanHalfSpaceModelWithCornersEuclideanHalfSpaceSomeENatTopClosedCell : IsManifold (𝓡∂ 2) ∞ C :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1
private local instance : MeasurableSpace C := borel C
private local instance : BorelSpace C := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary

theorem integral_stability_closedCell_pullback_of_compact_tests
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) D)
    (W : C^∞⟮𝓘(ℝ, ℂ), D; ℝ⟯)
    (hstable : ∀ f : D → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        0 ≤ ∫ z, g.inner z (gradFun g f z) (gradFun g f z) +
          W z * f z ^ 2 ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := D) g))
    (j : C → D)
    (hj : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ j)
    (himm : ∀ x : C,
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) j x))
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) D C ∞)
    (htarget : Φ.target = (𝓡∂ 2).interior C)
    (hinverse : ∀ x ∈ Φ.target, Φ.symm x = j x)
    (hinner : ∀ z ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      g.inner z v w = (g.pullback j hj himm).inner (Φ z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ z v)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ z w)) :
    let gAux := g.pullback j hj himm
    ∀ f : SmoothScalarDirichlet gAux,
      0 ≤ ∫ x, gAux.inner x (gradFun gAux f.toFun x) (gradFun gAux f.toFun x) +
        W (j x) * f.toFun x ^ 2
          ∂(riemannianVolumeMeasure (I := 𝓡∂ 2) (M := C) gAux) := by
  classical
  let gAux := g.pullback j hj himm
  change ∀ f : SmoothScalarDirichlet gAux,
    0 ≤ ∫ x, gAux.inner x (gradFun gAux f.toFun x) (gradFun gAux f.toFun x) +
      W (j x) * f.toFun x ^ 2
        ∂(riemannianVolumeMeasure (I := 𝓡∂ 2) (M := C) gAux)
  intro f
  have hft : tsupport f.toFun ⊆ Φ.target := by
    rw [htarget]
    exact f.interior_support
  obtain ⟨e, he, hec, heq, _hesupport, hes, _hezero⟩ :=
    _root_.PartialDiffeomorph.exists_contMDiff_extension_of_hasCompactSupport Φ
      f.smooth.contMDiffOn (HasCompactSupport.of_compactSpace f.toFun) hft
  have henergy := integral_dirichletEnergy_eq_of_partialIsometry
    (I := 𝓘(ℝ, ℂ)) (M := D) (J := 𝓡∂ 2) (N := C)
    (Φ := Φ) (j := j) (g := g) (gN := gAux) (hiso := hinner)
    (hj := fun x hx => (hinverse x hx).symm)
    (V := fun x => W x) (hV := W.contMDiff.continuous)
    (f := f.toFun) (hf := f.smooth) (hfs := hft)
    (e := e) (he := he) (heq := heq) (hes := hes)
  rw [← henergy]
  exact hstable e he hec

end DifferentialGeometry.Analysis.Elliptic.WithBoundary
