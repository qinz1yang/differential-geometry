import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SaddleSlabProof.Components
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SaddleSlabProof.Strip
import DifferentialGeometry.Topology.Manifold.ContMDiff.Interior
import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
import DifferentialGeometry.Topology.Morse.CriticalPoint
import DifferentialGeometry.Topology.Morse.HessianNaturality
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Bounds.Lattice
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm)

universe uN

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.SaddleSlabProof

variable {E H : Type} {N : Type uN} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  [T2Space N] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ N]

abbrev modelL (hdim : Module.finrank ℝ E = 2) : E ≃L[ℝ] MorseModel 2 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel, hdim])

abbrev modelJ (I : ModelWithCorners ℝ E H) (hdim : Module.finrank ℝ E = 2) :
    ModelWithCorners ℝ (MorseModel 2) H :=
  I.transContinuousLinearEquiv (modelL hdim)

omit [T2Space N] in
theorem chartHessianAt_modelJ (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : N} (hc : IsCriticalPointAt I f x) :
    chartHessianAt (fun y => f ((extChartAt (modelJ I hdim) x).symm y))
      (extChartAt (modelJ I hdim) x x) =
      (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)).comp
        (modelL hdim).symm.toLinearEquiv.toLinearMap := by
  set e := modelL hdim
  let g : E → ℝ := fun y => f ((extChartAt I x).symm y)
  let z := extChartAt I x x
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hg : ContDiffAt ℝ 2 g (e.symm (e z)) := by
    simpa only [e.symm_apply_apply] using
      (DifferentialGeometry.Manifold.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint I hf
        hx).of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hz : fderiv ℝ g (e.symm (e z)) = 0 := by
    rw [e.symm_apply_apply]
    have hd := DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint
      I (hf.mdifferentiableAt (by simp)) hx
    exact hd.symm.trans hc
  have hd := DifferentialGeometry.Morse.fderiv_fderiv_comp_at_critical hg
    e.symm.contDiff.contDiffAt hz
  ext v
  change (fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e z)) v v =
    (fderiv ℝ (fderiv ℝ g) z) (e.symm v) (e.symm v)
  rw [hd, e.symm.fderiv, e.symm_apply_apply]
  rfl

omit [T2Space N] in
theorem sigNeg_modelJ (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : N} (hc : IsCriticalPointAt I f x) :
    sigNeg (chartHessianAt (fun y => f ((extChartAt (modelJ I hdim) x).symm y))
      (extChartAt (modelJ I hdim) x x)) =
      sigNeg (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)) := by
  rw [chartHessianAt_modelJ hdim hf hc]
  exact QuadraticMap.Equivalent.sigNeg_eq
    ⟨(QuadraticMap.isometryEquivOfCompLinearEquiv _ (modelL hdim).symm.toLinearEquiv).symm⟩

omit [T2Space N] in
theorem isNondegenerate_modelJ (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : N} (hnd : IsNondegenerateCriticalPointAt I f x) :
    IsNondegenerateCriticalPointAt (modelJ I hdim) f x := by
  refine ⟨(isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f x).mpr hnd.1, ?_⟩
  rw [chartHessianAt_modelJ hdim hf hnd.1, QuadraticMap.associated_comp]
  have h := hnd.2
  convert! (LinearMap.separatingLeft_congr_iff
    (B := QuadraticMap.associated (R := ℝ)
      (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)))
    (modelL hdim).toLinearEquiv (modelL hdim).toLinearEquiv).mpr h using 1

omit [T2Space N] in
theorem morseStrip_of_data (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {p : N}
    (hnd : IsNondegenerateCriticalPointAt I f p)
    (huniq : ∀ x, f x ∈ Icc a b → IsCriticalPointAt I f x → x = p)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) : MorseStrip (modelJ I hdim) f a b where
  smooth := (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).mpr hf
  lt := hab
  compact := hcpt
  regular := fun x hx hc => hreg x hx
    ((isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f x).mp hc)
  nondegenerate := fun x hx hc => by
    have hxp := huniq x (Ioo_subset_Icc_self hx)
      ((isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f x).mp hc)
    subst hxp
    exact isNondegenerate_modelJ hdim hf hnd

omit [T2Space N] in
theorem exists_saddleChart (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {p : N}
    (hp : f p ∈ Ioo a b) (hnd : IsNondegenerateCriticalPointAt I f p)
    (hidx : sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y))
      (extChartAt I p p)) = 1)
    (huniq : ∀ x, f x ∈ Icc a b → IsCriticalPointAt I f x → x = p)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) :
    ∃ c : MorseNormalChart (modelJ I hdim) f p, c.k = 1 ∧
      c.χ '' Metric.ball 0 c.R' ⊆ f ⁻¹' Ioo a b := by
  have hS := morseStrip_of_data hdim hf hab hreg hnd huniq hcpt
  have hc : IsCriticalPointAt (modelJ I hdim) f p :=
    (isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f p).mpr hnd.1
  obtain ⟨c, -, -, hO⟩ := exists_morseNormalChart hS hp hc
    (isOpen_Ioo.preimage hf.continuous) hp one_pos
  refine ⟨c, ?_, hO⟩
  rw [← c.hkidx]
  unfold morseIndex hessianAt
  rw [sigNeg_modelJ hdim hf hnd.1]
  exact hidx

def chartWithRadius {n : ℕ} {H' : Type*} [TopologicalSpace H'] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {J : ModelWithCorners ℝ (Fin n → ℝ) H'}
    {f : M → ℝ} {p : M} (c : MorseNormalChart J f p) {r : ℝ} (hr : 0 < r) (hrR : 4 * r < c.R) :
    MorseNormalChart J f p :=
  { c with r₀ := r, hr₀ := hr, hr₀R := hrR }

theorem exists_strip_of_radius (hdim : Module.finrank ℝ E = 2) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {p : N}
    (hp : f p ∈ Ioo a b) (hnd : IsNondegenerateCriticalPointAt I f p)
    (huniq : ∀ x, f x ∈ Icc a b → IsCriticalPointAt I f x → x = p)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) (c : MorseNormalChart (modelJ I hdim) f p)
    (hck : c.k = 1) (hcO : c.χ '' Metric.ball 0 c.R' ⊆ f ⁻¹' Ioo a b) {r : ℝ} (hr : 0 < r)
    (hrR : 16 * r < c.R) (hra : a < f p - 2 * r ^ 2) (hrb : f p + 2 * r ^ 2 < b) :
    ∃ D : GradientLikeStrip (modelJ I hdim) f a b {p}, (ch D).k = 1 ∧ (ch D).r₀ = r ∧
      8 * (ch D).r₀ ≤ rmD D ∧ a < f p - 2 * eps D ∧ f p + 2 * eps D < b := by
  have hS := morseStrip_of_data hdim hf hab hreg hnd huniq hcpt
  set c' := chartWithRadius c hr (by linarith) with hc'
  have hcrit : ∀ x, x ∈ ({p} : Finset N) ↔
      f x ∈ Ioo a b ∧ IsCriticalPointAt (modelJ I hdim) f x := by
    intro x
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hp, (isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f x).mpr
        hnd.1⟩
    · rintro ⟨hx, hc⟩
      exact huniq x (Ioo_subset_Icc_self hx)
        ((isCriticalPointAt_transContinuousLinearEquiv_iff I (modelL hdim) f x).mp hc)
  let chart : ∀ q ∈ ({p} : Finset N), MorseNormalChart (modelJ I hdim) f q :=
    fun q hq => (Finset.mem_singleton.mp hq) ▸ c'
  have hchart : ∀ hq, chart p hq = c' := fun hq => rfl
  have hr₀ : ∀ q hq, 8 * (chart q hq).r₀ < (chart q hq).R := by
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    rw [hchart hq]
    change 8 * r < c.R
    linarith
  obtain ⟨D, hDc, hDrm⟩ := exists_gradientLikeStrip_of_charts hS {p} hcrit chart hr₀
    (fun q hq q' hq' hne => by
      obtain rfl := Finset.mem_singleton.mp hq
      obtain rfl := Finset.mem_singleton.mp hq'
      exact absurd rfl hne)
    (fun q hq => by
      obtain rfl := Finset.mem_singleton.mp hq
      rw [hchart hq]
      exact hcO)
  have hch : ch D = c'.halve (hr₀ p (Finset.mem_singleton_self p)) :=
    hDc p (Finset.mem_singleton_self p)
  have hrm : rmD D = c.R / 2 := hDrm p (Finset.mem_singleton_self p)
  have hr₀D : (ch D).r₀ = r := by rw [hch]; rfl
  have heps : eps D = r ^ 2 := by unfold eps; rw [hr₀D]
  refine ⟨D, by rw [hch]; exact hck, hr₀D, by rw [hr₀D, hrm]; linarith, by rw [heps]; exact hra,
    by rw [heps]; exact hrb⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert.SaddleSlabProof
