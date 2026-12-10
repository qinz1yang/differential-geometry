module

public import DifferentialGeometry.Analysis.Integration.Lp.Composition
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

section

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

theorem duhamel_transport (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (D : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s b) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s a))
    (Dh : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (b + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)))
    (hD : (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))).comp Dh =
      D.comp (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show b ≤ b + 2 by linarith))))
    (u₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (b + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s b)) T) :
    let U := maximalRegularityDuhamelVectorField hT u₀ F
    let Lb := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := r) (s := s) b)
    let La := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := r) (s := s) a)
    let G := D.compLpL 2 (timeMeasure T) F +
      (D.comp Lb - La.comp Dh).compLpL 2 (timeMeasure T) U
    Dh.compLpL 2 (timeMeasure T) U =
        maximalRegularityDuhamelVectorField hT (Dh u₀) G ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (maximalRegularityDuhamelVectorMap hT (Dh u₀) G).toFun t =
          D ((maximalRegularityDuhamelVectorMap hT u₀ F).toFun t) := by
  dsimp only
  let U := maximalRegularityDuhamelVectorField hT u₀ F
  let u := maximalRegularityDuhamelVectorMap hT u₀ F
  let Lb := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := r) (s := s) b)
  let La := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := r) (s := s) a)
  let Jb := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := r) (s := s) (show b ≤ b + 2 by linarith))
  let Ja := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))
  let V := Dh.compLpL 2 (timeMeasure T) U
  let G := D.compLpL 2 (timeMeasure T) F +
    (D.comp Lb - La.comp Dh).compLpL 2 (timeMeasure T) U
  obtain ⟨v, hvi, hv, hvd⟩ := exists_timeH1_comp_clm D u
  have hvL2 : v.toFunL2 = D.compLpL 2 (timeMeasure T) u.toFunL2 := by
    apply Lp.ext
    filter_upwards [coeFn_ofContinuousOn v.continuousOn_toFun,
      D.coeFn_compLpL u.toFunL2, coeFn_ofContinuousOn u.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with t hvt hDt hut ht
    change v.toFunL2 t = v.toFun t at hvt
    change u.toFunL2 t = u.toFun t at hut
    rw [hvt, hDt, hut, hv t ht]
  have hderiv : v.deriv = D.compLpL 2 (timeMeasure T) u.deriv :=
    Lp.ext (hvd.trans (D.coeFn_compLpL u.deriv).symm)
  have htrace : timeH1.trace0 _ T v = Ja (Dh u₀) := by
    change v.initial = Ja (Dh u₀)
    rw [hvi]
    have hinit : u.initial = Jb u₀ := maximalRegularityDuhamelVectorMap_trace0 hT u₀ F
    rw [hinit]
    exact (congrArg (fun L => L u₀) hD).symm
  have hlink : Ja.compLpL 2 (timeMeasure T) V = v.toFunL2 := by
    rw [hvL2]
    change Ja.compLpL 2 (timeMeasure T) (Dh.compLpL 2 (timeMeasure T) U) = _
    rw [← ContinuousLinearMap.compLpL_comp_apply, hD,
      ContinuousLinearMap.compLpL_comp_apply]
    rw [show Jb.compLpL 2 (timeMeasure T) U = u.toFunL2 from
      maximalRegularityDuhamelVectorField_toFunL2 hT hc u₀ F]
  have heq : timeH1.timeDeriv _ T v = La.compLpL 2 (timeMeasure T) V + G := by
    change v.deriv = _
    rw [hderiv]
    have hu : u.deriv = Lb.compLpL 2 (timeMeasure T) U + F :=
      maximalRegularityDuhamelVectorMap_timeDeriv_eq hT hc u₀ F
    rw [hu, map_add]
    have hcomm : (D.comp Lb - La.comp Dh).compLpL 2 (timeMeasure T) U =
        D.compLpL 2 (timeMeasure T) (Lb.compLpL 2 (timeMeasure T) U) -
          La.compLpL 2 (timeMeasure T) V := by
      rw [ContinuousLinearMap.sub_compLpL_apply,
        ContinuousLinearMap.compLpL_comp_apply,
        ContinuousLinearMap.compLpL_comp_apply]
    change _ = La.compLpL 2 (timeMeasure T) V +
      (D.compLpL 2 (timeMeasure T) F + _)
    rw [hcomm]
    abel
  obtain ⟨hV, hvEq⟩ := strongPair_eq_duhamel_vector hT hc (Dh u₀) G v V
    htrace hlink heq
  exact ⟨hV, fun t ht => hvEq ▸ hv t ht⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end

section

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

theorem duhamel_vector_comp_zero_eq (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (D : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s b) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s a))
    (Dh : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (b + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)))
    (hD : (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))).comp Dh =
      D.comp (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show b ≤ b + 2 by linarith))))
    (F : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s b)) T) :
    let U := maximalRegularityDuhamelVectorField hT 0 F
    let Lb := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := r) (s := s) b)
    let La := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := r) (s := s) a)
    let G := D.compLpL 2 (timeMeasure T) F +
      (D.comp Lb - La.comp Dh).compLpL 2 (timeMeasure T) U
    Dh.compLpL 2 (timeMeasure T) U =
        maximalRegularityDuhamelVectorField hT 0 G ∧
      (maximalRegularityDuhamelVectorMap hT 0 G).initial = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (maximalRegularityDuhamelVectorMap hT 0 G).toFun t =
          D ((maximalRegularityDuhamelVectorMap hT 0 F).toFun t) := by
  intro U Lb La G
  have h := duhamel_transport hT hc D Dh hD 0 F
  dsimp only at h
  rw [map_zero] at h
  refine ⟨h.1, ?_, h.2⟩
  have htrace := maximalRegularityDuhamelVectorMap_trace0 hT
    (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2))) G
  simpa only [timeH1.trace0_apply, map_zero] using htrace

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev MaximalRegularity

variable {ι : Type*} [Fintype ι]

def parameterDerivativeDuhamelForcing
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T) :
    timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T :=
    let D := (AddCircle.parameterDerivativeHsPi (ι := ι) g n).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))))
    let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
      ((AddCircle.parameterDerivativeHsPi (ι := ι) g (n + 2)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2))))
    let U := maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((n + 1 : ℕ) : ℝ)) hT 0 F
    let L₁ := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((n + 1 : ℕ) : ℝ))
    let L₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
    D.compLpL 2 (timeMeasure T) F +
      (D.comp L₁ - L₀.comp Dh).compLpL 2 (timeMeasure T) U

theorem parameterDerivative_duhamel_vector_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T) :
    let D := (AddCircle.parameterDerivativeHsPi (ι := ι) g n).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))))
    let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
      ((AddCircle.parameterDerivativeHsPi (ι := ι) g (n + 2)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2))))
    let U := maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0)
      (a := ((n + 1 : ℕ) : ℝ)) hT 0 F
    let G := parameterDerivativeDuhamelForcing g n hT F
    Dh.compLpL 2 (timeMeasure T) U =
        maximalRegularityDuhamelVectorField (g := g) (r := 0) (s := 0) (a := n) hT 0 G ∧
      (maximalRegularityDuhamelVectorMap (g := g) (r := 0) (s := 0) (a := n) hT 0 G).initial = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (maximalRegularityDuhamelVectorMap (g := g) (r := 0) (s := 0) (a := n) hT 0 G).toFun t =
          D ((maximalRegularityDuhamelVectorMap (g := g) (r := 0) (s := 0)
            (a := ((n + 1 : ℕ) : ℝ)) hT 0 F).toFun t) := by
  intro D Dh U G
  have hc := DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  apply duhamel_vector_comp_zero_eq (ι := ι) (E := ℝ) (H := ℝ)
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0)
    (a := n) (b := ((n + 1 : ℕ) : ℝ)) hT hc D Dh
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro i
  simp only [D, Dh, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.piLpMap_apply, AddCircle.parameterDerivativeHsPi_apply]
  rw [← Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply, ← Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  have hi := AddCircle.parameterDerivativeHs_tensorHsInclusion g
    (show n ≤ n + 2 by omega)
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2) (f i))
  rw [← Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hi
  exact hi.symm

section
open DifferentialGeometry.Analysis.Spectral

def parameterSecondDerivativeDuhamelForcing
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 : ℕ) : ℝ))) T) :
    timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T :=
  let D := (AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n).comp
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))))
  let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
    (AddCircle.parameterSecondDerivativeHsPi (ι := ι) g (n + 2))
  let U := maximalRegularityDuhamelVectorField hT 0 F
  let Lh := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((n + 2 : ℕ) : ℝ))
  let Ll := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
  D.compLpL 2 (timeMeasure T) F + (D.comp Lh - Ll.comp Dh).compLpL 2 (timeMeasure T) U

theorem parameterSecondDerivative_duhamel_vector_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 : ℕ) : ℝ))) T) :
    let D := (AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n).comp
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))))
    let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)))).comp
      (AddCircle.parameterSecondDerivativeHsPi (ι := ι) g (n + 2))
    let U := maximalRegularityDuhamelVectorField hT 0 F
    let G := parameterSecondDerivativeDuhamelForcing g n hT F
    Dh.compLpL 2 (timeMeasure T) U = maximalRegularityDuhamelVectorField hT 0 G ∧
      (maximalRegularityDuhamelVectorMap hT 0 G).initial = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (maximalRegularityDuhamelVectorMap hT 0 G).toFun t =
          D ((maximalRegularityDuhamelVectorMap hT 0 F).toFun t) := by
  intro D Dh U G
  apply duhamel_vector_comp_zero_eq hT (tensorResolventL2_isCompactOperator g 0 0) D Dh
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  simp only [D, Dh, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.piLpMap_apply, AddCircle.parameterSecondDerivativeHsPi_apply]
  rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  have hi := AddCircle.parameterSecondDerivativeHs_tensorHsInclusion g
    (show n ≤ n + 2 by omega) (u i)
  rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  exact hi.symm

end

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
