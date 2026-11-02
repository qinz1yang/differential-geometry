import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.PiLp
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ScalarJets
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.SmoothData
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleContractionRadius
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.ShiftedCoefficients
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzModulus
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.PairedSmallness
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Duhamel.Smoothing
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.OpenSubtype
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.LpInclusion
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTimeCompositionContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TranslatedComposition
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleParameterNorm
import DifferentialGeometry.Geometry.Connection.LeviCivita.AddCircle
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.Euclidean
import DifferentialGeometry.Geometry.Connection.ProductAlongCurve
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import DifferentialGeometry.Geometry.Metric.AddCircle
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Topology.Compactness.TimeInterval
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Geometry.Metric.ProductGraph

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def graph (f : CurveMap F) : CurveMap (AddCircle (1 : ℝ) × F) :=
  fun z t => (z, f z t)

theorem X_graph (f : CurveMap F) (x t : ℝ)
    (hf : DifferentiableAt ℝ (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) :
    (graph f).X (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) x t =
      (AddCircle.parameterTangent (x : AddCircle (1 : ℝ)),
        deriv (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) := by
  unfold CurveMap.X CurveMap.lift graph
  rw [ProductGraph.graph_mfderiv (I := 𝓘(ℝ, ℝ))
    (β := fun x : ℝ => (x : AddCircle (1 : ℝ)))
    (f := fun x t => f (x : AddCircle (1 : ℝ)) t) x t
    (AddCircle.contMDiff_coe.mdifferentiableAt (by simp)) hf]
  rw [AddCircle.parameterTangent_coe]
  rfl

theorem graph_immersedOn (f : CurveMap F) (J : Set ℝ)
    (hf : ∀ x t, t ∈ J →
      DifferentiableAt ℝ (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) :
    (graph f).ImmersedOn (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) J := by
  intro x t ht hzero
  rw [X_graph f x t (hf x t ht)] at hzero
  exact AddCircle.parameterTangent_ne_zero _ (congrArg Prod.fst hzero)

theorem velocity_graph (f : CurveMap F) (J : Set ℝ) (x t : ℝ)
    (hJ : UniqueDiffWithinAt ℝ J t)
    (hf : DifferentiableWithinAt ℝ (f (x : AddCircle (1 : ℝ))) J t) :
    (graph f).velocity (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) J x t =
      (0, derivWithin (f (x : AddCircle (1 : ℝ))) J t) := by
  unfold CurveMap.velocity CurveMap.lift graph
  rw [ProductGraph.graph_mfderivWithin (I := 𝓘(ℝ, ℝ))
    (β := fun x : ℝ => (x : AddCircle (1 : ℝ)))
    (f := fun x t => f (x : AddCircle (1 : ℝ)) t) J x t hJ hf]
  rfl

end

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem speed_graph_sq (f : CurveMap F) (x t : ℝ)
    (hf : DifferentiableAt ℝ (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) :
    ((graph f).speed (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F))) x t) ^ 2 =
      1 + ‖deriv (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x‖ ^ 2 := by
  let β : ℝ → AddCircle (1 : ℝ) := fun y => (y : AddCircle (1 : ℝ))
  let f' : ℝ → ℝ → F := fun y s => f (y : AddCircle (1 : ℝ)) s
  have hX : (graph f).X (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) x t =
      ProductGraph.graphTangent β f' x t := by
    rw [X_graph f x t hf]
    unfold ProductGraph.graphTangent ProductGraph.graphBaseTangent β
    rw [AddCircle.parameterTangent_coe]
    rfl
  have hspeed : (graph f).speed
      (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F))) x t =
        ProductGraph.graphSpeed AddCircle.flatMetric β f' x t := by
    unfold CurveMap.speed ProductGraph.graphSpeed
    rw [hX]
    rfl
  have hbase : ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β x =
      AddCircle.parameterTangent (x : AddCircle (1 : ℝ)) := by
    unfold ProductGraph.graphBaseTangent β
    exact (AddCircle.parameterTangent_coe x).symm
  rw [hspeed, ProductGraph.graph_speed_sq, hbase,
    AddCircle.flatMetric_parameterTangent_unit]

theorem Dx_X_graph (f : CurveMap F) (t x : ℝ)
    (hf : ContDiffAt ℝ 2 (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) :
    (graph f).Dx (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F)))
      (graph f).X x t =
        (0, deriv (deriv (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t)) x) := by
  let β : ℝ → AddCircle (1 : ℝ) := fun y => (y : AddCircle (1 : ℝ))
  let f' : ℝ → ℝ → F := fun y s => f (y : AddCircle (1 : ℝ)) s
  have hX : ∀ᶠ y in 𝓝 x,
      (graph f).X (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) y t =
        ProductGraph.graphTangent β f' y t := by
    filter_upwards [hf.eventually (by decide)] with y hy
    rw [X_graph f y t (hy.differentiableAt (by decide))]
    unfold ProductGraph.graphTangent ProductGraph.graphBaseTangent β f'
    rw [AddCircle.parameterTangent_coe]
    rfl
  have hXb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun y : ℝ => (⟨β y, ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β y⟩ :
        TangentBundle 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))) x := by
    have hcircle : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
        (fun y : ℝ => (⟨β y, AddCircle.parameterTangent (β y)⟩ :
          TangentBundle 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))) x :=
      (AddCircle.contMDiff_parameterTangent.comp AddCircle.contMDiff_coe).mdifferentiableAt
        (by decide)
    convert hcircle using 1
    funext y
    unfold ProductGraph.graphBaseTangent β
    exact congrArg (fun v => (⟨(y : AddCircle (1 : ℝ)), v⟩ :
      TangentBundle 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))) (AddCircle.parameterTangent_coe y).symm
  have hXf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F).tangent
      (fun y : ℝ => (⟨f' y t, deriv (fun z : ℝ => f' z t) y⟩ :
          TangentBundle 𝓘(ℝ, F) F)) x := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨(hf.differentiableAt (by decide)).mdifferentiableAt, ?_⟩
    have heq : (fun y : ℝ =>
        ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) (f' x t))
            ⟨f' y t, deriv (fun z : ℝ => f' z t) y⟩).2) =
        deriv (fun z : ℝ => f' z t) := by
      funext y
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        _ (by simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]),
        TangentBundle.continuousLinearMapAt_model_space]
      rfl
    rw [heq]
    exact ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)).mdifferentiableAt
  have hcov := ProductGraph.graph_covDerivAlong (I := 𝓘(ℝ, ℝ))
    (g := AddCircle.flatMetric) β f' x t hXb hXf
  have hzero : DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong AddCircle.flatMetric β
      (fun y : ℝ => ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β y) x = 0 := by
    rw [show (fun y : ℝ => ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β y) =
        (fun y : ℝ => AddCircle.parameterTangent (y : AddCircle (1 : ℝ))) from by
      funext y
      unfold ProductGraph.graphBaseTangent β
      exact (AddCircle.parameterTangent_coe y).symm]
    exact AddCircle.covDerivAlong_coe_parameterTangent_eq_zero x
  unfold CurveMap.Dx
  rw [DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (AddCircle.flatMetric.prod (euclideanMetric (E := F))) _ _
    (Filter.EventuallyEq.refl _ _) hX]
  change DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
    (AddCircle.flatMetric.prod (euclideanMetric (E := F)))
    (fun y : ℝ => (β y, f' y t))
    (fun y : ℝ => ProductGraph.graphTangent β f' y t) x = _
  rw [hcov, ProductGraph.graphDx, hzero]
  rfl

theorem graph_parabolic_equation_iff (f : CurveMap F) (J : Set ℝ) (x t : ℝ)
    (hJ : UniqueDiffWithinAt ℝ J t)
    (ht : DifferentiableWithinAt ℝ (f (x : AddCircle (1 : ℝ))) J t)
    (hx : ContDiffAt ℝ 2 (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x) :
    (graph f).velocity (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) J x t =
        ((graph f).speed (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F)))
          x t) ^ (-2 : ℤ) •
            (graph f).Dx (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F)))
              (graph f).X x t ↔
      derivWithin (f (x : AddCircle (1 : ℝ))) J t =
        (1 + ‖deriv (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) x‖ ^ 2)⁻¹ •
          deriv (deriv (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t)) x := by
  let β : ℝ → AddCircle (1 : ℝ) := fun y => (y : AddCircle (1 : ℝ))
  let f' : ℝ → ℝ → F := fun y s => f (y : AddCircle (1 : ℝ)) s
  have hvel : (graph f).velocity (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) J x t =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
        (fun s : ℝ => (β x, f' x s)) J t (1 : ℝ) := by
    rw [velocity_graph f J x t hJ ht]
    unfold β f'
    rw [ProductGraph.graph_mfderivWithin (I := 𝓘(ℝ, ℝ))
      (β := fun y : ℝ => (y : AddCircle (1 : ℝ)))
      (f := fun y s => f (y : AddCircle (1 : ℝ)) s) J x t hJ ht]
    rfl
  have hX : (graph f).X (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) x t =
      ProductGraph.graphTangent β f' x t := by
    rw [X_graph f x t (hx.differentiableAt (by decide))]
    unfold ProductGraph.graphTangent ProductGraph.graphBaseTangent β f'
    rw [AddCircle.parameterTangent_coe]
    rfl
  have hspeed : (graph f).speed
      (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F))) x t =
        ProductGraph.graphSpeed AddCircle.flatMetric β f' x t := by
    unfold CurveMap.speed ProductGraph.graphSpeed
    rw [hX]
    rfl
  have hbase : ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β x =
      AddCircle.parameterTangent (x : AddCircle (1 : ℝ)) := by
    unfold ProductGraph.graphBaseTangent β
    exact (AddCircle.parameterTangent_coe x).symm
  have hzero : DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
      AddCircle.flatMetric β
      (fun y : ℝ => ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β y) x = 0 := by
    rw [show (fun y : ℝ => ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β y) =
        (fun y : ℝ => AddCircle.parameterTangent (y : AddCircle (1 : ℝ))) from by
      funext y
      unfold ProductGraph.graphBaseTangent β
      exact (AddCircle.parameterTangent_coe y).symm]
    exact AddCircle.covDerivAlong_coe_parameterTangent_eq_zero x
  have hdx : (graph f).Dx (fun _ => AddCircle.flatMetric.prod (euclideanMetric (E := F)))
      (graph f).X x t = ProductGraph.graphDx AddCircle.flatMetric β f' x t := by
    rw [Dx_X_graph f t x hx]
    unfold ProductGraph.graphDx
    rw [hzero]
    rfl
  have hunit : AddCircle.flatMetric.inner (β x)
      (ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β x)
      (ProductGraph.graphBaseTangent (I := 𝓘(ℝ, ℝ)) β x) = 1 := by
    rw [hbase]
    exact AddCircle.flatMetric_parameterTangent_unit _
  have hmain := DifferentialGeometry.graph_curveShortening_equation_iff (I := 𝓘(ℝ, ℝ))
    (g := AddCircle.flatMetric) (β := β) (f := f') x t hJ ht hzero hunit
  rw [hvel, hspeed, hdx]
  exact hmain


open Set
open DifferentialGeometry.Analysis.Parabolic

theorem exists_graph_parabolic_curve_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : CurveMap (EuclideanSpace ℝ ι),
      (∀ z, f z 0 = F₀ z) ∧
      (∀ z, graph f z 0 = (z, F₀ z)) ∧
      ContinuousOn (fun p : ℝ × ℝ => f.lift p.2 p.1) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => f.lift x t)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => f.lift x p.1) p.2)
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (fun x => f.lift x p.1)) p.2)
          (Icc 0 T ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (f.lift x)
        ((1 + ‖deriv (fun y => f.lift y t) x‖ ^ 2)⁻¹ •
          deriv (deriv (fun y => f.lift y t)) x) (Icc 0 T) t) ∧
      (graph f).ImmersedOn (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) (Icc 0 T) ∧
      (∀ x t, t ∈ Icc 0 T →
        ((graph f).speed (fun _ => AddCircle.flatMetric.prod
          (euclideanMetric (E := EuclideanSpace ℝ ι))) x t) ^ 2 =
            1 + ‖deriv (fun y => f.lift y t) x‖ ^ 2) ∧
      ∀ x t, t ∈ Icc 0 T →
        (graph f).velocity (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) (Icc 0 T) x t =
          ((graph f).speed (fun _ => AddCircle.flatMetric.prod
            (euclideanMetric (E := EuclideanSpace ℝ ι))) x t) ^ (-2 : ℤ) •
            (graph f).Dx (fun _ => AddCircle.flatMetric.prod
              (euclideanMetric (E := EuclideanSpace ℝ ι))) (graph f).X x t := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, _, hC2, hjets, hwithin, _⟩ :=
    exists_graphical_curve_shortening_classical_of_smooth F₀
  let f : CurveMap (EuclideanSpace ℝ ι) := fun z t => (hperiod t).lift z
  have hdesc (x t : ℝ) : f.lift x t = F t x := by
    exact (hperiod t).lift_coe x
  have hspace (t : ℝ) : (fun x => f.lift x t) = F t := funext fun x => hdesc x t
  have htime (x : ℝ) : f.lift x = fun t => F t x := funext fun t => hdesc x t
  have hzero (z : AddCircle (1 : ℝ)) : f z 0 = F₀ z := by
    induction z using QuotientAddGroup.induction_on with
    | H x => exact (hdesc x 0).trans (hinit x)
  have hslices (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContDiff ℝ 2 (fun x => f.lift x t) := by
    rw [hspace]
    exact hC2 t ht
  refine ⟨T, hT, f, hzero, ?_, ?_, hslices, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact congrArg (fun y => (z, y)) (hzero z)
  · have hcont' : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ univ) := hcont
    simpa only [hdesc] using hcont'
  · simpa only [hspace] using And.intro hjets.1 hjets.2.1
  · intro t ht x
    rw [hspace, htime]
    exact hwithin t ht x
  · exact graph_immersedOn f _ fun x t ht => (hslices t ht).differentiable (by decide) x
  · intro x t ht
    exact speed_graph_sq f x t ((hslices t ht).differentiable (by decide) x)
  · intro x t ht
    have hJ : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
    exact (graph_parabolic_equation_iff f (Icc 0 T) x t hJ
      (by
        rw [show f (x : AddCircle (1 : ℝ)) = fun s => F s x from htime x]
        exact (hwithin t ht x).differentiableWithinAt)
      (hslices t ht).contDiffAt).2
        (by
          rw [show f (x : AddCircle (1 : ℝ)) = fun s => F s x from htime x,
            show (fun y : ℝ => f (y : AddCircle (1 : ℝ)) t) = F t from hspace t]
          exact (hwithin t ht x).derivWithin hJ)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap
