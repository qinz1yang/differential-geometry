module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Geometry.Curvature.Sections.Trace
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Volume.ChartTraceFrame
public import DifferentialGeometry.Analysis.Parabolic.ConjugateHeat.Conservation

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

def reverseFamily
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (T : Real) :
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real where
  metric := fun s => G.metric (T - s)
  connection := fun s => G.connection (T - s)
  metricCompatible := fun s => G.metricCompatible (T - s)

omit [FiniteDimensional ℝ E] in
@[simp] theorem reverse_metric
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (T s : Real) :
    (reverseFamily G T).metric s = G.metric (T - s) := by
  rfl

theorem heat_pot_add
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (V u : Real → M → Real) (T a : Real)
    (h : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D
      (reverseFamily G T) V u) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (D.timeShift (-a)) (reverseFamily G (T + a))
      (fun r x => V (r - a) x) (fun r x => u (r - a) x) := by
  refine
    { jointSmooth := ?_
      jointCont := ?_
      sliceSmooth := ?_
      equation := ?_ }
  · have hmap :
        ContMDiff ((modelWithCornersSelf Real Real).prod I)
          ((modelWithCornersSelf Real Real).prod I) ∞
          (fun p : Real × M => (p.1 - a, p.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have hmaps :
        Set.MapsTo (fun p : Real × M => (p.1 - a, p.2))
          ((D.timeShift (-a)).regular ×ˢ (Set.univ : Set M))
          (D.regular ×ˢ (Set.univ : Set M)) := by
      intro p hp
      exact ⟨by simpa [sub_eq_add_neg] using hp.1, hp.2⟩
    have hcomp := h.jointSmooth.comp hmap.contMDiffOn hmaps
    convert hcomp using 1
    funext p
    rfl
  · have hmap : Continuous (fun p : Real × M => (p.1 - a, p.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hmaps :
        Set.MapsTo (fun p : Real × M => (p.1 - a, p.2))
          ((D.timeShift (-a)).carrier ×ˢ (Set.univ : Set M))
          (D.carrier ×ˢ (Set.univ : Set M)) := by
      intro p hp
      exact ⟨by simpa [sub_eq_add_neg] using hp.1, hp.2⟩
    have hcomp := h.jointCont.comp hmap.continuousOn hmaps
    convert hcomp using 1
    funext p
    rfl
  · intro r hr
    exact h.sliceSmooth (r - a) (by simpa [sub_eq_add_neg] using hr)
  · intro r hr x
    have hr' : r - a ∈ D.regular := by
      simpa [sub_eq_add_neg] using hr
    have heq := h.equation (r - a) hr' x
    have hshift : HasDerivAt (fun s : Real => s - a) 1 r := by
      simpa using (hasDerivAt_id (x := r)).sub_const a
    have hcomp := heq.comp r hshift
    have htime : T - (r - a) = T + a - r := by ring
    have hcomp' :
        HasDerivAt (fun s : Real => u (s - a) x)
          (DifferentialGeometry.Geometry.Curvature.laplacianAt
              (I := I) (reverseFamily G T) (r - a) (u (r - a)) x +
            V (r - a) x * u (r - a) x) r := by
      simpa only [Function.comp_def, mul_one] using hcomp
    convert hcomp' using 1
    all_goals
      simp only [reverseFamily,
        DifferentialGeometry.Geometry.Curvature.laplacianAt, htime]

def reverseHeat (T : Real) (u : Real → M → Real) : Real → M → Real :=
  fun s x => u (T - s) x

omit [TopologicalSpace M] in
@[simp] theorem reverse_heat_apply
    (T : Real) (u : Real → M → Real) (s : Real) (x : M) :
    reverseHeat T u s x = u (T - s) x := by
  rfl

omit [TopologicalSpace M] in
theorem reverse_deriv
    (T : Real) (u : Real → M → Real) (s : Real) (x : M)
    (hu : DifferentiableAt Real (fun t : Real => u t x) (T - s)) :
    deriv (fun r : Real => reverseHeat T u r x) s =
      -deriv (fun t : Real => u t x) (T - s) := by
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have hsubRaw :=
      (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    convert hsubRaw using 1 <;> first | rfl | norm_num
  have hcomp := hu.hasDerivAt.comp s hsub
  have hderiv := hcomp.deriv
  convert hderiv using 1
  · apply congrArg (fun f : Real → Real => deriv f s)
    funext r
    rfl
  · ring

theorem conj_heat_forward
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) (T s : Real) (x : M)
    (hu : DifferentiableAt Real (fun t : Real => u t x) (T - s))
    (hconj : deriv (fun t : Real => u t x) (T - s) =
      -DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G (T - s) (u (T - s)) x +
        scalar (T - s) x * u (T - s) x) :
    deriv (fun r : Real => reverseHeat T u r x) s =
      DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) (reverseFamily G T) s (reverseHeat T u s) x -
        scalar (T - s) x * reverseHeat T u s x := by
  rw [reverse_deriv T u s x hu, hconj]
  change
    -(-DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G (T - s) (u (T - s)) x +
        scalar (T - s) x * u (T - s) x) =
      DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G (T - s) (u (T - s)) x -
        scalar (T - s) x * u (T - s) x
  ring

theorem conj_heat_backward
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar v : Real → M → Real) (T t : Real) (x : M)
    (hv : DifferentiableAt Real (fun s : Real => v s x) (T - t))
    (hforward : deriv (fun s : Real => v s x) (T - t) =
      DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) (reverseFamily G T) (T - t) (v (T - t)) x -
        scalar t x * v (T - t) x) :
    deriv (fun s : Real => reverseHeat T v s x) t =
      -DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G t (reverseHeat T v t) x +
        scalar t x * reverseHeat T v t x := by
  rw [reverse_deriv T v t x hv, hforward]
  change
    -(DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G (T - (T - t)) (v (T - t)) x -
        scalar t x * v (T - t) x) =
      -DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G t (v (T - t)) x + scalar t x * v (T - t) x
  rw [show T - (T - t) = t by ring]
  ring

omit [TopologicalSpace M] in
@[simp] theorem reverse_heat_reverse
    (T : Real) (u : Real → M → Real) :
    reverseHeat T (reverseHeat T u) = u := by
  funext s x
  change u (T - (T - s)) x = u s x
  rw [show T - (T - s) = s by ring]

def IsConjHeatOn
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) (T : Real) : Prop :=
  DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D (reverseFamily G T)
    (fun s x => -scalar (T - s) x) (reverseHeat T u)

theorem conj_heat_of_pot
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar v : Real → M → Real) (T : Real)
    (h : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D
      (reverseFamily G T) (fun s x => -scalar (T - s) x) v) :
    IsConjHeatOn D G scalar (reverseHeat T v) T := by
  simpa only [IsConjHeatOn, reverse_heat_reverse] using h

theorem heat_pot_to_conj
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar v : Real → M → Real) (T t : Real)
    (h : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D
      (reverseFamily G T) (fun s x => -scalar (T - s) x) v)
    (ht : T - t ∈ D.regular) (x : M) :
    HasDerivAt (fun s : Real => reverseHeat T v s x)
      (-DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) G t (reverseHeat T v t) x +
        scalar t x * reverseHeat T v t x) t := by
  have hsub : HasDerivAt (fun s : Real => T - s) (-1) t := by
    have hsubRaw :=
      (hasDerivAt_const (x := t) (c := T)).sub (hasDerivAt_id (x := t))
    convert hsubRaw using 1 <;> first | rfl | norm_num
  have hcomp := (h.equation (T - t) ht x).comp t hsub
  convert hcomp using 1 <;> try rfl
  change
      -DifferentialGeometry.Geometry.Curvature.laplacianAt
            (I := I) G t (v (T - t)) x + scalar t x * v (T - t) x =
        (DifferentialGeometry.Geometry.Curvature.laplacianAt
            (I := I) G (T - (T - t)) (v (T - t)) x +
          -scalar (T - (T - t)) x * v (T - t) x) * -1
  rw [show T - (T - t) = t by ring]
  ring

end

end DifferentialGeometry.RicciFlow.Entropy
