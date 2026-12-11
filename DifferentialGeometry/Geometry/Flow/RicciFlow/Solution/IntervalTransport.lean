module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

namespace RealTimeInterval

end RealTimeInterval

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

section Interval

theorem parabolicInterval_closedOpen_carrier_eq
    {a b : Real} (hab : a < b) {τ R : Real} (hR : 0 < R)
    (hτ : τ ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).carrier) :
    (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) τ R hτ).carrier =
      Set.Ico (R * (a - τ)) (R * (b - τ)) := by
  rw [parabolicInterval_carrier_eq_mapAffine (hR := hR)]
  have h := Analysis.TimeInterval.RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := a) (d := b) hab (inv_pos.mpr hR)
  change ((Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).mapAffine (-(R * τ)) R⁻¹
    (inv_pos.mpr hR)).carrier = _
  rw [h]
  simp only [Analysis.TimeInterval.RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_closedOpen_regular_eq
    {a b : Real} (hab : a < b) {τ R : Real} (hR : 0 < R)
    (hτ : τ ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).carrier) :
    (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) τ R hτ).regular =
      Set.Ioo (R * (a - τ)) (R * (b - τ)) := by
  rw [parabolicInterval_regular_eq_mapAffine (hR := hR)]
  have h := Analysis.TimeInterval.RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := a) (d := b) hab (inv_pos.mpr hR)
  change ((Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).mapAffine (-(R * τ)) R⁻¹
    (inv_pos.mpr hR)).regular = _
  rw [h]
  simp only [Analysis.TimeInterval.RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_eq_closedOpen
    {a b : Real} (hab : a < b) {R : Real} (hR : 0 < R)
    (ha : a ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).carrier)
    (hlt : (0 : Real) < R * (b - a)) :
    parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) a R ha =
      Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (R * (b - a)) hlt := by
  refine Analysis.TimeInterval.RealTimeInterval.ext ?_ ?_ rfl
  · rw [parabolicInterval_closedOpen_carrier_eq hab hR ha, sub_self, mul_zero]
    rfl
  · rw [parabolicInterval_closedOpen_regular_eq hab hR ha, sub_self, mul_zero]
    rfl

end Interval

omit [SigmaCompactSpace M] in
theorem isSolutionOn_cast
    {D D' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D)
    (hcarrier : D.carrier = D'.carrier)
    (hregular : D.regular = D'.regular) :
    IsSolutionOn (I := I) S D' where
  smoothMetric := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x X Y
      rw [← hregular]
      exact hS.smoothMetric.coeff x X Y
    · intro x X Y
      rw [← hcarrier]
      exact hS.smoothMetric.coeff_cont x X Y
    · rw [← hcarrier]
      exact hS.smoothMetric.metricTensor_cont
    · intro Idx _ frame u hframe i j
      rw [← hregular]
      exact hS.smoothMetric.frameCompSmooth frame hframe i j
  smoothConnection := by
    intro t
    exact hS.smoothConnection ⟨(t : Real), by rw [hcarrier]; exact t.2⟩
  equation := by
    intro t x X Y
    rw [← hcarrier]
    exact hS.equation ⟨(t : Real), by rw [hregular]; exact t.2⟩ x X Y
  scalarCont := by
    rw [← hcarrier]
    exact hS.scalarCont
  scalarTime := by
    intro K t ht hK x
    exact hS.scalarTime ht (by rw [hcarrier]; exact hK) x
  ricciCont := by
    rw [← hcarrier]
    exact hS.ricciCont
  rm04Cont := by
    rw [← hcarrier]
    exact hS.rm04Cont
  ricciNormSpace := by
    intro t ht x
    exact hS.ricciNormSpace t (by rw [hcarrier]; exact ht) x
  ricciNormGrad := by
    intro t ht x
    exact hS.ricciNormGrad t (by rw [hcarrier]; exact ht) x

omit [SigmaCompactSpace M] in
theorem isSolutionOn_paraSolution_cast_closedOpen
    {a b : Real} (hab : a < b)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab))
    {τ R : Real} (hR : 0 < R)
    (hτ : τ ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab).carrier)
    (hlt : R * (a - τ) < R * (b - τ)) :
    IsSolutionOn (I := I) (parabolicSolution (I := I) S τ R hR)
      (Analysis.TimeInterval.RealTimeInterval.closedOpen (R * (a - τ)) (R * (b - τ)) hlt) :=
  isSolutionOn_cast (I := I) (parabolicSolution_isSolutionOn (I := I) S hS τ R hR hτ)
    (parabolicInterval_closedOpen_carrier_eq hab hR hτ)
    (parabolicInterval_closedOpen_regular_eq hab hR hτ)

end DifferentialGeometry.RicciFlow

end
