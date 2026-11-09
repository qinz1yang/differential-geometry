module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

namespace RealTimeInterval

end RealTimeInterval

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open Bundle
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
    (hτ : τ ∈ (RealTimeInterval.closedOpen a b hab).carrier) :
    (parabolicInterval (RealTimeInterval.closedOpen a b hab) τ R hτ).carrier =
      Set.Ico (R * (a - τ)) (R * (b - τ)) := by
  rw [parabolicInterval_carrier_eq_mapAffine (hR := hR)]
  have h := RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := a) (d := b) hab (inv_pos.mpr hR)
  change ((RealTimeInterval.closedOpen a b hab).mapAffine (-(R * τ)) R⁻¹
    (inv_pos.mpr hR)).carrier = _
  rw [h]
  simp only [RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_closedOpen_regular_eq
    {a b : Real} (hab : a < b) {τ R : Real} (hR : 0 < R)
    (hτ : τ ∈ (RealTimeInterval.closedOpen a b hab).carrier) :
    (parabolicInterval (RealTimeInterval.closedOpen a b hab) τ R hτ).regular =
      Set.Ioo (R * (a - τ)) (R * (b - τ)) := by
  rw [parabolicInterval_regular_eq_mapAffine (hR := hR)]
  have h := RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := a) (d := b) hab (inv_pos.mpr hR)
  change ((RealTimeInterval.closedOpen a b hab).mapAffine (-(R * τ)) R⁻¹
    (inv_pos.mpr hR)).regular = _
  rw [h]
  simp only [RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_eq_closedOpen
    {a b : Real} (hab : a < b) {R : Real} (hR : 0 < R)
    (ha : a ∈ (RealTimeInterval.closedOpen a b hab).carrier)
    (hlt : (0 : Real) < R * (b - a)) :
    parabolicInterval (RealTimeInterval.closedOpen a b hab) a R ha =
      RealTimeInterval.closedOpen 0 (R * (b - a)) hlt := by
  refine RealTimeInterval.ext ?_ ?_ rfl
  · rw [parabolicInterval_closedOpen_carrier_eq hab hR ha, sub_self, mul_zero]
    rfl
  · rw [parabolicInterval_closedOpen_regular_eq hab hR ha, sub_self, mul_zero]
    rfl

end Interval

namespace SolutionOn

protected def cast {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) :
    SolutionOn (I := I) (M := M) D' where
  base := S.base

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem cast_base
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    (S.cast D').base = S.base := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem cast_metric
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (S.cast D').base.metric t = S.base.metric t := rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem cast_family_metric
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (S.cast D').family.metric t = S.family.metric t := rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem cast_family_connection
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (S.cast D').family.connection t = S.family.connection t := rfl

omit [SigmaCompactSpace M] in
@[simp] theorem cast_rm04
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    (S.cast D').base.rm04 t x = S.base.rm04 t x := rfl

omit [SigmaCompactSpace M] in
@[simp] theorem cast_ricci
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (S.cast D').ricci t = S.ricci t := rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem cast_ricciAt
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    (S.cast D').ricciAt t x = S.ricciAt t x := rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem cast_scalar
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    (S.cast D').scalar t x = S.scalar t x := rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem cast_flowG
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    flowG (I := I) (S.cast D') = flowG (I := I) S := rfl

omit [SigmaCompactSpace M] in
@[simp] theorem cast_ricciNorm
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    ricciNorm (I := I) (S.cast D') t x = ricciNorm (I := I) S t x := rfl

end SolutionOn

omit [SigmaCompactSpace M] in
theorem isSolutionOn_cast
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S)
    (hcarrier : D.carrier = D'.carrier)
    (hregular : D.regular = D'.regular) :
    IsSolutionOn (I := I) (S.cast D') where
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
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn (I := I) S)
    {τ R : Real} (hR : 0 < R)
    (hτ : τ ∈ (RealTimeInterval.closedOpen a b hab).carrier)
    (hlt : R * (a - τ) < R * (b - τ)) :
    IsSolutionOn (I := I)
      ((parabolicSolution (I := I) S τ R hR hτ).cast
        (RealTimeInterval.closedOpen (R * (a - τ)) (R * (b - τ)) hlt)) :=
  isSolutionOn_cast (I := I) (parabolicSolution_isSolutionOn (I := I) S hS τ R hR hτ)
    (parabolicInterval_closedOpen_carrier_eq hab hR hτ)
    (parabolicInterval_closedOpen_regular_eq hab hR hτ)

end DifferentialGeometry.RicciFlow

end
