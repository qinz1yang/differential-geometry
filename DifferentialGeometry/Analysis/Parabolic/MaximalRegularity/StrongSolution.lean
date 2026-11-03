module

public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem eq_duhamel_of_strongSolution
    {Init High State Eq Trace : Type*} [AddGroup High] [AddGroup State]
    [AddGroup Eq] [AddGroup Trace]
    (Jinit : Init → Trace) (J : High → Eq) (L : High → Eq) (deriv : State → Eq)
    (trace0 : State → Trace) (link : State → Eq)
    (duhamelField : Init → Eq → High) (duhamelMap : Init → Eq → State)
    (u0 : Init) (F : Eq) (V : High) (u : State)
    (hJsub : ∀ x y, J (x - y) = J x - J y)
    (hLsub : ∀ x y, L (x - y) = L x - L y)
    (hDsub : ∀ x y, deriv (x - y) = deriv x - deriv y)
    (hTsub : ∀ x y, trace0 (x - y) = trace0 x - trace0 y)
    (hLinkSub : ∀ x y, link (x - y) = link x - link y)
    (hduhamelLink : J (duhamelField u0 F) = link (duhamelMap u0 F))
    (hduhamelTrace : trace0 (duhamelMap u0 F) = Jinit u0)
    (hduhamelDeriv : deriv (duhamelMap u0 F) = L (duhamelField u0 F) + F)
    (hlink : J V = link u)
    (htrace : trace0 u = Jinit u0)
    (heq : deriv u = L V + F)
    (hzero : ∀ v w, J v = link w → trace0 w = 0 → deriv w = L v → v = 0 ∧ w = 0) :
    V = duhamelField u0 F ∧ u = duhamelMap u0 F := by
  let dField := duhamelField u0 F
  let dMap := duhamelMap u0 F
  have hlinkDiff : J (V - dField) = link (u - dMap) := by
    calc
      J (V - dField) = J V - J dField := hJsub V dField
      _ = link u - link dMap := by rw [hlink, hduhamelLink]
      _ = link (u - dMap) := (hLinkSub u dMap).symm
  have htraceDiff : trace0 (u - dMap) = 0 := by
    calc
      trace0 (u - dMap) = trace0 u - trace0 dMap := hTsub u dMap
      _ = Jinit u0 - Jinit u0 := by rw [htrace, hduhamelTrace]
      _ = 0 := sub_self _
  have hderivDiff : deriv (u - dMap) = L (V - dField) := by
    calc
      deriv (u - dMap) = deriv u - deriv dMap := hDsub u dMap
      _ = (L V + F) - (L dField + F) := by rw [heq, hduhamelDeriv]
      _ = L V - L dField := by rw [add_sub_add_right_eq_sub]
      _ = L (V - dField) := (hLsub V dField).symm
  rcases hzero (V - dField) (u - dMap) hlinkDiff htraceDiff hderivDiff with ⟨hV, hu⟩
  exact ⟨sub_eq_zero.mp hV, sub_eq_zero.mp hu⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
