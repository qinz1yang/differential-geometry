module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.ChartLocalPicardRegular
public import DifferentialGeometry.Analysis.ODE.Flow.LipschitzBounds

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def ChartCoordSpatialC1 (X : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  ∀ α : M, ∃ (L r : ℝ) (Df : ℝ → E → (E →L[ℝ] E)),
    0 < L ∧ 0 < r ∧
    (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r,
      HasFDerivWithinAt (fun z : E => (X t ((chartAt H α).symm (I.symm z)) : E))
        (Df t y) (Metric.closedBall (I ((chartAt H α) α)) r) y) ∧
    ContinuousOn (Function.uncurry Df)
      (Set.Icc (0 : ℝ) L ×ˢ Metric.closedBall (I ((chartAt H α) α)) r)

omit [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem exists_uniform_chart_lipschitz_of_spatialC1
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (L r : ℝ) (Df : ℝ → E → (E →L[ℝ] E))
    (hL : 0 < L) (hr : 0 < r)
    (hHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r,
        HasFDerivWithinAt
          (fun z : E => (X t ((chartAt H α).symm (I.symm z)) : E))
          (Df t y) (Metric.closedBall (I ((chartAt H α) α)) r) y)
    (hDerCont : ContinuousOn (Function.uncurry Df)
      (Set.Icc (0 : ℝ) L ×ˢ Metric.closedBall (I ((chartAt H α) α)) r)) :
    ∃ Lout K r' : ℝ, 0 < Lout ∧ 0 < r' ∧ 0 ≤ K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Lout,
        LipschitzOnWith (Real.toNNReal K)
          (fun y : E => (X t ((chartAt H α).symm (I.symm y)) : E))
          (Metric.ball (I ((chartAt H α) α)) r') := by
  classical
  let f : ℝ → E → E := fun t y => (X t ((chartAt H α).symm (I.symm y)) : E)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r,
      HasFDerivWithinAt (f t) (Df t y) (Metric.closedBall (I ((chartAt H α) α)) r) y :=
    fun t ht y hy => hHasDeriv t ht y hy
  obtain ⟨Lout, K, r', hLout, hK, hr', hr'le, hLip⟩ :=
    exists_lipschitzOnWith_of_hasFDerivWithin (f := f) (Df := Df)
      (x₀ := I ((chartAt H α) α)) (T := L) (r₀ := r) hL hr hderiv hDerCont
  exact ⟨Lout, K, r', hLout, hr', hK, fun t ht => hLip t ht⟩

omit [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartCoordPicardRegular_of_spatialC1
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hCont : ContinuousOn (Function.uncurry (fun t x => X t x))
      (Set.univ : Set (ℝ × M)))
    (hC1 : ChartCoordSpatialC1 (I := I) X) :
    ChartCoordPicardRegular (I := I) X := by
  refine ⟨hCont, ?_⟩
  intro α
  obtain ⟨L, r, Df, hL, hr, hHasDeriv, hDerCont⟩ := hC1 α
  exact exists_uniform_chart_lipschitz_of_spatialC1 X α L r Df hL hr hHasDeriv
    hDerCont

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chartCoordSpatialC1_neg
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hC1 : ChartCoordSpatialC1 (I := I) X) :
    ChartCoordSpatialC1 (I := I) (fun t x => -(X t x)) := by
  intro α
  obtain ⟨L, r, Df, hL, hr, hHasDeriv, hDerCont⟩ := hC1 α
  refine ⟨L, r, fun t y => -(Df t y), hL, hr, ?_, ?_⟩
  · intro t ht y hy
    have hbase := hHasDeriv t ht y hy
    have hfun :
        (fun z : E => ((-X t ((chartAt H α).symm (I.symm z))) : E))
          = fun z : E => -((X t ((chartAt H α).symm (I.symm z)) : E)) := by
      funext z; rfl
    rw [hfun]
    exact hbase.neg
  · have hfun :
        (Function.uncurry (fun t y => -(Df t y)))
          = fun p : ℝ × E => -(Function.uncurry Df p) := by
      funext p; rfl
    rw [hfun]
    exact hDerCont.neg

noncomputable def chartLocalPicardDataOfSpatialC1
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hCont : ContinuousOn (Function.uncurry (fun t x => X t x))
      (Set.univ : Set (ℝ × M)))
    (hC1 : ChartCoordSpatialC1 (I := I) X) :
    (∀ α : M, ChartLocalPicardData X α) ×
      (∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α) := by
  have hRegularity : ChartCoordPicardRegular (I := I) X :=
    chartCoordPicardRegular_of_spatialC1 X hCont hC1
  have hContNeg :
      ContinuousOn (Function.uncurry (fun t x => -(X t x)))
        (Set.univ : Set (ℝ × M)) := by
    have hfun :
        (Function.uncurry (fun t x => -(X t x)))
          = fun p : ℝ × M => -(Function.uncurry (fun t x => X t x) p) := by
      funext p; rfl
    rw [hfun]
    exact hCont.neg
  have hRegularityNeg : ChartCoordPicardRegular (I := I) (fun t x => -(X t x)) :=
    chartCoordPicardRegular_of_spatialC1 (fun t x => -(X t x)) hContNeg
      (chartCoordSpatialC1_neg X hC1)
  exact ⟨fun α => chartLocalPicardDataOfRegular X hRegularity α,
    fun α => chartLocalPicardDataOfRegular (fun t x => -(X t x)) hRegularityNeg α⟩

end DifferentialGeometry.Analysis.ODE
