module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Analysis.Spectral.RayleighContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped _root_.Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

def RmPullbackTendsto
    {X : Foundations.PointedFlowSeq (I := I)}
    {L : Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  letI : TopologicalSpace (L.atTime 0).M := L.topology
  letI : ChartedSpace H (L.atTime 0).M := L.charted
  letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
  ∀ t ∈ X.D.carrier, ∀ x : L.M, ∀ U V W Z : TangentSpace I x,
    Tendsto
      (fun k =>
        letI : TopologicalSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M :=
          (X.term (subseq k)).charted
        letI : IsManifold I ∞ (X.term (subseq k)).M :=
          (X.term (subseq k)).smooth
        metricRm04StandardAt (I := I) ((X.term (subseq k)).S.metric t)
          (Φ.map k x)
          (mfderiv I I (Φ.map k) x U)
          (mfderiv I I (Φ.map k) x V)
          (mfderiv I I (Φ.map k) x W)
          (mfderiv I I (Φ.map k) x Z))
      atTop
      (nhds (metricRm04StandardAt (I := I) (L.S.metric t) x U V W Z))

namespace SmoothCGHConverges

open DifferentialGeometry.Analysis.Spectral

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.iInf_rayleigh_smul_one {a g : ℝ} (hg : 0 < g) :
    (⨅ v : {v : ℝ // v ≠ 0},
      ⟪(a • (1 : ℝ →L[ℝ] ℝ)) v.1, v.1⟫ /
        ⟪(g • (1 : ℝ →L[ℝ] ℝ)) v.1, v.1⟫) = a / g := by
  let f : {v : ℝ // v ≠ 0} → ℝ := fun v =>
    ⟪(a • (1 : ℝ →L[ℝ] ℝ)) v.1, v.1⟫ /
      ⟪(g • (1 : ℝ →L[ℝ] ℝ)) v.1, v.1⟫
  have hf : ∀ v, f v = a / g := by
    intro v
    dsimp only [f]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, Real.inner_apply]
    field_simp [v.2]
  have hbdd : BddBelow (Set.range f) := ⟨a / g, by rintro y ⟨v, rfl⟩; rw [hf v]⟩
  change (⨅ v, f v) = a / g
  exact le_antisymm ((ciInf_le hbdd ⟨1, one_ne_zero⟩).trans_eq (hf _))
    (@le_ciInf ℝ {v : ℝ // v ≠ 0} _ ⟨⟨1, one_ne_zero⟩⟩ f (a / g) (fun v => by rw [hf v]))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.rm_converges
    {X : Foundations.PointedFlowSeq (I := I)}
    {L : Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (h : Foundations.SmoothCGHConverges (I := I) X L subseq)
    (hdim : Module.finrank Real E = 3) :
    RmPullbackTendsto (I := I) h.spatial.maps := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : TopologicalSpace (L.atTime 0).M := L.topology
  let : ChartedSpace H (L.atTime 0).M := L.charted
  let : IsManifold I ∞ (L.atTime 0).M := L.smooth
  intro t ht x U V W Z
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 2 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 3 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  have hmetricUW := h.metric_converges t ht x U W
  have hmetricVZ := h.metric_converges t ht x V Z
  have hmetricVW := h.metric_converges t ht x V W
  have hmetricUZ := h.metric_converges t ht x U Z
  have hricciUW := h.ricci_converges t ht x U W
  have hricciVW := h.ricci_converges t ht x V W
  have hricciUZ := h.ricci_converges t ht x U Z
  have hricciVZ := h.ricci_converges t ht x V Z
  have hscalar := h.scalar_converges t ht x
  have hformula :=
    (((hricciUW.neg.mul hmetricVZ).add (hricciVW.mul hmetricUZ)).add
        (hricciUZ.mul hmetricVW)).sub (hricciVZ.mul hmetricUW) |>.add
      ((hscalar.div_const 2).mul
        ((hmetricUW.mul hmetricVZ).sub (hmetricVW.mul hmetricUZ)))
  convert hformula using 1
  · funext k
    let : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    let : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    let : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    let : IsManifold I 1 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    let : IsManifold I 2 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    let : IsManifold I 3 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    let : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    let : T2Space (X.term (subseq k)).M :=
      (X.term (subseq k)).t2
    rw [metricRm04StdAt_eq_ricci3 (I := I)
      ((X.term (subseq k)).S.metric t) (h.spatial.maps.map k x)
      (by change Module.finrank Real E = 3; exact hdim)]
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    rfl
  · rw [metricRm04StdAt_eq_ricci3 (I := I) (L.S.metric t) x
      (by change Module.finrank Real E = 3; exact hdim)]
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    rfl

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.algebraicCurvatureIdentityQuadraticEval_converges
    {X : Foundations.PointedFlowSeq (I := I)}
    {L : Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (h : Foundations.SmoothCGHConverges (I := I) X L subseq) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : TopologicalSpace (L.atTime 0).M := L.topology
    letI : ChartedSpace H (L.atTime 0).M := L.charted
    letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
    ∀ t ∈ X.D.carrier, ∀ (x : L.M) {n : Nat} (c : Fin n → Real)
      (v w : Fin n → TangentSpace I x),
    Tendsto
      (fun k =>
        letI : TopologicalSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M :=
          (X.term (subseq k)).charted
        letI : IsManifold I ∞ (X.term (subseq k)).M :=
          (X.term (subseq k)).smooth
        algebraicCurvatureIdentityQuadraticEval (I := I)
          ((X.term (subseq k)).S.metric t) c
          (fun i => mfderiv I I (h.spatial.maps.map k) x (v i))
          (fun i => mfderiv I I (h.spatial.maps.map k) x (w i)))
      atTop
      (nhds (algebraicCurvatureIdentityQuadraticEval (I := I)
        (L.S.metric t) c v w)) := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : TopologicalSpace (L.atTime 0).M := L.topology
  let : ChartedSpace H (L.atTime 0).M := L.charted
  let : IsManifold I ∞ (L.atTime 0).M := L.smooth
  intro t ht x n c v w
  unfold algebraicCurvatureIdentityQuadraticEval
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_const_nhds.mul tendsto_const_nhds).mul
    (((h.metric_converges t ht x (v i) (v j)).mul
        (h.metric_converges t ht x (w i) (w j))).sub
      ((h.metric_converges t ht x (v i) (w j)).mul
        (h.metric_converges t ht x (w i) (v j))))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.algebraicCurvatureOperatorQuadraticEval_converges
    {X : Foundations.PointedFlowSeq (I := I)}
    {L : Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (h : Foundations.SmoothCGHConverges (I := I) X L subseq)
    (hdim : Module.finrank Real E = 3) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : IsManifold I 1 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : IsManifold I 2 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : IsManifold I 3 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    letI : T2Space L.M := L.t2
    letI : TopologicalSpace (L.atTime 0).M := L.topology
    letI : ChartedSpace H (L.atTime 0).M := L.charted
    letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
    ∀ t ∈ X.D.carrier, ∀ (x : L.M) {n : Nat} (c : Fin n → Real)
      (v w : Fin n → TangentSpace I x),
    Tendsto
      (fun k =>
        letI : TopologicalSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M :=
          (X.term (subseq k)).charted
        letI : IsManifold I ∞ (X.term (subseq k)).M :=
          (X.term (subseq k)).smooth
        letI : IsManifold I 1 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : IsManifold I 2 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : IsManifold I 3 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).sigmaCompact
        letI : T2Space (X.term (subseq k)).M :=
          (X.term (subseq k)).t2
        algebraicCurvatureOperatorQuadraticEval (I := I)
          (metricAlgebraicCurvatureTensorAt (I := I)
            ((X.term (subseq k)).S.metric t) (h.spatial.maps.map k x)) c
          (fun i => mfderiv I I (h.spatial.maps.map k) x (v i))
          (fun i => mfderiv I I (h.spatial.maps.map k) x (w i)))
      atTop
      (nhds (algebraicCurvatureOperatorQuadraticEval (I := I)
        (metricAlgebraicCurvatureTensorAt (I := I) (L.S.metric t) x) c v w)) := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 2 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 3 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  let : TopologicalSpace (L.atTime 0).M := L.topology
  let : ChartedSpace H (L.atTime 0).M := L.charted
  let : IsManifold I ∞ (L.atTime 0).M := L.smooth
  intro t ht x n c v w
  unfold algebraicCurvatureOperatorQuadraticEval
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_const_nhds.mul tendsto_const_nhds).mul
    (h.rm_converges hdim t ht x (v i) (w i) (w j) (v j))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.leastCurvatureOperatorEigenvalueAt_eventually_lt_add
    {X : Foundations.PointedFlowSeq (I := I)}
    {L : Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (h : Foundations.SmoothCGHConverges (I := I) X L subseq)
    (hdim : Module.finrank Real E = 3) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : IsManifold I 1 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : IsManifold I 2 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : IsManifold I 3 L.M :=
      IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    letI : T2Space L.M := L.t2
    letI : TopologicalSpace (L.atTime 0).M := L.topology
    letI : ChartedSpace H (L.atTime 0).M := L.charted
    letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
    ∀ t ∈ X.D.carrier, ∀ (x : L.M) (ε : Real), 0 < ε →
      ∀ᶠ k in atTop,
        letI : TopologicalSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M :=
          (X.term (subseq k)).charted
        letI : IsManifold I ∞ (X.term (subseq k)).M :=
          (X.term (subseq k)).smooth
        letI : IsManifold I 1 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : IsManifold I 2 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : IsManifold I 3 (X.term (subseq k)).M :=
          IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.term (subseq k)).M :=
          (X.term (subseq k)).sigmaCompact
        letI : T2Space (X.term (subseq k)).M :=
          (X.term (subseq k)).t2
        leastCurvatureOperatorEigenvalueAt (I := I)
            ((X.term (subseq k)).S.metric t) (h.spatial.maps.map k x)
            (metricAlgebraicCurvatureTensorAt (I := I)
              ((X.term (subseq k)).S.metric t) (h.spatial.maps.map k x)) <
          leastCurvatureOperatorEigenvalueAt (I := I) (L.S.metric t) x
            (metricAlgebraicCurvatureTensorAt (I := I) (L.S.metric t) x) + ε := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 2 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : IsManifold I 3 L.M :=
    IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  let : TopologicalSpace (L.atTime 0).M := L.topology
  let : ChartedSpace H (L.atTime 0).M := L.charted
  let : IsManifold I ∞ (L.atTime 0).M := L.smooth
  intro t ht x ε hε
  let g := L.S.metric t
  let A := metricAlgebraicCurvatureTensorAt (I := I) g x
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x
    (by change Module.finrank Real E = 3; exact hdim)
  obtain ⟨c, hidentity, hoperator⟩ :=
    exists_leastCurvatureOperatorEigenvalueAt_rayleigh_minimizer
      (I := I) g x basis horth A
  let v : Fin 3 → TangentSpace I x := fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).1
  let w : Fin 3 → TangentSpace I x := fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).2
  have hidentity' : algebraicCurvatureIdentityQuadraticEval (I := I) g c v w = 1 := by
    exact hidentity
  have hoperator' : algebraicCurvatureOperatorQuadraticEval (I := I) A c v w =
      leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
    exact hoperator
  let identitySeq : Nat → Real := fun k =>
    letI : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    letI : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    letI : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    algebraicCurvatureIdentityQuadraticEval (I := I)
      ((X.term (subseq k)).S.metric t) c
      (fun i => mfderiv I I (h.spatial.maps.map k) x (v i))
      (fun i => mfderiv I I (h.spatial.maps.map k) x (w i))
  let operatorSeq : Nat → Real := fun k =>
    letI : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    letI : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    letI : IsManifold I ∞ (X.term (subseq k)).M :=
      (X.term (subseq k)).smooth
    letI : IsManifold I 1 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    letI : IsManifold I 2 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    letI : IsManifold I 3 (X.term (subseq k)).M :=
      IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).sigmaCompact
    letI : T2Space (X.term (subseq k)).M :=
      (X.term (subseq k)).t2
    algebraicCurvatureOperatorQuadraticEval (I := I)
      (metricAlgebraicCurvatureTensorAt (I := I)
        ((X.term (subseq k)).S.metric t) (h.spatial.maps.map k x)) c
      (fun i => mfderiv I I (h.spatial.maps.map k) x (v i))
      (fun i => mfderiv I I (h.spatial.maps.map k) x (w i))
  have hidentityTendsto : Tendsto identitySeq atTop
      (nhds (algebraicCurvatureIdentityQuadraticEval (I := I) g c v w)) := by
    exact h.algebraicCurvatureIdentityQuadraticEval_converges t ht x c v w
  have hoperatorTendsto : Tendsto operatorSeq atTop
      (nhds (algebraicCurvatureOperatorQuadraticEval (I := I) A c v w)) := by
    exact h.algebraicCurvatureOperatorQuadraticEval_converges hdim t ht x c v w
  let G : ℕ → ℝ →L[ℝ] ℝ := fun k => identitySeq k • (1 : ℝ →L[ℝ] ℝ)
  let Aop : ℕ → ℝ →L[ℝ] ℝ := fun k => operatorSeq k • (1 : ℝ →L[ℝ] ℝ)
  have hGconv : ∀ u v : ℝ, Tendsto (fun k => ⟪G k u, v⟫) atTop
      (nhds ⟪(1 : ℝ →L[ℝ] ℝ) u, v⟫) := by
    intro u v
    have hfun : (fun k => ⟪G k u, v⟫) = fun k => identitySeq k * (v * u) := by
      funext k
      simp only [G, smul_apply, one_apply_eq_self, smul_eq_mul, Real.inner_apply]
      ring
    rw [hfun]
    simpa [hidentity', one_mul] using hidentityTendsto.mul_const (v * u)
  have hAconv : ∀ u v : ℝ, Tendsto (fun k => ⟪Aop k u, v⟫) atTop
      (nhds ⟪(leastCurvatureOperatorEigenvalueAt (I := I) g x A • (1 : ℝ →L[ℝ] ℝ)) u, v⟫) := by
    intro u v
    have hfun : (fun k => ⟪Aop k u, v⟫) = fun k => operatorSeq k * (v * u) := by
      funext k
      simp only [Aop, smul_apply, one_apply_eq_self, smul_eq_mul, Real.inner_apply]
      ring
    rw [hfun]
    have h := hoperatorTendsto.mul_const (v * u)
    rw [hoperator'] at h
    convert h using 1
    congr 1
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, Real.inner_apply]
    ring
  have hidentityTendsto_one : Tendsto identitySeq atTop (nhds 1) := by
    simpa only [hidentity'] using hidentityTendsto
  have hGpos : ∀ᶠ k in atTop, ∀ u : ℝ, u ≠ 0 → 0 < ⟪G k u, u⟫ := by
    filter_upwards [hidentityTendsto_one.eventually (Ioi_mem_nhds zero_lt_one)] with k hk
    intro u hu
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    calc
      0 < identitySeq k * u ^ 2 := mul_pos hk hu2
      _ = ⟪G k u, u⟫ := by
        simp only [G, smul_apply, one_apply_eq_self, smul_eq_mul, Real.inner_apply]
        ring
  have hGinfpos : ∀ u : ℝ, u ≠ 0 → 0 < ⟪(1 : ℝ →L[ℝ] ℝ) u, u⟫ := by
    intro u hu
    simpa only [one_apply_eq_self, Real.inner_apply, pow_two] using sq_pos_of_ne_zero hu
  have hgen := leastEigenvalue_eventually_lt_add_of_tendsto (W := ℝ)
    G Aop (1 : ℝ →L[ℝ] ℝ)
    (leastCurvatureOperatorEigenvalueAt (I := I) g x A • (1 : ℝ →L[ℝ] ℝ))
    hGconv hAconv hGpos hGinfpos hε
  filter_upwards [hgen, hGpos] with k hk hkG
  have hkIdentity : 0 < identitySeq k := by
    simpa [G] using hkG 1 one_ne_zero
  have hlim : (⨅ v : {v : ℝ // v ≠ 0},
      ⟪(leastCurvatureOperatorEigenvalueAt (I := I) g x A • (1 : ℝ →L[ℝ] ℝ)) v.1, v.1⟫ /
        ⟪(1 : ℝ →L[ℝ] ℝ) v.1, v.1⟫) =
      leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
    simpa using Foundations.SmoothCGHConverges.iInf_rayleigh_smul_one
      (a := leastCurvatureOperatorEigenvalueAt (I := I) g x A) (g := 1) zero_lt_one
  rw [Foundations.SmoothCGHConverges.iInf_rayleigh_smul_one (a := operatorSeq k) (g := identitySeq k) hkIdentity,
    hlim] at hk
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
  let : IsManifold I 3 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : T2Space (X.term (subseq k)).M :=
    (X.term (subseq k)).t2
  let gk := (X.term (subseq k)).S.metric t
  let xk := h.spatial.maps.map k x
  let Ak := metricAlgebraicCurvatureTensorAt (I := I) gk xk
  let vk : Fin 3 → TangentSpace I xk :=
    fun i => mfderiv I I (h.spatial.maps.map k) x (v i)
  let wk : Fin 3 → TangentSpace I xk :=
    fun i => mfderiv I I (h.spatial.maps.map k) x (w i)
  change 0 < algebraicCurvatureIdentityQuadraticEval (I := I) gk c vk wk at hkIdentity
  obtain ⟨basisk, horthk⟩ := exists_orthonormalBasisAt (I := I) gk xk
    (by change Module.finrank Real E = 3; exact hdim)
  have hrayleigh := leastCurvatureOperatorEigenvalueAt_mul_identity_le
    (I := I) gk xk basisk horthk Ak c vk wk
  have hleastLe : leastCurvatureOperatorEigenvalueAt (I := I) gk xk Ak ≤
      operatorSeq k / identitySeq k :=
    (le_div_iff₀ hkIdentity).2 hrayleigh
  exact hleastLe.trans_lt hk

end SmoothCGHConverges

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
