module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Area
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Gauss

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem preimage_gBall
    (g : SmoothRiemannianMetric I M) (x : M) (R : Real) :
    (normalFrame (I := I) (E := E) g x) ⁻¹'
        Domain.gBall (I := I) g x R =
      ball (0 : E) R := by
  ext w
  simp only [mem_preimage, Domain.gBall, mem_ofPred_eq, mem_ball, dist_zero_right]
  rw [normalFrame_sqrt]

section Measure

variable [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
local instance instBorelSpace_differentialGeometry_1 : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expJacobian_normal_int
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (x : M) (K : Set E) :
    (∫⁻ v in K,
        ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v)
        ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) =
      ∫⁻ w in (normalFrame (I := I) (E := E) g x) ⁻¹' K,
        ENNReal.ofReal
          (curveDensity (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm x
              (normalFrame (I := I) (E := E) g x w))
            (fun i t =>
              Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                (normalFrame (I := I) (E := E) g x w)
                ((normalBasis (I := I) g x) i) t)
            1)
        ∂(volume : Measure E) := by
  classical
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let b' : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    normalBasis (I := I) g x
  let L : E ≃L[Real] E := normalFrame (I := I) (E := E) g x
  let Dn : E → Real := fun v =>
    curveDensity (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm x v)
      (fun i t => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x v (b' i) t) 1
  have hD (v : E) :
      ENNReal.ofReal |b.det b'| *
          ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v) =
        ENNReal.ofReal (Dn v) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg (b.det b'))]
    congr 1
    change |b.det b'| * Polar.expJacobianDensity (I := I) g hEnorm x v =
      curveDensity (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm x v)
        (fun i t => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x v (b' i) t) 1
    exact (Polar.jacobianDens_basis (I := I) g hEnorm x v b b').symm
  have hbasis :
      (∫⁻ v in K,
          ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v)
          ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) =
        ∫⁻ v in K, ENNReal.ofReal (Dn v) ∂b'.addHaar := by
    calc
      _ = ∫⁻ v in K,
          ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v)
          ∂b.addHaar := by rfl
      _ = ∫⁻ v in K,
          ENNReal.ofReal |b.det b'| *
            ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v)
          ∂b'.addHaar := by
            rw [← Module.Basis.det_smul_addHaar b b',
              setLIntegral_smul_measure]
            exact
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ v in K, ENNReal.ofReal (Dn v) ∂b'.addHaar := by
            apply lintegral_congr
            exact hD
  have hbmap :
      (stdOrthonormalBasis Real E).toBasis.map L.toLinearEquiv = b' := by
    ext i
    change normalFrame (I := I) (E := E) g x
        ((stdOrthonormalBasis Real E) i) =
      normalBasis (I := I) g x i
    exact normalFrame_basis (I := I) g x i
  have hmap :
      Measure.map L (volume : Measure E) = b'.addHaar := by
    calc
      _ = Measure.map L (stdOrthonormalBasis Real E).toBasis.addHaar := by
            rw [(stdOrthonormalBasis Real E).addHaar_eq_volume]
      _ = ((stdOrthonormalBasis Real E).toBasis.map
          L.toLinearEquiv).addHaar :=
            Module.Basis.map_addHaar _ _
      _ = b'.addHaar := congrArg Module.Basis.addHaar hbmap
  have hmp : MeasurePreserving L (volume : Measure E) b'.addHaar :=
    ⟨L.continuous.measurable, hmap⟩
  rw [hbasis]
  change (∫⁻ v in K, ENNReal.ofReal (Dn v) ∂b'.addHaar) =
    ∫⁻ w in L ⁻¹' K, ENNReal.ofReal (Dn (L w)) ∂(volume : Measure E)
  exact (hmp.setLIntegral_comp_preimage_emb
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v => ENNReal.ofReal (Dn v)) K).symm

omit [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem framed_mul_le_area
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (x : M) {U : Set E} (hU : MeasurableSet U)
    {S : Set M} (hS : MeasurableSet S) {m : ENat}
    (hloc : IsLocalHomeomorphOn
      (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x) U)
    (hcount : ∀ y ∈ S, m ≤
      {w : E | w ∈ U ∧
        Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x w = y}.encard) :
    m.toENNReal *
        riemannianVolumeMeasure (I := I) (M := M) g S
      ≤ ∫⁻ w in U,
          ENNReal.ofReal
            (curveDensity (I := I) g
              (intrinsicGeodesic (I := I) g hEnorm x
                (normalFrame (I := I) (E := E) g x w))
              (fun i t =>
                Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                  (normalFrame (I := I) (E := E) g x w)
                  ((normalBasis (I := I) g x) i) t)
              1)
        ∂(volume : Measure E) := by
  classical
  let L : E ≃L[Real] E :=
    (normalFrame (I := I) (E := E) g x).trans
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
  have hL (w : E) :
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (L w) =
        normalFrame (I := I) g x w := by
    change (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (normalFrame (I := I) g x w)) = normalFrame (I := I) g x w
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  have harea : ∀ A, A ⊆ U → MeasurableSet A →
      Set.InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x) A →
      riemannianVolumeMeasure (I := I) (M := M) g
          (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x '' A) ≤
        ∫⁻ w in A,
          ENNReal.ofReal
            (curveDensity (I := I) g
              (intrinsicGeodesic (I := I) g hEnorm x
                (normalFrame (I := I) (E := E) g x w))
              (fun i t =>
                Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                  (normalFrame (I := I) (E := E) g x w)
                  ((normalBasis (I := I) g x) i) t)
              1)
        ∂(volume : Measure E) := by
    intro A _hAU hA hAinj
    have hK : MeasurableSet (L '' A) :=
      L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hA
    have hpre : (normalFrame (I := I) (E := E) g x) ⁻¹' (L '' A) = A := by
      change L ⁻¹' (L '' A) = A
      exact Set.preimage_image_eq A L.injective
    have hKinj : Set.InjOn
        (fun v : E =>
          expMapIntrinsic (I := I) g hEnorm x
            (show TangentSpace I x from v)) (L '' A) := by
      rintro _ ⟨a, haA, rfl⟩ _ ⟨b, hbA, rfl⟩ heq
      have hPhi : Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x a =
          Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x b := by
        rw [Exponential.Intrinsic.Framed.intrinsicFrame_apply, Exponential.Intrinsic.Framed.intrinsicFrame_apply, ← hL a, ← hL b]
        exact heq
      rw [hAinj haA hbA hPhi]
    have hImage : Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x '' A =
        (fun v : E =>
          expMapIntrinsic (I := I) g hEnorm x
            (show TangentSpace I x from v)) '' (L '' A) := by
      ext y
      constructor
      · rintro ⟨a, haA, rfl⟩
        refine ⟨L a, ⟨a, haA, rfl⟩, ?_⟩
        change expMapIntrinsic (I := I) g hEnorm x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (L a)) =
          Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x a
        rw [hL a, Exponential.Intrinsic.Framed.intrinsicFrame_apply]
      · rintro ⟨v, ⟨a, haA, rfl⟩, rfl⟩
        refine ⟨a, haA, ?_⟩
        change Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x a =
          expMapIntrinsic (I := I) g hEnorm x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (L a))
        rw [hL a, Exponential.Intrinsic.Framed.intrinsicFrame_apply]
    have hEqArea :=
      Polar.riemVol_exp_image_eq (I := I) g hEnorm x hK hKinj
    have hChange :=
      expJacobian_normal_int (I := I) g hEnorm x (L '' A)
    have hchain : riemannianVolumeMeasure (I := I) (M := M) g
        (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x '' A) =
        ∫⁻ w in A,
          ENNReal.ofReal
            (curveDensity (I := I) g
              (intrinsicGeodesic (I := I) g hEnorm x
                (normalFrame (I := I) (E := E) g x w))
              (fun i t =>
                Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                  (normalFrame (I := I) (E := E) g x w)
                  ((normalBasis (I := I) g x) i) t)
              1)
        ∂(volume : Measure E) := by
      calc
        riemannianVolumeMeasure (I := I) (M := M) g
            (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x '' A) =
            riemannianVolumeMeasure (I := I) (M := M) g
              ((fun v : E =>
                expMapIntrinsic (I := I) g hEnorm x
                  (show TangentSpace I x from v)) '' (L '' A)) := by
          rw [hImage]
        _ = ∫⁻ v in L '' A,
            ENNReal.ofReal
              (Polar.expJacobianDensity (I := I) g hEnorm x v)
            ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := hEqArea
        _ = ∫⁻ w in (normalFrame (I := I) (E := E) g x) ⁻¹' (L '' A),
            ENNReal.ofReal
              (curveDensity (I := I) g
                (intrinsicGeodesic (I := I) g hEnorm x
                  (normalFrame (I := I) (E := E) g x w))
                (fun i t =>
                  Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                    (normalFrame (I := I) (E := E) g x w)
                    ((normalBasis (I := I) g x) i) t)
                1)
          ∂(volume : Measure E) := hChange
        _ = ∫⁻ w in A,
            ENNReal.ofReal
              (curveDensity (I := I) g
                (intrinsicGeodesic (I := I) g hEnorm x
                  (normalFrame (I := I) (E := E) g x w))
                (fun i t =>
                  Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
                    (normalFrame (I := I) (E := E) g x w)
                    ((normalBasis (I := I) g x) i) t)
                1)
          ∂(volume : Measure E) := by
          rw [hpre]
    exact le_of_eq hchain
  exact Analysis.Integration.Measure.mul_measure_le_lintegral_of_localInj
    (lambda := (volume : Measure E))
    (Phi := fun w : E => Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm x w)
    (rho := fun w : E =>
      ENNReal.ofReal
        (curveDensity (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm x
            (normalFrame (I := I) (E := E) g x w))
          (fun i t =>
            Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x
              (normalFrame (I := I) (E := E) g x w)
              ((normalBasis (I := I) g x) i) t)
          1))
    (mu := riemannianVolumeMeasure (I := I) (M := M) g)
    (U := U) (S := S) (m := m) hU hS hloc harea hcount

end Measure

end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball

end
