module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Classification
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.NoncompactShrinkerCylinderReduction
public import DifferentialGeometry.Topology.Covering.UniversalCoverDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductSplitting
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ScalarPositiveSectional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureTrichotomy
public import DifferentialGeometry.Topology.Manifold.ChartedSpaceTransportDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Topology.Morse.EuclideanModel

@[expose] public section

section

open DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Covering.UniversalCover


universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Inhabited N]

end DifferentialGeometry.Topology.Covering.UniversalCover

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Topology.Morse

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Nonempty N]

local instance inhabitedOfNonempty : Inhabited N :=
  ⟨Classical.choice (inferInstance : Nonempty N)⟩

private theorem flatModelMetric_inner_mul (s a c : ℝ) :
    (flatModelMetric ℝ).inner s a c = a * c := by
  change inner ℝ a c = a * c
  rw [RCLike.inner_apply]
  simp
  ring

omit [CompleteSpace F] [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace N]
  [ConnectedSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.pullbackMetricCross_Phi_transContinuousLinearEquiv
    {g : SmoothRiemannianMetric I N} (P : TerminalSurfaceProduct (I := I) g)
    (e : E ≃L[ℝ] F) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (liftedMetric (I := I.transContinuousLinearEquiv e)
          (g.transContinuousLinearEquiv e))
        (P.Phi.trans
          (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e)) =
      P.h.prod (flatModelMetric ℝ) := by
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
    liftedMetric_transContinuousLinearEquiv,
    SmoothRiemannianMetric.pullback_transContinuousLinearEquiv,
    P.pullbackMetricCross_Phi]

def _root_.DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.transContinuousLinearEquiv
    {g : SmoothRiemannianMetric I N} (P : TerminalSurfaceProduct (I := I) g)
    (e : E ≃L[ℝ] F) :
    TerminalSurfaceProduct (I := I.transContinuousLinearEquiv e)
      (g.transContinuousLinearEquiv e) where
  S := P.S
  topology := P.topology
  charted := P.charted
  smooth := P.smooth
  t2 := P.t2
  sigmaCompact := P.sigmaCompact
  connected := P.connected
  h := P.h
  Phi := P.Phi.trans
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e)
  product := by
    intro y s v w a c
    have hkey := congrArg (fun k : SmoothRiemannianMetric
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P.S × ℝ) => k.inner (y, s) (v, a) (w, c))
      (P.pullbackMetricCross_Phi_transContinuousLinearEquiv e)
    have hpb := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (liftedMetric (I := I.transContinuousLinearEquiv e)
        (g.transContinuousLinearEquiv e))
      (P.Phi.trans (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e))
      (y, s) (v, a) (w, c)
    have hprod : (P.h.prod (flatModelMetric ℝ)).inner (y, s) (v, a) (w, c) =
        P.h.inner y v w + (flatModelMetric ℝ).inner s a c :=
      SmoothRiemannianMetric.prod_inner P.h (flatModelMetric ℝ) (y, s) (v, a) (w, c)
    exact hpb.symm.trans (hkey.trans (hprod.trans (by
      rw [flatModelMetric_inner_mul])))
  complete := P.complete
  positive := P.positive

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] [I.Boundaryless]
  [SigmaCompactSpace N] [ConnectedSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.pullbackMetricCross_Phi_transContinuousLinearEquiv_symm
    {g : SmoothRiemannianMetric I N} (e : E ≃L[ℝ] F)
    (P : TerminalSurfaceProduct (I := I.transContinuousLinearEquiv e)
      (g.transContinuousLinearEquiv e)) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := I) g)
        (P.Phi.trans
          (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e).symm) =
      P.h.prod (flatModelMetric ℝ) := by
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
    liftedMetric_transContinuousLinearEquiv_symm,
    P.pullbackMetricCross_Phi]

def _root_.DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.ofTransContinuousLinearEquiv
    {g : SmoothRiemannianMetric I N} (e : E ≃L[ℝ] F)
    (P : TerminalSurfaceProduct (I := I.transContinuousLinearEquiv e)
      (g.transContinuousLinearEquiv e)) :
    TerminalSurfaceProduct (I := I) g where
  S := P.S
  topology := P.topology
  charted := P.charted
  smooth := P.smooth
  t2 := P.t2
  sigmaCompact := P.sigmaCompact
  connected := P.connected
  h := P.h
  Phi := P.Phi.trans
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e).symm
  product := by
    intro y s v w a c
    have hkey := congrArg (fun k : SmoothRiemannianMetric
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P.S × ℝ) => k.inner (y, s) (v, a) (w, c))
      (P.pullbackMetricCross_Phi_transContinuousLinearEquiv_symm (I := I) (g := g) e)
    have hpb := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (liftedMetric (I := I) g)
      (P.Phi.trans (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover N) e).symm)
      (y, s) (v, a) (w, c)
    have hprod : (P.h.prod (flatModelMetric ℝ)).inner (y, s) (v, a) (w, c) =
        P.h.inner y v w + (flatModelMetric ℝ).inner s a c :=
      SmoothRiemannianMetric.prod_inner P.h (flatModelMetric ℝ) (y, s) (v, a) (w, c)
    exact hpb.symm.trans (hkey.trans (hprod.trans (by
      rw [flatModelMetric_inner_mul])))
  complete := P.complete
  positive := P.positive

omit [CompleteSpace E] [CompleteSpace F] [I.Boundaryless] [SigmaCompactSpace N] [ConnectedSpace N] in
theorem nonempty_terminalSurfaceProduct_transContinuousLinearEquiv_iff
    (g : SmoothRiemannianMetric I N) (e : E ≃L[ℝ] F) :
    Nonempty (TerminalSurfaceProduct (I := I.transContinuousLinearEquiv e)
        (g.transContinuousLinearEquiv e)) ↔
      Nonempty (TerminalSurfaceProduct (I := I) g) :=
  ⟨fun ⟨P⟩ => ⟨P.ofTransContinuousLinearEquiv e⟩,
    fun ⟨P⟩ => ⟨P.transContinuousLinearEquiv e⟩⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [SigmaCompactSpace N] [ConnectedSpace N] in
theorem nonempty_terminalSurfaceProduct_of_morseModel_hasCurvatureSurfaceProductSplitting
    (e : E ≃L[ℝ] MorseModel 3) (g : SmoothRiemannianMetric I N)
    (hS : DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
      (I := I.transContinuousLinearEquiv e) (M := N)
      (g.transContinuousLinearEquiv e)) :
    Nonempty (TerminalSurfaceProduct (I := I) g) :=
  (nonempty_terminalSurfaceProduct_of_hasCurvatureSurfaceProductSplitting
    (I := I.transContinuousLinearEquiv e) (g.transContinuousLinearEquiv e) hS).elim
    fun P => ⟨P.ofTransContinuousLinearEquiv e⟩

theorem nonempty_terminalSurfaceProduct_euclideanSpace_of_morseModelSurfaceProductSplitting
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N]
    [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Nonempty N]
    (g : SmoothRiemannianMetric I N)
    (hS : DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
      (I := I.transContinuousLinearEquiv (morseModelEuclideanModelEquiv 3).symm) (M := N)
      (g.transContinuousLinearEquiv (morseModelEuclideanModelEquiv 3).symm)) :
    Nonempty (TerminalSurfaceProduct (I := I) g) :=
  nonempty_terminalSurfaceProduct_of_morseModel_hasCurvatureSurfaceProductSplitting
    (morseModelEuclideanModelEquiv 3).symm g hS

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open scoped _root_.Manifold ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private noncomputable def lineMul (c : ℝ) (hc : c ≠ 0) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.toDiffeomorph

private noncomputable def lineScale (c : ℝ) (hc : c ≠ 0) :
    Cylinder ≃ₘ⟮CylinderI, CylinderI⟯ Cylinder :=
  (Diffeomorph.refl (𝓡 2) SphereTwo ∞).prodCongr (lineMul c hc)

@[simp] private theorem lineMul_apply (c : ℝ) (hc : c ≠ 0) (s : ℝ) :
    lineMul c hc s = c * s := rfl

@[simp] private theorem lineScale_apply (c : ℝ) (hc : c ≠ 0) (x : Cylinder) :
    lineScale c hc x = (x.1, c * x.2) := rfl

private theorem lineMul_mfderiv (c : ℝ) (hc : c ≠ 0) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (lineMul c hc : ℝ → ℝ) s =
      (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ
    (((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.toContinuousLinearMap :
      ℝ →L[ℝ] ℝ) : ℝ → ℝ) s = _
  exact ((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.toContinuousLinearMap).fderiv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem lineMul_pullback_euclidean (c : ℝ) (hc : c ≠ 0) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := ℝ)) (lineMul c hc) =
      scaleMetric (c ^ 2) (sq_pos_of_ne_zero hc) (euclideanMetric (E := ℝ)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro s v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, lineMul_mfderiv, scaleMetric_inner,
    euclideanMetric_inner, euclideanMetric_inner]
  change inner ℝ (c • v) (c • w) = c ^ 2 * inner ℝ v w
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private theorem roundTwoSphereShrinkerMetric_eq_scaleMetric :
    roundTwoSphereShrinkerMetric =
      scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
  norm_num

section Glue

omit [CompleteSpace E] [NoncompactSpace M] [ConnectedSpace M] in
private theorem solitonModelCovering_lift_pullback
    {sigma : ℝ} (hsigma : 0 < sigma)
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {cover : Cylinder → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential (scaleMetric sigma hsigma g) f cover)
    (Lift : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (hLift_proj : ∀ x : Cylinder, UniversalCover.proj (Lift x) = cover x) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Lift =
      scaleMetric (1 / sigma) (by positivity) roundThreeCylinderShrinkerMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner]
  change g.inner (UniversalCover.proj (Lift x)) (mfderiv CylinderI I Lift x v)
      (mfderiv CylinderI I Lift x w) = 1 / sigma * (roundThreeCylinderShrinkerMetric.inner x) v w
  rw [hLift_proj x]
  have hfff : UniversalCover.proj ∘ (Lift : Cylinder → UniversalCover M) = cover :=
    funext hLift_proj
  have hd : mfderiv CylinderI I Lift x = mfderiv CylinderI I cover x := by
    ext v
    have hcomp := mfderiv_comp_apply x
      (UniversalCover.proj_hasMFDerivAt_id (I := I) (Lift x)).mdifferentiableAt
      (Lift.mdifferentiable (by decide) x) v
    rw [(UniversalCover.proj_hasMFDerivAt_id (I := I) (Lift x)).mfderiv, hfff] at hcomp
    exact hcomp.symm
  rw [hd]
  have hm := solitonModelCovering_metric hcover x v w
  rw [scaleMetric_inner] at hm
  rw [hm, one_div, inv_mul_cancel_left₀ (ne_of_gt hsigma)]
  rfl

omit [CompleteSpace E] [NoncompactSpace M] [ConnectedSpace M] in
private theorem solitonModelCovering_lift_lineScale_metric
    {sigma : ℝ} (hsigma : 0 < sigma)
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {cover : Cylinder → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential (scaleMetric sigma hsigma g) f cover)
    (Lift : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (hLift_proj : ∀ x : Cylinder, UniversalCover.proj (Lift x) = cover x) :
    let Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M :=
      (lineScale (Real.sqrt sigma) (ne_of_gt (Real.sqrt_pos.mpr hsigma))).trans Lift
    ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x v w + a * b := by
  let c : ℝ := Real.sqrt sigma
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsigma)
  let up : Cylinder ≃ₘ⟮CylinderI, CylinderI⟯ Cylinder := lineScale c hc
  let Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M := up.trans Lift
  have hLift_pull : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g)
      Lift = scaleMetric (1 / sigma) (by positivity) roundThreeCylinderShrinkerMetric :=
    solitonModelCovering_lift_pullback (I := I) hsigma hcover Lift hLift_proj
  have hup_pull : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross roundThreeCylinderShrinkerMetric up =
      roundTwoSphereShrinkerMetric.prod (scaleMetric sigma hsigma (euclideanMetric (E := ℝ))) := by
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    dsimp only [up, lineScale, c]
    rw [roundThreeCylinderShrinkerMetric, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prodCongr,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl, lineMul_pullback_euclidean]
    simp only [Real.sq_sqrt hsigma.le]
  have key : ∀ (p : Cylinder) (V W : TangentSpace CylinderI p),
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi).inner p V W =
        (1 / sigma) * (2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          p.1 V.1 W.1 + sigma * (V.2 * W.2)) := by
    intro p V W
    simp only [Psi]
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans (UniversalCover.liftedMetric (I := I) g) up Lift,
      hLift_pull, DifferentialGeometry.Geometry.Metric.Diffeomorph.pullbackMetricCross_scaleMetric, hup_pull]
    rw [scaleMetric_inner, SmoothRiemannianMetric.prod_inner]
    have h1 : (roundTwoSphereShrinkerMetric.inner p.1) V.1 W.1 =
        2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1 V.1 W.1 := by
      rw [roundTwoSphereShrinkerMetric_eq_scaleMetric]
      rfl
    have h2 : ((scaleMetric sigma hsigma (euclideanMetric (E := ℝ))).inner p.2) V.2 W.2 =
        sigma * (V.2 * W.2) := by
      change sigma * inner ℝ V.2 W.2 = sigma * (V.2 * W.2)
      rw [Real.inner_apply]
    rw [h1, h2]
  have hmetric : ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x v w + a * b := by
    intro x s v w a b
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (UniversalCover.liftedMetric (I := I) g)
      Psi (x, s) (v, a) (w, b)]
    rw [key (x, s) (v, a) (w, b)]
    simp only [div_eq_mul_inv, one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hsigma.ne']
    ring
  exact hmetric

omit [CompleteSpace E] [NoncompactSpace M] in
theorem exists_universalCover_cylinder_isometry_of_solitonModelCovering
    {sigma : ℝ} (hsigma : 0 < sigma)
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {cover : Cylinder → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential (scaleMetric sigma hsigma g) f cover) :
    ∃ Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M,
      (∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
            (mfderiv CylinderI I Psi (x, s) (v, a))
            (mfderiv CylinderI I Psi (x, s) (w, b)) =
          (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w + a * b) ∧
      ((∀ p q : Cylinder,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
        (∀ p q : Cylinder,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (-p.1, p.2)) ∨
        (∀ p q : Cylinder,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (-p.1, -p.2))) := by
  let _ : SimplyConnectedSpace Cylinder :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace Cylinder :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners CylinderI
  have hcovercov : IsCoveringMap cover := solitonModelCovering_isCoveringMap hcover
  have hcoverloc : IsLocalDiffeomorph CylinderI I ∞ cover :=
    solitonModelCovering_isLocalDiffeomorph hcover
  have hcoversmooth : ContMDiff CylinderI I ∞ cover := solitonModelCovering_contMDiff hcover
  let p₀ : Cylinder := (ProjectiveSpace.sphereEquator 0, 0)
  let n₀ : UniversalCover M :=
    ⟨cover p₀, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : M) (cover p₀))⟩
  have hn₀ : UniversalCover.proj n₀ = cover p₀ := rfl
  obtain ⟨Lift, hLift_proj, hLift0⟩ :=
    let _ : SimplyConnectedSpace Cylinder := DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
    DifferentialGeometry.Topology.exists_universalCover_diffeomorph_lift (I := I)
      cover hcovercov hcoverloc hcoversmooth p₀ n₀ hn₀
  let c : ℝ := Real.sqrt sigma
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsigma)
  let up : Cylinder ≃ₘ⟮CylinderI, CylinderI⟯ Cylinder := lineScale c hc
  let Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover M := up.trans Lift
  have hcover_up : ∀ y : Cylinder, cover (up y) = UniversalCover.proj (Psi y) := by
    intro y
    simp only [Psi, Diffeomorph.coe_trans, Function.comp_apply]
    rw [hLift_proj]
  have hmetric : ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x v w + a * b :=
    solitonModelCovering_lift_lineScale_metric (I := I) hsigma hcover Lift hLift_proj
  refine ⟨Psi, hmetric, ?_⟩
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hcover with
    ⟨hgrp, -⟩ | ⟨hgrp, -⟩ | ⟨hgrp, -⟩
  · refine Or.inl ?_
    intro p q
    rw [← hcover_up p, ← hcover_up q,
      coveringDeckGroup_apply_eq_iff hcovercov, hgrp, DifferentialGeometry.Geometry.Metric.RicciSoliton.mem_orbit_bot_iff]
    exact ⟨fun h => (up.injective h).symm, fun h => by rw [h]⟩
  · refine Or.inr (Or.inl ?_)
    intro p q
    rw [← hcover_up p, ← hcover_up q,
      coveringDeckGroup_apply_eq_iff hcovercov, hgrp, DifferentialGeometry.Geometry.Metric.RicciSoliton.mem_orbit_cylinderAntipodalGroup_iff]
    constructor
    · rintro (h | h)
      · left
        exact (up.injective h).symm
      · right
        have hup : up p = (p.1, c * p.2) := rfl
        have huq : up q = (q.1, c * q.2) := rfl
        rw [hup, huq, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply, DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodal_apply] at h
        have hf := congrArg Prod.fst h
        have hs := congrArg Prod.snd h
        apply Prod.ext
        · have hneg := congrArg Neg.neg hf
          simpa only [neg_neg] using hneg.symm
        · exact mul_left_cancel₀ hc hs.symm
    · rintro (h | h)
      · left
        rw [h]
      · right
        rw [h]
        apply Prod.ext
        · simp only [up, lineScale_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply,
            DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodal_apply, neg_neg]
        · simp only [up, lineScale_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply,
            DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodal_apply]
  · refine Or.inr (Or.inr ?_)
    intro p q
    rw [← hcover_up p, ← hcover_up q,
      coveringDeckGroup_apply_eq_iff hcovercov, hgrp, DifferentialGeometry.Geometry.Metric.RicciSoliton.mem_orbit_cylinderDiagonalGroup_iff]
    constructor
    · rintro (h | h)
      · left
        exact (up.injective h).symm
      · right
        have hup : up p = (p.1, c * p.2) := rfl
        have huq : up q = (q.1, c * q.2) := rfl
        rw [hup, huq, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply,
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonal_apply] at h
        have hf := congrArg Prod.fst h
        have hs := congrArg Prod.snd h
        apply Prod.ext
        · have hneg := congrArg Neg.neg hf
          simpa only [neg_neg] using hneg.symm
        · have hneg : c * q.2 = c * (-p.2) := by
            have h' := congrArg Neg.neg hs
            rw [neg_neg, ← mul_neg] at h'
            exact h'.symm
          exact mul_left_cancel₀ hc hneg
    · rintro (h | h)
      · left
        rw [h]
      · right
        rw [h]
        apply Prod.ext
        · simp only [up, lineScale_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply,
            DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonal_apply, neg_neg]
        · simp only [up, lineScale_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply,
            DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonal_apply]
          ring

end Glue

theorem complete_noncompact_three_shrinker_universal_cover_fibres
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {sigma : ℝ} (hsigma : 0 < sigma) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsoliton : gradientRicciSoliton (I := I) g f sigma)
    (hnonflat : ∃ x : M, metricScalarAt (I := I) g x ≠ 0) :
    ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M,
      (∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
          (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w + a * b) ∧
      ((∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
        (∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (-p.1, p.2)) ∨
        (∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (-p.1, -p.2))) := by
  obtain ⟨C, ⟨hC, hnorm⟩, -⟩ :=
    gradientRicciSoliton_existsUnique_normalized (I := I) hcomplete hsoliton hsigma
  rcases normalizedGradientRicciSoliton_solitonModelCovering_classification (I := I)
    hnorm hdim with ⟨hg, -, -⟩ | ⟨hs, -, -⟩ | ⟨hc, -, -⟩
  · obtain ⟨cover, hcover⟩ := hg
    exfalso
    obtain ⟨e, he, -⟩ :=
      (exists_solitonModelCovering_gaussian_iff (I := I)
        (V := EuclideanSpace ℝ (Fin 3))).mp ⟨cover, hcover⟩
    obtain ⟨x, hx⟩ := hnonflat
    have hRic : ∀ v w : TangentSpace I x,
        ricciTensor (I := I) (scaleMetric (I := I) sigma hsigma g) x v w = 0 := by
      intro v w
      rw [← he, ricciTensor_pullbackCross]
      exact euclideanMetric_ricciTensor (e x) _ _
    have hzero : metricScalarAt (I := I) (scaleMetric (I := I) sigma hsigma g) x = 0 :=
      metricScalarAt_eq_zero_of_ricciTensor_eq_zero _ x hRic
    rw [metricScalarAt_scaleMetric] at hzero
    exact hx ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hsigma.ne'))
  · obtain ⟨cover, hcover⟩ := hs
    exact absurd (compactSpace_of_solitonModelCovering (I := I) hcover)
      (not_compactSpace_iff.mpr inferInstance)
  · obtain ⟨cover, hcover⟩ := hc
    exact exists_universalCover_cylinder_isometry_of_solitonModelCovering (I := I) hsigma hcover

theorem complete_noncompact_three_shrinker_universal_cover_cylinder
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {sigma : ℝ} (hsigma : 0 < sigma) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsoliton : gradientRicciSoliton (I := I) g f sigma)
    (hnonflat : ∃ x : M, metricScalarAt (I := I) g x ≠ 0) :
    ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M,
      ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
          (2 / sigma) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w + a * b := by
  obtain ⟨Psi, hmetric, _⟩ := complete_noncompact_three_shrinker_universal_cover_fibres
    g f hsigma hdim hcomplete hsoliton hnonflat
  exact ⟨Psi, hmetric⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
