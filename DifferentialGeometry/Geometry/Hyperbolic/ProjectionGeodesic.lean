module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.UpperSheetGeodesic
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere.SmoothProjection
public import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveQuotient
public import DifferentialGeometry.Geometry.Geodesic.Naturality.Homothety

public section

noncomputable section

open scoped Manifold ContDiff Bundle ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Geometry.Geodesic.Equation (IsGeodesic HasGeodesicEquationAt)
open DifferentialGeometry.Topology.Covering (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)
open AsymptoticRays (rayTo)

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)
local notation "H₃" => DifferentialGeometry.Hyperbolic.HUpper 3
local notation "B₃" => LorentzModel.Boundary.BoundaryH 3

private theorem mfderiv_comp_affine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (c : ℝ → M) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (a b t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => c (a * s + b)) t (1 : ℝ) =
      a • mfderiv 𝓘(ℝ, ℝ) I c (a * t + b) (1 : ℝ) := by
  let h : ℝ → ℝ := fun s => a * s + b
  have hh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h t (1 : ℝ) = a := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ h t (1 : ℝ) = _
    rw [fderiv_apply_one_eq_deriv]
    simpa only [h, id_eq, mul_one] using (((hasDerivAt_id t).const_mul a).add_const b).deriv
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
    (f := h) (g := c) t (hc.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [hd] at hchain
  apply hchain.trans
  let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c (a * t + b)
  change A a = a • A 1
  simpa only [smul_eq_mul, mul_one] using A.map_smul a (1 : ℝ)

private theorem isGeodesic_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic g γ) :
    IsGeodesic (scaleMetric c hc g) γ := by
  intro t
  apply (Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
    (scaleMetric c hc g) γ t hγ).mp
  rw [Connection.ParallelTransport.Derivative.covDerivAlong_scale]
  exact (Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
    g γ t hγ).mpr (hgeo t)

private theorem projected_affine_geodesic_properties
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (F : C(H₃, M))
    (hF : IsLocalDiffeomorph I₃ I ∞ F)
    (hpres : ∀ (p : H₃) (v w : TangentSpace I₃ p),
      g.inner (F p) (mfderiv I₃ I F p v) (mfderiv I₃ I F p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p w))
    (c : ℝ → H₃) (hc : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ c)
    (hcgeo : IsGeodesic Hyperboloid.riemannianMetric (fun t => Hyperboloid.hUpperIsometryEquiv 3 (c t)))
    (hcunit : ∀ t, Hyperboloid.riemannianMetric.inner (Hyperboloid.hUpperIsometryEquiv 3 (c t))
      (mfderiv 𝓘(ℝ, ℝ) I₃ (fun s => Hyperboloid.hUpperIsometryEquiv 3 (c s)) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I₃ (fun s => Hyperboloid.hUpperIsometryEquiv 3 (c s)) t (1 : ℝ)) = 1)
    (a b : ℝ) (ha : 4 * a ^ 2 = 1)
    (φ : ℝ → ℝ) (hφ : φ = fun t => a * t + b) :
    let γ := fun t : ℝ => F (c (φ t))
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
      ∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1 := by
  subst φ
  let J := Hyperboloid.hUpperDiffeomorph 3
  let d : ℝ → H₃ := fun t => c (a * t + b)
  let Hmetric : SmoothRiemannianMetric I₃ H₃ :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Hyperboloid.riemannianMetric J
  have hd : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ d :=
    hc.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hcgeoH : IsGeodesic Hmetric c := fun t =>
    Geodesic.Naturality.LocalIsometry.geoEq_of_map_localIso Hmetric Hyperboloid.riemannianMetric
      J.isLocalDiffeomorph
      (fun p v w =>
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner Hyperboloid.riemannianMetric J p v w)
      c t hc.contMDiffAt (hcgeo t)
  have hdgeo : IsGeodesic Hmetric d := fun t =>
    Geodesic.Equation.hasGeodesicEquationAt_comp_affine
      (c := a) (d := b) (t := t) (hcgeoH (a * t + b))
  have hmetric (p : H₃) (v w : TangentSpace I₃ p) :
      (scaleMetric 4 (by norm_num) Hmetric).inner p v w =
        g.inner (F p) (mfderiv I₃ I F p v) (mfderiv I₃ I F p w) := by
    rw [scaleMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact (hpres p v w).symm
  have hmetric' (p : H₃) (v w : TangentSpace I₃ p) :
      g.inner (F p) (mfderiv I₃ I F p v) (mfderiv I₃ I F p w) =
        4 * Hmetric.inner p v w :=
    (hmetric p v w).symm
  let d₂ : ℝ → H₃ := fun t => d (2 * t)
  have hd₂ : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ d₂ :=
    hd.comp (contDiff_const.mul contDiff_id).contMDiff
  have hd₂geo : IsGeodesic Hmetric d₂ := by
    change IsGeodesic Hmetric (fun t : ℝ => d (2 * t))
    intro t
    simpa only [add_zero] using
      (Geodesic.Equation.hasGeodesicEquationAt_comp_affine
        (c := 2) (d := 0) (t := t) (by simpa only [mul_zero, add_zero] using hdgeo (2 * t)))
  have hgeo₂ : IsGeodesic g (fun t : ℝ => F (d₂ (t / Real.sqrt 4))) :=
    Geodesic.Naturality.isGeodesic_map_of_pullbackMetric_eq_const_mul
      (F := (F : H₃ → M)) hF Hmetric g (c := 4) (by norm_num) hmetric' hd₂ hd₂geo
  have hd₂_eq : (fun t : ℝ => d₂ (t / Real.sqrt 4)) = d := by
    funext t
    change d (2 * (t / Real.sqrt 4)) = d t
    congr 1
    have hsqrt : Real.sqrt (4 : ℝ) = 2 := by norm_num
    rw [hsqrt]
    ring
  refine ⟨hF.contMDiff.comp hd, ?_, ?_⟩
  · intro t
    have hfun : (fun t : ℝ => F (d₂ (t / Real.sqrt 4))) =
        (fun t : ℝ => F (d t)) := by
      funext s
      exact congrArg F (congrFun hd₂_eq s)
    rw [hfun] at hgeo₂
    simpa only [d] using hgeo₂ t
  · intro t
    let V := mfderiv 𝓘(ℝ, ℝ) I₃ c (a * t + b) (1 : ℝ)
    have hf := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₃) (I'' := I)
      (f := c) (g := F) (a * t + b) (hF.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) (1 : ℝ)
    have hj := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₃) (I'' := I₃)
      (f := c) (g := J) (a * t + b) (J.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) (1 : ℝ)
    have hunit : Hyperboloid.riemannianMetric.inner (J (c (a * t + b)))
        (mfderiv I₃ I₃ J (c (a * t + b)) V) (mfderiv I₃ I₃ J (c (a * t + b)) V) = 1 := by
      have h := hcunit (a * t + b)
      change Hyperboloid.riemannianMetric.inner (J (c (a * t + b)))
        (mfderiv 𝓘(ℝ, ℝ) I₃ (J ∘ c) (a * t + b) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I₃ (J ∘ c) (a * t + b) (1 : ℝ)) = 1 at h
      rw [hj] at h
      exact h
    have hspeed : g.inner (F (c (a * t + b)))
        (mfderiv 𝓘(ℝ, ℝ) I (F ∘ c) (a * t + b) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (F ∘ c) (a * t + b) (1 : ℝ)) = 4 := by
      rw [hf, hpres, hunit, mul_one]
    have hh := mfderiv_comp_affine (F ∘ c) (hF.contMDiff.comp hc) a b t
    change g.inner (F (c (a * t + b)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => (F ∘ c) (a * s + b)) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => (F ∘ c) (a * s + b)) t (1 : ℝ)) = 1
    rw [hh]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hspeed]
    nlinarith only [ha]

theorem neg_one_div_four_lt_zero : (-1 / 4 : ℝ) < 0 := by norm_num

private theorem contMDiff_geodFromTo (x y : H₃) (hxy : x ≠ y) :
    ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ (LorentzModel.Geodesic.geodFromTo x y hxy) := by
  have hcJ : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞
      (fun t => Hyperboloid.hUpperIsometryEquiv 3 (LorentzModel.Geodesic.geodFromTo x y hxy t)) := by
    simp_rw [Hyperboloid.hUpperIsometryEquiv_geodFromTo]
    exact Hyperboloid.contMDiff_geodesicLine _ _ _ _
  have h := (Hyperboloid.hUpperDiffeomorph 3).symm.contMDiff.comp hcJ
  simpa only [Function.comp_def, Hyperboloid.hUpperDiffeomorph_apply,
    Hyperboloid.hUpperDiffeomorph_symm_apply, IsometryEquiv.symm_apply_apply] using h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem normalizedUniversalCoverProjection_rayTo_half_unit_geodesic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        (-1 / 4 : ℝ) * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI : Inhabited M := ⟨x₀⟩
    letI : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
    letI : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-(-1 / 4 : ℝ)) (neg_pos.mpr neg_one_div_four_lt_zero) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI : TopologicalSpace.MetrizableSpace (UniversalCover M) := Manifold.metrizableSpace I (UniversalCover M)
    letI : T3Space (UniversalCover M) := inferInstance
    letI : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) := ⟨ĝ.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace (UniversalCover M) := EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))) (y : H₃) (ξ : B₃),
      let γ := fun t : ℝ => normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero
        x₀ hsec i (rayTo y ξ (t / 2))
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
        ∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1 := by
  dsimp only
  intro i y ξ
  let F := normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i
  have hF : IsLocalDiffeomorph I₃ I ∞ F :=
    normalizedUniversalCoverProjection_isLocalDiffeomorph g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i
  have hpres (p : H₃) (v w : TangentSpace I₃ p) :
      g.inner (F p) (mfderiv I₃ I F p v) (mfderiv I₃ I F p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p w) := by
    have h := normalizedUniversalCoverProjection_inner g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i p v w
    have hfactor : (-(-1 / 4 : ℝ))⁻¹ = 4 := by norm_num
    rw [hfactor] at h
    exact h
  have hc : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ (rayTo y ξ) := by
    have hcomp : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, E₃)).prod 𝓘(ℝ, ℝ)) ∞
        (fun t : ℝ => (y, t)) :=
      contMDiff_const.prodMk contMDiff_id
    simpa only [Function.comp_def] using
      (LorentzModel.Horosphere.contMDiff_rayTo ξ ∞).comp hcomp
  exact projected_affine_geodesic_properties g F hF hpres (rayTo y ξ) hc
    (Hyperboloid.isGeodesic_hUpperIsometryEquiv_rayTo y ξ)
    (Hyperboloid.hUpperIsometryEquiv_rayTo_unit_speed y ξ) (1 / 2) 0 (by norm_num)
    (fun t => t / 2) (by funext t; ring)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem normalizedUniversalCoverProjection_rayTo_neg_half_unit_geodesic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        (-1 / 4 : ℝ) * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI : Inhabited M := ⟨x₀⟩
    letI : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
    letI : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-(-1 / 4 : ℝ)) (neg_pos.mpr neg_one_div_four_lt_zero) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI : TopologicalSpace.MetrizableSpace (UniversalCover M) := Manifold.metrizableSpace I (UniversalCover M)
    letI : T3Space (UniversalCover M) := inferInstance
    letI : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) := ⟨ĝ.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace (UniversalCover M) := EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))) (y : H₃) (ξ : B₃),
      let γ := fun t : ℝ => normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero
        x₀ hsec i (rayTo y ξ (-t / 2))
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
        ∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1 := by
  dsimp only
  intro i y ξ
  let F := normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i
  let γh : ℝ → M := fun t => F (rayTo y ξ (t / 2))
  let γn : ℝ → M := fun t => γh (-t)
  have hh : ContMDiff 𝓘(ℝ, ℝ) I ∞ γh ∧ IsGeodesic g γh ∧
      ∀ t : ℝ, g.inner (γh t) (mfderiv 𝓘(ℝ, ℝ) I γh t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γh t (1 : ℝ)) = 1 := by
    simpa only [γh, F] using
      (normalizedUniversalCoverProjection_rayTo_half_unit_geodesic g hg x₀ hsec i y ξ)
  have hmfneg : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γh (-s)) t (1 : ℝ) =
        -(mfderiv 𝓘(ℝ, ℝ) I γh (-t) (1 : ℝ)) := by
    intro t
    have hmdγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γh (-t) :=
      hh.1.mdifferentiableAt (by simp)
    have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s)
        t (-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) := by
      exact ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => γh (-s)) t
        ((mfderiv 𝓘(ℝ, ℝ) I γh (-t)).comp
          (-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t))) :=
      hmdγ.hasMFDerivAt.comp t hneg
    rw [hcomp.mfderiv]
    change (mfderiv 𝓘(ℝ, ℝ) I γh (-t))
      ((-ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) 1) =
        -(mfderiv 𝓘(ℝ, ℝ) I γh (-t) 1)
    rw [neg_apply, ContinuousLinearMap.id_apply]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) I γh (-t)) 1
  change ContMDiff 𝓘(ℝ, ℝ) I ∞ γn ∧ IsGeodesic g γn ∧
    ∀ t : ℝ, g.inner (γn t) (mfderiv 𝓘(ℝ, ℝ) I γn t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γn t (1 : ℝ)) = 1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [γn, Function.comp_def] using hh.1.comp (contDiff_neg.contMDiff)
  · simpa only [γn] using Geodesic.Equation.isGeodesic_comp_neg hh.2.1
  · intro t
    change g.inner (γh (-t))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γh (-s)) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γh (-s)) t (1 : ℝ)) = 1
    rw [hmfneg t]
    simpa only [map_neg, neg_apply, neg_neg] using hh.2.2 (-t)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem normalizedUniversalCoverProjection_geodFromTo_half_unit_geodesic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        (-1 / 4 : ℝ) * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI : Inhabited M := ⟨x₀⟩
    letI : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
    letI : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-(-1 / 4 : ℝ)) (neg_pos.mpr neg_one_div_four_lt_zero) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI : TopologicalSpace.MetrizableSpace (UniversalCover M) := Manifold.metrizableSpace I (UniversalCover M)
    letI : T3Space (UniversalCover M) := inferInstance
    letI : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) := ⟨ĝ.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace (UniversalCover M) := EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))) (x y : H₃) (hxy : x ≠ y) (a : ℝ),
      let γ := fun t : ℝ => normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero
        x₀ hsec i (LorentzModel.Geodesic.geodFromTo x y hxy (a + t / 2))
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
        ∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1 := by
  dsimp only
  intro i x y hxy a
  let F := normalizedUniversalCoverProjection g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i
  have hF : IsLocalDiffeomorph I₃ I ∞ F :=
    normalizedUniversalCoverProjection_isLocalDiffeomorph g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i
  have hpres (p : H₃) (v w : TangentSpace I₃ p) :
      g.inner (F p) (mfderiv I₃ I F p v) (mfderiv I₃ I F p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv I₃ I₃ (Hyperboloid.hUpperDiffeomorph 3) p w) := by
    have h := normalizedUniversalCoverProjection_inner g hg (-1 / 4) neg_one_div_four_lt_zero x₀ hsec i p v w
    have hfactor : (-(-1 / 4 : ℝ))⁻¹ = 4 := by norm_num
    rw [hfactor] at h
    exact h
  have hc : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ (LorentzModel.Geodesic.geodFromTo x y hxy) := by
    exact contMDiff_geodFromTo x y hxy
  exact projected_affine_geodesic_properties g F hF hpres
    (LorentzModel.Geodesic.geodFromTo x y hxy) hc
    (Hyperboloid.isGeodesic_hUpperIsometryEquiv_geodFromTo x y hxy)
    (Hyperboloid.hUpperIsometryEquiv_geodFromTo_unit_speed x y hxy) (1 / 2) a (by norm_num)
    (fun t => a + t / 2) (by funext t; ring)

end DifferentialGeometry.Geometry.Hyperbolic
