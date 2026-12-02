module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Exponential.Cartan.Local
public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Metric.Homogeneous
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Exponential
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalRestriction
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.ModelAtlas
public import DifferentialGeometry.Geometry.Hyperbolic.ModelChart
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

section Cartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M']

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [PseudoEMetricSpace M'] [IsRiemannianManifold I' M'] [CompleteSpace M']
  [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]

end Cartan

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem modelAtlas_of_riemannOp_eq_smul [Nonempty N] (κ : ℝ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hg : RiemannianMetricComplete g) (hh : RiemannianMetricComplete h)
    (hRg : ∀ (x : M) (X Y Z : TangentSpace I x),
      riemannOp (leviCivitaConnection (I := I) g)
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x X Y Z =
        κ • (g.inner x Y Z • X - g.inner x X Z • Y))
    (hRh : ∀ (y : N) (X Y Z : TangentSpace J y),
      riemannOp (leviCivitaConnection (I := J) h)
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := J) h) y X Y Z =
        κ • (h.inner y Y Z • X - h.inner y X Z • Y)) :
    ModelAtlas g h := by
  intro x
  let q : N := Classical.arbitrary N
  obtain ⟨e, he⟩ := Tensor0SBundle.MetricFiberData.exists_metric_linearEquiv
    (Tensor0SBundle.tangentMetricData (I := J) h q).metric
    (Tensor0SBundle.tangentMetricData (I := I) g x).metric rfl
  let i : E ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv (e : E ≃ₗ[ℝ] E)
  have hi : ∀ a b : E, g.inner x (i a) (i b) = h.inner q a b := fun a b => he a b
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  let : IsManifold J 1 N :=
    IsManifold.of_le (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace J N
  let : T3Space N := inferInstance
  let : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : N => TangentSpace J y) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric J N
  let : CompleteSpace N := hh.complete
  have hEg : IsMetricNorm (I := I) (M := M) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g z v
  have hEh : IsMetricNorm (I := J) (M := N) h := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := J) h z v
  let B := standardDiagonalInverseBranch (I := J) h hEh q
  let B' := standardDiagonalInverseBranch (I := I) g hEg x
  refine ⟨cartanPartialDiffeomorph B B' i, ?_, ?_⟩
  · have hq := cartanPartialDiffeomorph_center_mem_source B B' i
    have hcenter : cartanPartialDiffeomorph B B' i q = x := by
      have hc : cartanPartialDiffeomorph B B' i q = cartanMap B q g hEg x i q :=
        congrFun (cartanPartialDiffeomorph_coe B B' i) q
      rw [hc]
      change expMapIntrinsic (I := I) g hEg x
        (show TangentSpace I x from i (B.fixedBasePartialDiffeomorph.symm q)) = x
      rw [B.fixedBasePartialDiffeomorph_symm_center, map_zero]
      exact expMapIntrinsic_zero (I := I) g hEg x
    have hmem := (cartanPartialDiffeomorph B B' i).map_source hq
    rwa [hcenter] at hmem
  · intro y hy v w
    exact cartanPartialDiffeomorph_inner_smul κ h hEh g hEg B B' i hi hRh hRg hy v w

end Assembly

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def HasConstantSectionalCurvature (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  ∀ (p : M) (v w : TangentSpace I p),
    LinearIndependent ℝ ![v, w] → Riemannian.sectionalCurvature g p v w = κ

omit [FiniteDimensional ℝ E] in
private theorem denominator_eq_zero_of_not_linearIndependent
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hdep : ¬ LinearIndependent ℝ ![v, w]) :
    g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 = 0 := by
  have hnonneg : 0 ≤ g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    simpa only [Riemannian.sectionalCurvatureDenominator_def]
      using Riemannian.sectionalCurvatureDenominator_nonneg g x v w
  have hnotpos : ¬ 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    intro hpos
    exact hdep (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      g x v w (by
        simpa only [Riemannian.sectionalCurvatureDenominator_def] using hpos))
  exact le_antisymm (le_of_not_gt hnotpos) hnonneg

theorem hasConstantSectionalCurvature_iff [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) :
    HasConstantSectionalCurvature g κ ↔
      ∀ (x : M) (X Y : TangentSpace I x),
        metricRm04StandardAt g x X Y Y X =
          κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · intro hsec x v w
    by_cases hLI : LinearIndependent ℝ ![v, w]
    · have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
        simpa only [Riemannian.sectionalCurvatureDenominator_def]
          using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
      have hcurv := hsec x v w hLI
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
      field_simp [ne_of_gt hden] at hcurv
      linarith
    · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hLI]
      have hden := denominator_eq_zero_of_not_linearIndependent g x v w hLI
      have hden' : g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w = 0 := by
        simpa only [pow_two] using hden
      rw [hden', mul_zero]
  · intro hsec x v w hLI
    have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
      simpa only [Riemannian.sectionalCurvatureDenominator_def]
        using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hsec x v w]
    field_simp [ne_of_gt hden]

theorem riemannOp_eq_smul_of_hasConstantSectionalCurvature [I.Boundaryless] [T2Space M]
    {g : SmoothRiemannianMetric I M} {κ : ℝ} (hg : HasConstantSectionalCurvature g κ)
    (x : M) (X Y Z : TangentSpace I x) :
    riemannOp (leviCivitaConnection (I := I) g)
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x X Y Z =
      κ • (g.inner x Y Z • X - g.inner x X Z • Y) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)
  exact riemannOp_of_rm g x κ
    (metricRm_of_sec g x κ ((hasConstantSectionalCurvature_iff g κ).mp hg x)) X Y Z

theorem hasConstantSectionalCurvature_of_modelAtlas [I.Boundaryless] [T2Space M]
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N} {κ : ℝ}
    (hh : HasConstantSectionalCurvature h κ) (hA : ModelAtlas g h) :
    HasConstantSectionalCurvature g κ := by
  rw [hasConstantSectionalCurvature_iff] at hh ⊢
  intro x X Y
  obtain ⟨e, hx, he⟩ := hA x
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.source, e y = x :=
    ⟨e.symm x, e.map_target hx, e.right_inv hx⟩
  let L := (PartialDiffeomorph.isLocalDiffeomorphAt J I ∞ e hy).mfderivToContinuousLinearEquiv
    (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨a, rfl⟩ : ∃ a : TangentSpace J y, mfderiv J I e y a = X :=
    ⟨L.symm X, L.apply_symm_apply X⟩
  obtain ⟨b, rfl⟩ : ∃ b : TangentSpace J y, mfderiv J I e y b = Y :=
    ⟨L.symm Y, L.apply_symm_apply Y⟩
  let U : TopologicalSpace.Opens N := ⟨e.source, e.open_source⟩
  have hmet : ∀ z : U, ∀ v w : TangentSpace J z,
      h.inner z.val v w = g.inner (e z.val) (mfderiv J I e z.val v)
        (mfderiv J I e z.val w) := fun z v w => (he z.val z.property v w).symm
  rw [← metricRm04StandardAt_eq_of_partialDiffeomorph_restriction e U subset_rfl h g hmet
      ⟨y, hy⟩ a b b a, hh y a b, he y hy a a, he y hy b b, he y hy a b]

end Curvature

section LineWarped

private def lineMetric : SmoothRiemannianMetric (𝓡 1) (EuclideanSpace ℝ (Fin 1)) :=
  euclideanMetric (E := EuclideanSpace ℝ (Fin 1))

private theorem lineMetric_inner (p : EuclideanSpace ℝ (Fin 1))
    (v w : EuclideanSpace ℝ (Fin 1)) : lineMetric.inner p v w = v 0 * w 0 := by
  unfold lineMetric
  erw [euclideanMetric_inner]
  change inner ℝ v w = v 0 * w 0
  simp [PiLp.inner_apply, mul_comm]

private def lineUnit : Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1),
    (TangentSpace (𝓡 1) : EuclideanSpace ℝ (Fin 1) → Type _)⟯ where
  toFun _ := WithLp.toLp 2 (fun _ => (1 : ℝ))
  contMDiff_toFun := by
    intro x
    erw [contMDiffAt_section]
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const

private theorem lineUnit_parallel (p : EuclideanSpace ℝ (Fin 1))
    (v : TangentSpace (𝓡 1) p) : (leviCivitaConnection lineMetric) lineUnit p v = 0 := by
  have h := (leviCivitaConnection_isMetricCompatible lineMetric).mvfderiv_inner v
    lineUnit.mdifferentiableAt lineUnit.mdifferentiableAt
  have he : (fun x => lineMetric.inner x (lineUnit x) (lineUnit x)) =
      fun _ => (1 : ℝ) := by
    funext x
    erw [lineMetric_inner]
    change (1 : ℝ) * 1 = 1
    exact mul_one 1
  rw [he, mvfderiv_const] at h
  erw [lineMetric_inner, lineMetric_inner] at h
  let a : EuclideanSpace ℝ (Fin 1) := (leviCivitaConnection lineMetric) lineUnit p v
  change (0 : ℝ) = a 0 * 1 + 1 * a 0 at h
  have hz : a 0 = 0 := by linarith
  change a = 0
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi, PiLp.zero_apply] using hz

open DifferentialGeometry.Geometry.Operator

private def lineDepth (p : EuclideanSpace ℝ (Fin 1)) : ℝ := p 0

private theorem lineDepth_smooth :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ lineDepth := by
  change ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
    (fun q : EuclideanSpace ℝ (Fin 1) => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0 q)
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).contDiff.contMDiff

private theorem lineDepth_mfderiv (p : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) lineDepth p =
      PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 := by
  change mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 1) =>
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0 q) p = _
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).mfderiv_eq

private theorem line_comp_depth_deriv
    {φ : ℝ → ℝ} {d : ℝ} (p : EuclideanSpace ℝ (Fin 1))
    (hφ : HasDerivAt φ d (lineDepth p)) (v : EuclideanSpace ℝ (Fin 1)) :
    mvfderiv (𝓡 1) (fun q => φ (lineDepth q)) p v = d * v 0 := by
  have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1)
    (f := lineDepth) (g := φ) p hφ.differentiableAt.mdifferentiableAt
    (lineDepth_smooth.mdifferentiable (by simp) p) v
  erw [lineDepth_mfderiv] at hc
  change mvfderiv (𝓡 1) (fun q => φ (lineDepth q)) p v =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (lineDepth p) (v 0) at hc
  erw [mfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv] at hc
  change mvfderiv (𝓡 1) (fun q => φ (lineDepth q)) p v = v 0 * d at hc
  exact hc.trans (mul_comm _ _)

private def lineExp (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-κ * lineDepth p)

private theorem lineExp_smooth (κ : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (lineExp κ) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul lineDepth_smooth)

private theorem lineExp_deriv (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) :
    mvfderiv (𝓡 1) (lineExp κ) p v =
      (-κ * lineExp κ p) * v 0 := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-κ * s))
      (-κ * Real.exp (-κ * lineDepth p)) (lineDepth p) := by
    simpa only [id_eq, mul_one, mul_comm] using
      ((hasDerivAt_id (lineDepth p)).const_mul (-κ)).exp
  exact line_comp_depth_deriv p hd v

private theorem lineExp_grad (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    gradFun lineMetric (lineExp κ) p =
      (-κ * lineExp κ p) • lineUnit p := by
  apply DifferentialGeometry.Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq
    lineMetric
  intro w
  rw [gradFun_metricDual_mvfderiv]
  erw [lineExp_deriv, lineMetric_inner]
  let w₀ : EuclideanSpace ℝ (Fin 1) := w
  change (-κ * lineExp κ p) * w₀ 0 =
    ((-κ * lineExp κ p) * 1) * w₀ 0
  rw [mul_one]

private theorem lineExp_coefficient_deriv (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) :
    mvfderiv (𝓡 1) (fun q => -κ * lineExp κ q) p v =
      (κ ^ 2 * lineExp κ p) * v 0 := by
  have hd : HasDerivAt (fun s : ℝ => -κ * Real.exp (-κ * s))
      (-κ * (Real.exp (-κ * lineDepth p) * (-κ))) (lineDepth p) := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (lineDepth p)).const_mul (-κ)).exp).const_mul (-κ)
  have hh := line_comp_depth_deriv p hd v
  change mvfderiv (𝓡 1) (fun q => -κ * lineExp κ q) p v =
    (-κ * (lineExp κ p * (-κ))) * v 0 at hh
  rw [hh]
  ring

private theorem lineExp_cov_grad (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) :
    (leviCivitaConnection lineMetric) (gradFun lineMetric (lineExp κ)) p v =
      (κ ^ 2 * Real.exp (-κ * p 0) * v 0) • lineUnit p := by
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun q => -κ * lineExp κ q
  let σ : (q : EuclideanSpace ℝ (Fin 1)) → TangentSpace (𝓡 1) q :=
    fun q => lineUnit q
  let C : CovariantDerivative (𝓡 1) (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : EuclideanSpace ℝ (Fin 1) → Type _) :=
    leviCivitaConnection lineMetric
  let v₀ : TangentSpace (𝓡 1) p := v
  let b : ℝ := κ ^ 2 * lineExp κ p * v 0
  have hg : gradFun lineMetric (lineExp κ) = a • σ :=
    funext (lineExp_grad κ)
  have hcoeff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) a p :=
    (contMDiff_const.mul (lineExp_smooth κ)).mdifferentiable (by simp) p
  have hσ : MDifferentiableAt (𝓡 1) (𝓡 1).tangent (T% σ) p :=
    lineUnit.mdifferentiableAt
  have hleib : C (a • σ) p = a p • C σ p +
      (mvfderiv (𝓡 1) a p).smulRight (σ p) :=
    C.isCovariantDerivativeOnUniv.leibniz hσ hcoeff
  have hv := congrArg
    (fun L : TangentSpace (𝓡 1) p →L[ℝ] TangentSpace (𝓡 1) p => L v₀) hleib
  change C (a • σ) p v₀ =
    a p • (C σ p v₀) + (mvfderiv (𝓡 1) a p v₀) • σ p at hv
  have hparallel : C σ p v₀ = 0 := lineUnit_parallel p v₀
  have hda : mvfderiv (𝓡 1) a p v₀ = b :=
    lineExp_coefficient_deriv κ p v
  have hr := congrArg₂
    (fun (w : TangentSpace (𝓡 1) p) (c : ℝ) => a p • w + c • σ p)
    hparallel hda
  have hz : a p • (0 : TangentSpace (𝓡 1) p) + b • σ p = b • σ p := by
    rw [smul_zero, zero_add]
  have htransport := congrArg
    (fun X : (q : EuclideanSpace ℝ (Fin 1)) → TangentSpace (𝓡 1) q => C X p v₀) hg
  exact htransport.trans (hv.trans (hr.trans hz))

open DifferentialGeometry.Geometry.Curvature

private theorem lineExp_mixed_curvature
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
    (h : SmoothRiemannianMetric J N) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × N) (u z : EuclideanSpace ℝ (Fin 1))
    (v w : TangentSpace J p.2) :
    metricRm04StandardAt
      (lineMetric.warpedProduct h (lineExp κ) (lineExp_smooth κ)
        (fun q => Real.exp_pos (-κ * lineDepth q)))
      p (u, 0) (0, v) (0, w) (z, 0) =
      -κ ^ 2 * Real.exp (-2 * κ * p.1 0) * u 0 * z 0 * h.inner p.2 v w := by
  have hm := metricRm04StandardAt_warpedProduct_mixed lineMetric h
    (lineExp κ) (lineExp_smooth κ)
    (fun q => Real.exp_pos (-κ * lineDepth q)) p u z v w
  have hg := lineExp_cov_grad κ p.1 u
  have hp := congrArg
    (fun a : TangentSpace (𝓡 1) p.1 => lineMetric.inner p.1 z a) hg
  have hs : lineMetric.inner p.1 z
      ((κ ^ 2 * Real.exp (-κ * p.1 0) * u 0) • lineUnit p.1) =
      z 0 * (κ ^ 2 * Real.exp (-κ * p.1 0) * u 0) := by
    erw [lineMetric_inner]
    change z 0 * ((κ ^ 2 * Real.exp (-κ * p.1 0) * u 0) * 1) = _
    rw [mul_one]
  have he : Real.exp (-κ * p.1 0) ^ 2 = Real.exp (-2 * κ * p.1 0) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine hm.trans ?_
  rw [hp.trans hs]
  change -(Real.exp (-κ * p.1 0) * h.inner p.2 v w) *
    (z 0 * (κ ^ 2 * Real.exp (-κ * p.1 0) * u 0)) = _
  rw [← he]
  ring

private theorem lineExp_square (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    lineExp κ p ^ 2 = Real.exp (-2 * κ * p 0) := by
  change Real.exp (-κ * p 0) ^ 2 = Real.exp (-2 * κ * p 0)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem lineExp_grad_norm (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    lineMetric.inner p (gradFun lineMetric (lineExp κ) p)
      (gradFun lineMetric (lineExp κ) p) =
      κ ^ 2 * Real.exp (-2 * κ * p 0) := by
  erw [lineExp_grad, lineMetric_inner]
  change ((-κ * lineExp κ p) * 1) * ((-κ * lineExp κ p) * 1) = _
  rw [← lineExp_square κ p]
  ring

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

private abbrev lineWarped (h : SmoothRiemannianMetric J N) (κ : ℝ) :=
  lineMetric.warpedProduct h (lineExp κ) (lineExp_smooth κ)
    (fun q => Real.exp_pos (-κ * lineDepth q))

private theorem lineWarped_triple (h : SmoothRiemannianMetric J N) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × N) (a b c : F) :
    metricRm04StandardAt (lineWarped h κ) p
      (0, a) (0, b) (0, c) (lineUnit p.1, 0) = 0 := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let Rf : F → F → F → F → ℝ := metricRm04StandardAt h p.2
  have hRf : IsAlgCurvForm Rf :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule h p.2)
  have hh := metricRm04StandardAt_warpedProduct_vertical lineMetric h
    (lineExp κ) (lineExp_smooth κ)
    (fun q => Real.exp_pos (-κ * lineDepth q)) p a b c 0 (lineUnit p.1)
  have ha : h.inner p.2 0 a = 0 := by rw [map_zero]; rfl
  have hb : h.inner p.2 0 b = 0 := by rw [map_zero]; rfl
  have hz : metricRm04StandardAt h p.2 a b c 0 = 0 := IsAlgCurvForm.apply_eq_zero_of_last_eq_zero hRf a b c
  erw [hz, ha, hb] at hh
  erw [hh]
  ring

private theorem lineWarped_mixed (h : SmoothRiemannianMetric J N) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × N) (a b : F) :
    metricRm04StandardAt (lineWarped h κ) p
      (lineUnit p.1, 0) (0, a) (0, b) (lineUnit p.1, 0) =
      -κ ^ 2 * Real.exp (-2 * κ * p.1 0) * h.inner p.2 a b := by
  have hh := lineExp_mixed_curvature h κ p (lineUnit p.1) (lineUnit p.1) a b
  change metricRm04StandardAt (lineWarped h κ) p
      (lineUnit p.1, 0) (0, a) (0, b) (lineUnit p.1, 0) =
      -κ ^ 2 * Real.exp (-2 * κ * p.1 0) * 1 * 1 * h.inner p.2 a b at hh
  simpa only [mul_one] using hh

private theorem lineWarped_vertical (h : SmoothRiemannianMetric J N) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × N) (a b : F) :
    metricRm04StandardAt (lineWarped h κ) p (0, a) (0, b) (0, b) (0, a) =
      Real.exp (-2 * κ * p.1 0) * (metricRm04StandardAt h p.2 a b b a -
        κ ^ 2 * Real.exp (-2 * κ * p.1 0) *
          (h.inner p.2 a a * h.inner p.2 b b - h.inner p.2 a b ^ 2)) := by
  have hh := metricRm04StandardAt_warpedProduct_vertical lineMetric h
    (lineExp κ) (lineExp_smooth κ)
    (fun q => Real.exp_pos (-κ * lineDepth q)) p a b b a 0
  rw [lineExp_square, lineExp_grad_norm] at hh
  exact hh.trans (by ring)

private theorem lineWarped_pair (h : SmoothRiemannianMetric J N) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × N) (a b : EuclideanSpace ℝ (Fin 1) × F) :
    (lineWarped h κ).inner p a b = a.1 0 * b.1 0 +
      Real.exp (-2 * κ * p.1 0) * h.inner p.2 a.2 b.2 := by
  erw [SmoothRiemannianMetric.warpedProduct_inner, lineMetric_inner]
  rw [lineExp_square]

omit [FiniteDimensional ℝ F] in
private theorem line_vector_split (p : EuclideanSpace ℝ (Fin 1))
    (a : EuclideanSpace ℝ (Fin 1) × F) :
    a.1 0 • (lineUnit p, (0 : F)) + (0, a.2) = a := by
  apply Prod.ext
  · ext i
    have hi : i = 0 := Subsingleton.elim _ _
    change a.1 0 * 1 + 0 = a.1 i
    rw [hi, mul_one, add_zero]
  · change a.1 0 • (0 : F) + a.2 = a.2
    rw [smul_zero, zero_add]

private theorem lineWarped_sectional_expansion
    (h : SmoothRiemannianMetric J N) (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1) × N)
    (v w : EuclideanSpace ℝ (Fin 1) × F) :
    metricRm04StandardAt (lineWarped h κ) p v w w v =
      (v.1 0) ^ 2 * (-κ ^ 2 * Real.exp (-2 * κ * p.1 0) * h.inner p.2 w.2 w.2) -
      2 * v.1 0 * w.1 0 * (-κ ^ 2 * Real.exp (-2 * κ * p.1 0) * h.inner p.2 v.2 w.2) +
      (w.1 0) ^ 2 * (-κ ^ 2 * Real.exp (-2 * κ * p.1 0) * h.inner p.2 v.2 v.2) +
      Real.exp (-2 * κ * p.1 0) * (metricRm04StandardAt h p.2 v.2 w.2 w.2 v.2 -
        κ ^ 2 * Real.exp (-2 * κ * p.1 0) *
          (h.inner p.2 v.2 v.2 * h.inner p.2 w.2 w.2 - h.inner p.2 v.2 w.2 ^ 2)) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let R : (EuclideanSpace ℝ (Fin 1) × F) → (EuclideanSpace ℝ (Fin 1) × F) →
      (EuclideanSpace ℝ (Fin 1) × F) → (EuclideanSpace ℝ (Fin 1) × F) → ℝ :=
    metricRm04StandardAt (lineWarped h κ) p
  have hR : IsAlgCurvForm R :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (lineWarped h κ) p)
  have hs := IsAlgCurvForm.sectional_expansion hR (lineUnit p.1, (0 : F)) (0, v.2) (0, w.2)
    (v.1 0) (w.1 0) (lineWarped_triple h κ p v.2 w.2 v.2)
    (lineWarped_triple h κ p v.2 w.2 w.2)
  erw [line_vector_split p.1 v, line_vector_split p.1 w] at hs
  change R v w w v = _
  refine hs.trans ?_
  change (v.1 0) ^ 2 * metricRm04StandardAt (lineWarped h κ) p
      (lineUnit p.1, 0) (0, w.2) (0, w.2) (lineUnit p.1, 0) -
    2 * v.1 0 * w.1 0 * metricRm04StandardAt (lineWarped h κ) p
      (lineUnit p.1, 0) (0, v.2) (0, w.2) (lineUnit p.1, 0) +
    (w.1 0) ^ 2 * metricRm04StandardAt (lineWarped h κ) p
      (lineUnit p.1, 0) (0, v.2) (0, v.2) (lineUnit p.1, 0) +
    metricRm04StandardAt (lineWarped h κ) p (0, v.2) (0, w.2) (0, w.2) (0, v.2) = _
  rw [lineWarped_mixed, lineWarped_mixed, lineWarped_mixed, lineWarped_vertical]

private theorem lineExp_sectional
    (h : SmoothRiemannianMetric J N) (κ : ℝ) (p : EuclideanSpace ℝ (Fin 1) × N)
    (v w : EuclideanSpace ℝ (Fin 1) × F) :
    let G := lineMetric.warpedProduct h (lineExp κ) (lineExp_smooth κ)
      (fun q => Real.exp_pos (-κ * lineDepth q))
    metricRm04StandardAt G p v w w v =
      Real.exp (-2 * κ * p.1 0) * metricRm04StandardAt h p.2 v.2 w.2 w.2 v.2 -
      κ ^ 2 * (G.inner p v v * G.inner p w w - G.inner p v w ^ 2) := by
  change metricRm04StandardAt (lineWarped h κ) p v w w v = _
  rw [lineWarped_sectional_expansion]
  change _ = Real.exp (-2 * κ * p.1 0) * metricRm04StandardAt h p.2 v.2 w.2 w.2 v.2 -
    κ ^ 2 * ((lineWarped h κ).inner p v v * (lineWarped h κ).inner p w w -
      (lineWarped h κ).inner p v w ^ 2)
  rw [lineWarped_pair, lineWarped_pair, lineWarped_pair]
  exact exponentialWarpedEnd_sectionalCurvatureNumerator_identity κ (Real.exp (-2 * κ * p.1 0))
    (v.1 0) (w.1 0) (h.inner p.2 v.2 v.2) (h.inner p.2 w.2 w.2)
    (h.inner p.2 v.2 w.2) (metricRm04StandardAt h p.2 v.2 w.2 w.2 v.2)

end LineWarped

section HyperbolicModel

private def hypBase : ModelCoordinates →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj (2 : Fin 3))

private def hypFiber : ModelCoordinates →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj (Fin.castSucc i))

private def hypJoin :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ModelCoordinates :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _),
      (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _),
      (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)])

private theorem hypBase_apply (p : ModelCoordinates) : hypBase p 0 = p 2 := rfl

private theorem hypFiber_apply (p : ModelCoordinates) (i : Fin 2) :
    hypFiber p i = p (Fin.castSucc i) := rfl

private theorem hyp_inner_eq (p v w : ModelCoordinates) :
    coordinateInner .hyperbolic p v w = hypBase v 0 * hypBase w 0 +
      Real.exp (-2 * 1 * hypBase p 0) * inner ℝ (hypFiber v) (hypFiber w) := by
  have he : Real.exp (-2 * 1 * p 2) = Real.exp (-p 2) * Real.exp (-p 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hypBase_apply, hypBase_apply, hypBase_apply, he]
  simp only [coordinateInner, coordinateCoframe, Fin.sum_univ_three, PiLp.inner_apply,
    Fin.sum_univ_two, hypFiber_apply]
  simp
  ring

private def hypSplit : Diffeomorph (𝓡 3) ((𝓡 1).prod (𝓡 2)) ModelCoordinates
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ∞ where
  toFun p := (hypBase p, hypFiber p)
  invFun q := hypJoin q
  left_inv p := by
    ext j
    fin_cases j <;> simp [hypBase, hypFiber, hypJoin]
  right_inv q := by
    ext i
    · fin_cases i
      simp [hypBase, hypJoin]
    · fin_cases i <;> simp [hypFiber, hypJoin]
  contMDiff_toFun := hypBase.contDiff.contMDiff.prodMk hypFiber.contDiff.contMDiff
  contMDiff_invFun := hypJoin.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

private theorem hypSplit_mfderiv (p : ModelCoordinates) (v : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) hypSplit p v = (hypBase v, hypFiber v) := by
  have h := mfderiv_prodMk (I := 𝓡 3) (I' := 𝓡 1) (I'' := 𝓡 2)
    (hypBase.mdifferentiableAt (x := p)) (hypFiber.mdifferentiableAt (x := p))
  change mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) (fun x => (hypBase x, hypFiber x)) p v = _
  rw [h, hypBase.mfderiv_eq, hypFiber.mfderiv_eq]
  rfl

private abbrev hypWarped :=
  lineWarped (euclideanMetric (E := EuclideanSpace ℝ (Fin 2))) 1

private theorem coordinateModelMetric_hyperbolic_eq :
    coordinateModelMetric .hyperbolic =
      Diffeomorph.pullbackMetricCross hypWarped hypSplit := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetricCross_inner, hypSplit_mfderiv, hypSplit_mfderiv]
  erw [coordinateModelMetric_inner, lineWarped_pair]
  exact hyp_inner_eq p v w

theorem coordinateModelMetric_hyperbolic_hasConstantSectionalCurvature :
    HasConstantSectionalCurvature (coordinateModelMetric .hyperbolic) (-1) := by
  rw [hasConstantSectionalCurvature_iff, coordinateModelMetric_hyperbolic_eq]
  intro p X Y
  rw [metricRm04Standard_pullbackCross, Diffeomorph.pullbackMetricCross_inner,
    Diffeomorph.pullbackMetricCross_inner, Diffeomorph.pullbackMetricCross_inner,
    hypSplit_mfderiv, hypSplit_mfderiv]
  have hs := lineExp_sectional (euclideanMetric (E := EuclideanSpace ℝ (Fin 2))) 1
    (hypSplit p) (hypBase X, hypFiber X) (hypBase Y, hypFiber Y)
  have hz : ∀ (q : EuclideanSpace ℝ (Fin 2)) (a b : TangentSpace (𝓡 2) q),
      metricRm04StandardAt (euclideanMetric (E := EuclideanSpace ℝ (Fin 2))) q a b b a = 0 := by
    intro q a b
    rw [metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero]
    rfl
  have h0 := hz (hypSplit p).2 (hypFiber X) (hypFiber Y)
  dsimp only at hs
  refine hs.trans ?_
  simp only [hypWarped, lineWarped]
  linear_combination Real.exp (-2 * 1 * (hypSplit p).1 0) * h0

end HyperbolicModel

section HyperbolicCurvatureNegOne

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem riemannOp_eq_of_metric_eqOn_of_sectionalCurvature_eq
    [T2Space M]
    (g g' : SmoothRiemannianMetric I M) {W : Set M} (hW : IsOpen W)
    (heq : ∀ q ∈ W, g'.inner q = g.inner q) (κ : ℝ)
    (hsec : ∀ q ∈ W, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → Riemannian.sectionalCurvature g q v w = κ)
    {q : M} (hq : q ∈ W) (X Y Z : TangentSpace I q) :
    Curvature.riemannOp (Connection.leviCivitaConnection g')
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g') q X Y Z =
      κ • (g'.inner q Y Z • X - g'.inner q X Z • Y) := by
  let _ : CompleteSpace E₃ := FiniteDimensional.complete ℝ E₃
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 3 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  apply Curvature.riemannOp_of_rm g' q κ _ X Y Z
  apply Curvature.metricRm_of_sec g' q κ
  intro v w
  rw [DifferentialGeometry.metricRm04StandardAt_congr_metric g g' hW heq hq,
    heq q hq]
  exact Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq g κ q (hsec q hq) v w

private theorem modelAtlas_of_curvature_neg_one_sigmaCompact
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ q (v w : TangentSpace I q), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g q v w = -1) :
    ModelAtlas g (DifferentialGeometry.Hyperboloid.riemannianMetric (E := E₃)) := by
  intro p
  obtain ⟨g', W, hg', hW, hpW, heq, _⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g (isCompact_singleton (x := p))
  have hR (q : M) (hq : q ∈ W) (X Y Z : TangentSpace I q) :
      Curvature.riemannOp (Connection.leviCivitaConnection g')
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g') q X Y Z =
        (-1 : ℝ) • (g'.inner q Y Z • X - g'.inner q X Z • Y) :=
    riemannOp_eq_of_metric_eqOn_of_sectionalCurvature_eq g g' hW heq (-1)
      (fun z _ => hsec z) hq X Y Z
  obtain ⟨Φ, hpΦ, hΦW, hΦ⟩ :=
    DifferentialGeometry.Geometry.Hyperbolic.exists_local_isometry_to_hyperboloid_of_curvature_neg_one
      g' hg' hW p (hpW (Set.mem_singleton p)) hR
  refine ⟨Φ, hpΦ, ?_⟩
  intro y hy v w
  have h := hΦ y hy v w
  rw [heq _ (hΦW y hy)] at h
  exact h

private theorem hasThurstonAtlas_hyperbolic_of_curvature_neg_one_sigmaCompact
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ q (v w : TangentSpace I q), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g q v w = -1) :
    HasThurstonAtlas g .hyperbolic := by
  intro x
  obtain ⟨φ, hx, hφ⟩ := modelAtlas_of_curvature_neg_one_sigmaCompact g hsec x
  obtain ⟨e, he, hmetric⟩ := DifferentialGeometry.Hyperboloid.hasThurstonAtlas_riemannianMetric (φ.symm x)
  refine ⟨e.trans φ, ⟨hx, he⟩, ?_⟩
  intro p hp v w
  have hed := e.mdifferentiableAt (by decide) hp.1
  have hep : e p ∈ φ.source := hp.2
  have hφd : MDifferentiableAt (𝓡 3) I φ (e p) := φ.mdifferentiableAt (by decide) hep
  change g.inner (φ (e p))
    (mfderiv (𝓡 3) I (φ ∘ e) p v) (mfderiv (𝓡 3) I (φ ∘ e) p w) =
    coordinateInner .hyperbolic p
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) (NormedSpace.fromTangentSpace (𝕜 := ℝ) p w)
  rw [mfderiv_comp_apply p hφd hed, mfderiv_comp_apply p hφd hed,
    hφ (e p) hep]
  exact hmetric p hp.1 v w

theorem hasThurstonAtlas_hyperbolic_of_curvature_neg_one
    (g : SmoothRiemannianMetric I M)
    (hcurvature : HasConstantSectionalCurvature g (-1)) :
    HasThurstonAtlas g .hyperbolic := by
  intro x
  let hH : H ≃ₜ E₃ := I.toHomeomorph
  let _ : T2Space H := hH.symm.t2Space
  let _ : SecondCountableTopology H := hH.secondCountableTopology
  let _ : LocallyCompactSpace H := hH.locallyCompactSpace_iff.mpr inferInstance
  let _ : ChartedSpace H ModelCoordinates := hH.chartedSpace
  let U : TopologicalSpace.Opens M := ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  let xU : U := ⟨x, mem_chart_source H x⟩
  let A : U ≃ₜ (chartAt H x).target := (chartAt H x).toHomeomorphSourceTarget
  let _ : T2Space U := A.symm.t2Space
  let _ : SecondCountableTopology U := A.secondCountableTopology
  let _ : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  let _ : SigmaCompactSpace U := inferInstance
  let gU := g.restrictOpen U
  have hsecU : ∀ q (v w : TangentSpace I q), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature gU q v w = -1 := by
    intro q v w hvw
    change Riemannian.sectionalCurvature (g.restrictOpen U) q v w = -1
    rw [Riemannian.sectionalCurvature_restrictOpen]
    exact hcurvature (q : M) v w hvw
  obtain ⟨e, hx, he⟩ := hasThurstonAtlas_hyperbolic_of_curvature_neg_one_sigmaCompact gU hsecU xU
  let j := Topology.PartialDiffeomorph.subtypeVal (I := I) U ⟨xU⟩
  have hj : j.source = Set.univ := U.openPartialHomeomorphSubtypeCoe_source _
  have hsource : e.symm xU ∈ (e.trans j).source := by
    refine ⟨e.map_target hx, ?_⟩
    change e (e.symm xU) ∈ j.source
    rw [hj]
    exact Set.mem_univ _
  have hbase : (e.trans j) (e.symm xU) = x := congrArg Subtype.val (e.right_inv hx)
  refine ⟨e.trans j, ?_, ?_⟩
  · rw [← hbase]
    exact (e.trans j).map_source hsource
  · intro p hp v w
    have heD := e.mdifferentiableAt (by decide) hp.1
    have hjD : MDifferentiableAt I I (Subtype.val : U → M) (e p) :=
      (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by decide)
    have hcomp : (e.trans j : ModelCoordinates → M) = Subtype.val ∘ e := by
      funext z
      rw [PartialDiffeomorph.trans_apply]
      rfl
    rw [hcomp]
    dsimp only [Function.comp_apply]
    rw [mfderiv_comp_apply p hjD heD, mfderiv_comp_apply p hjD heD,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    exact he p hp.1 v w

end HyperbolicCurvatureNegOne

section Thurston

theorem sphericalModelMetric_hasConstantSectionalCurvature :
    HasConstantSectionalCurvature sphericalModelMetric 1 :=
  (hasConstantSectionalCurvature_iff _ 1).mpr fun x X Y => by
    rw [one_mul]
    exact roundMetric_sec_value x X Y

theorem euclideanModelMetric_hasConstantSectionalCurvature :
    HasConstantSectionalCurvature euclideanModelMetric 0 :=
  (hasConstantSectionalCurvature_iff _ 0).mpr fun x X Y => by
    rw [zero_mul, metricRm04StandardAt_apply]
    simp only [euclideanModelMetric, euclideanMetric_metricRm04At_eq_zero]
    rfl

def constantCurvatureModel (κ : ℝ) : ThurstonModel :=
  if κ = 1 then .spherical else if κ = 0 then .euclidean else .hyperbolic

theorem constantCurvatureModel_one : constantCurvatureModel 1 = .spherical := by
  simp [constantCurvatureModel]

theorem constantCurvatureModel_zero : constantCurvatureModel 0 = .euclidean := by
  simp [constantCurvatureModel]

theorem constantCurvatureModel_neg_one : constantCurvatureModel (-1) = .hyperbolic := by
  norm_num [constantCurvatureModel]

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem hasThurstonAtlas_spherical_of_hasConstantSectionalCurvature [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hg : HasConstantSectionalCurvature g 1) : HasThurstonAtlas g .spherical := by
  have : Nonempty RoundThree := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact modelAtlas_of_riemannOp_eq_smul 1 g sphericalModelMetric hcomplete
    sphericalModel_complete (riemannOp_eq_smul_of_hasConstantSectionalCurvature hg)
    (riemannOp_eq_smul_of_hasConstantSectionalCurvature
      sphericalModelMetric_hasConstantSectionalCurvature)

theorem hasThurstonAtlas_euclidean_of_hasConstantSectionalCurvature [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hg : HasConstantSectionalCurvature g 0) : HasThurstonAtlas g .euclidean :=
  modelAtlas_of_riemannOp_eq_smul 0 g euclideanModelMetric hcomplete
    euclideanModel_complete (riemannOp_eq_smul_of_hasConstantSectionalCurvature hg)
    (riemannOp_eq_smul_of_hasConstantSectionalCurvature
      euclideanModelMetric_hasConstantSectionalCurvature)

theorem hasThurstonAtlas_hyperbolic_of_hasConstantSectionalCurvature [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hg : HasConstantSectionalCurvature g (-1)) : HasThurstonAtlas g .hyperbolic := by
  have _ : RiemannianMetricComplete g := hcomplete
  exact hasThurstonAtlas_hyperbolic_of_curvature_neg_one g hg

theorem hasThurstonAtlas_of_constantCurvature [SigmaCompactSpace M] {κ : ℝ}
    (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1)
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hg : HasConstantSectionalCurvature g κ) :
    HasThurstonAtlas g (constantCurvatureModel κ) := by
  rcases hκ with rfl | rfl | rfl
  · rw [constantCurvatureModel_one]
    exact hasThurstonAtlas_spherical_of_hasConstantSectionalCurvature g hcomplete hg
  · rw [constantCurvatureModel_zero]
    exact hasThurstonAtlas_euclidean_of_hasConstantSectionalCurvature g hcomplete hg
  · rw [constantCurvatureModel_neg_one]
    exact hasThurstonAtlas_hyperbolic_of_hasConstantSectionalCurvature g hcomplete hg

theorem hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical
    {g : SmoothRiemannianMetric I M} (hA : HasThurstonAtlas g .spherical) :
    HasConstantSectionalCurvature g 1 :=
  hasConstantSectionalCurvature_of_modelAtlas
    sphericalModelMetric_hasConstantSectionalCurvature hA

theorem hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean
    {g : SmoothRiemannianMetric I M} (hA : HasThurstonAtlas g .euclidean) :
    HasConstantSectionalCurvature g 0 :=
  hasConstantSectionalCurvature_of_modelAtlas
    euclideanModelMetric_hasConstantSectionalCurvature hA

theorem hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic
    {g : SmoothRiemannianMetric I M} (hA : HasThurstonAtlas g .hyperbolic) :
    HasConstantSectionalCurvature g (-1) :=
  hasConstantSectionalCurvature_of_modelAtlas
    coordinateModelMetric_hyperbolic_hasConstantSectionalCurvature
    ((coordinateModelAtlas_iff_actualModelAtlas g .hyperbolic).mp hA)

theorem hasConstantSectionalCurvature_of_hasThurstonAtlas {κ : ℝ}
    (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1)
    {g : SmoothRiemannianMetric I M} (hA : HasThurstonAtlas g (constantCurvatureModel κ)) :
    HasConstantSectionalCurvature g κ := by
  rcases hκ with rfl | rfl | rfl
  · rw [constantCurvatureModel_one] at hA
    exact hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical hA
  · rw [constantCurvatureModel_zero] at hA
    exact hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean hA
  · rw [constantCurvatureModel_neg_one] at hA
    exact hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic hA

theorem hasThurstonAtlas_iff_hasConstantSectionalCurvature [SigmaCompactSpace M] {κ : ℝ}
    (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1)
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) :
    HasThurstonAtlas g (constantCurvatureModel κ) ↔ HasConstantSectionalCurvature g κ :=
  ⟨hasConstantSectionalCurvature_of_hasThurstonAtlas hκ,
    hasThurstonAtlas_of_constantCurvature hκ g hcomplete⟩

end Thurston

end DifferentialGeometry.Geometry
