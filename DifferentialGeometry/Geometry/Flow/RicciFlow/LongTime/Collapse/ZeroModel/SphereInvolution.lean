module

public import DifferentialGeometry.Geometry.Curvature.Surface.PositiveCurvatureSphere
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Topology.Manifold.PrescribedVelocityHomotopy
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalInvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceIsometryInvariantRoundMetric
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
public import DifferentialGeometry.Topology.Morse.EuclideanModelReverse

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Metric Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Morse
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]

theorem exists_antipodal_diffeomorph_of_scalar_pos_involution (o : SmoothOrientation (𝓡 2) S)
    (g : SmoothRiemannianMetric (𝓡 2) S) (hscal : ∀ x, 0 < metricScalarAt g x)
    (τ : S → S) (hτ : ContMDiff (𝓡 2) (𝓡 2) ∞ τ) (hτinv : ∀ x, τ (τ x) = x)
    (hτfree : ∀ x, τ x ≠ x)
    (hτiso : ∀ x (v w : TangentSpace (𝓡 2) x),
      g.inner (τ x) (mfderiv (𝓡 2) (𝓡 2) τ x v) (mfderiv (𝓡 2) (𝓡 2) τ x w) = g.inner x v w) :
    ∃ Φ : Metric.sphere (0 : E3) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, ∀ x, Φ (-x) = τ (Φ x) := by
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 2) o
  let O2 : ManifoldOrientation (𝓡 2) S 2 :=
    Eq.rec (motive := fun m _ => ManifoldOrientation (𝓡 2) S m) O finrank_euclideanSpace_fin
  have hsc : SimplyConnectedSpace S := Surface.simplyConnectedSpace_of_scalar_pos O2 g hscal
  let τD : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S :=
    { toEquiv := ⟨τ, τ, hτinv, hτinv⟩, contMDiff_toFun := hτ, contMDiff_invFun := hτ }
  have hτD : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g τD = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    exact hτiso x v w
  let _ := euclideanModelMorseModelChartedSpace 2 S
  have hMM : IsManifold 𝓘(ℝ, MM2) ∞ S := isManifold_euclideanModelMorseModel (n := 2) (M := S)
  let Ψ : S ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ S := euclideanModelMorseModelDiffeomorph
  have hscal' : ∀ x, 0 < metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) x := fun x => by
    rw [DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g Ψ x]
    exact hscal _
  let τN : S ≃ₘ⟮𝓘(ℝ, MM2), 𝓘(ℝ, MM2)⟯ S := Ψ.trans (τD.trans Ψ.symm)
  have hτN : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) τN =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ := by
    have he : τN.trans Ψ = Ψ.trans τD := Diffeomorph.ext fun x => Ψ.apply_symm_apply _
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
      he, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric g τD, hτD]
  obtain ⟨h₁, hsec₁, hinv₁⟩ :=
    DifferentialGeometry.Geometry.exists_isometryInvariant_roundMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ)
      hscal'
  have hτN₁ := hinv₁ τN hτN
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := S) (n := 2) (by norm_num) (by simp) h₁ 1 one_pos hsec₁
  let _ : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hΦm : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (roundMetric (E := E3) (n := 2)) Φ = h₁ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hΦ x v w, one_mul]
  let σ : Metric.sphere (0 : E3) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1 :=
    Φ.symm.trans (τN.trans Φ)
  have hσm : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (roundMetric (E := E3) (n := 2)) σ = roundMetric := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
      ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hΦm,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric h₁ τN, hτN₁, ← hΦm,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, Diffeomorph.symm_trans_self,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  have hσl : localPullMetric (roundMetric (E := E3) (n := 2)) σ σ.isLocalDiffeomorph =
      roundMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hx := congrArg (fun m : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : E3) 1) =>
      m.inner x v w) hσm
    simp only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner] at hx
    rw [localPullMetric_inner]
    exact hx
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_localPullMetric_roundMetric_eq (E := E3) (n := 2)
    (by norm_num) σ.isLocalDiffeomorph hσl
  have hσ : ∀ x, σ x = Φ (τ (Φ.symm x)) := fun x => rfl
  have heσ : ∀ x : Metric.sphere (0 : E3) 1, e (x : E3) = (σ x : E3) := fun x => by
    rw [← he]
    rfl
  have heEq : e = LinearIsometryEquiv.neg ℝ := by
    refine LinearIsometryEquiv.eq_neg_of_involutive_of_forall_unit_ne e ?_ ?_
    · intro y hy
      let y' : Metric.sphere (0 : E3) 1 := ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩
      have h1 := heσ y'
      have h2 := heσ (σ y')
      rw [← h1] at h2
      rw [h2, hσ, hσ, Φ.symm_apply_apply, hτinv, Φ.apply_symm_apply]
    · intro y hy hfix
      let y' : Metric.sphere (0 : E3) 1 := ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩
      have h1 := heσ y'
      rw [hfix] at h1
      have h3 : σ y' = y' := (Subtype.ext h1).symm
      rw [hσ] at h3
      apply hτfree (Φ.symm y')
      apply Φ.injective
      exact h3.trans (Φ.apply_symm_apply y').symm
  have heneg : ∀ x : Metric.sphere (0 : E3) 1, σ x = -x := by
    intro x
    apply Subtype.ext
    rw [← heσ, coe_neg_sphere, heEq]
    rfl
  refine ⟨Φ.symm.trans Ψ, fun x => ?_⟩
  have hx : -x = Φ (τ (Φ.symm x)) := (heneg x).symm.trans (hσ x)
  change Ψ (Φ.symm (-x)) = τ (Ψ (Φ.symm x))
  rw [hx, Φ.symm_apply_apply]
  rfl

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel
