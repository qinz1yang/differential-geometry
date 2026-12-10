module

public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointInterpolation
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
public import DifferentialGeometry.Geometry.Exponential.IsometryEquivariance

public section
section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (TangentSpace I : M → Type _)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicExpVariation_contMDiffOn
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (γ : ℝ → M)
    (W : ∀ t, TangentSpace I (γ t)) {U : Set ℝ} (hU : IsOpen U)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, W t⟩ : TangentBundle I M)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => expMapIntrinsic (I := I) g hEnorm (γ p.2) (p.1 • W p.2))
      (univ ×ˢ U) := by
  intro p hp
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : ℝ × ℝ => (⟨γ q.2, W q.2⟩ : TangentBundle I M)) p :=
    ((hW p.2 hp.2).contMDiffAt (hU.mem_nhds hp.2)).comp p contMDiffAt_snd
  have hlaunch : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : ℝ × ℝ => (⟨γ q.2, q.1 • W q.2⟩ : TangentBundle I M)) p := by
    rw [Bundle.contMDiffAt_totalSpace_iff] at hs ⊢
    refine ⟨hs.1, ?_⟩
    let e := trivializationAt E (TangentSpace I) (γ p.2)
    apply (contMDiffAt_fst.smul hs.2).congr_of_eventuallyEq
    have he : ∀ᶠ q in 𝓝 p, γ q.2 ∈ e.baseSet :=
      hs.1.continuousAt (e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (γ p.2)))
    filter_upwards [he] with q hq
    exact (e.linear ℝ hq).map_smul q.1 (W q.2)
  exact ((Exponential.Intrinsic.intrinsicExp_smooth g hEnorm).contMDiffAt.comp p hlaunch).contMDiffWithinAt

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicExpVariation_radial
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (γ : ℝ → M)
    (W : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    let c := fun s => expMapIntrinsic (I := I) g hEnorm (γ t) (s • W t)
    IsGeodesic (I := I) g c ∧ c 0 = γ t ∧
      (mfderiv 𝓘(ℝ, ℝ) I c 0 1 : E) = (W t : E) := by
  have heq : (fun s => expMapIntrinsic (I := I) g hEnorm (γ t) (s • W t)) =
      intrinsicGeodesic (I := I) g hEnorm (γ t) (W t) := by
    funext s
    exact intrinsicGeodesic_smul g hEnorm (γ t) (W t) s
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact intrinsicGeodesic_isGeodesic g hEnorm (γ t) (W t)
  · exact (congrFun heq 0).trans (intrinsicGeodesic_zero g hEnorm (γ t) (W t))
  · rw [heq]
    exact intrinsicGeodesic_mfderiv_zero g hEnorm (γ t) (W t)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicExpVariation_twisted
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (L : ℝ)
    (hγ : γ L = F (γ 0))
    (hW : (W L : E) = (mfderiv I I F (γ 0) (W 0) : E)) (s : ℝ) :
    expMapIntrinsic (I := I) g hEnorm (γ L) (s • W L) =
      F (expMapIntrinsic (I := I) g hEnorm (γ 0) (s • W 0)) := by
  rw [Exponential.expMapIntrinsic_isometry g hEnorm F hF, map_smul]
  rw [hW, hγ]

end DifferentialGeometry.Geometry.Comparison.Variation

end

end

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_twisted_endpoint_variation (g : SmoothRiemannianMetric I M)
    (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (htw : γ L = F (γ 0)) (v : TangentSpace I (γ 0)) :
    ∃ (δ : ℝ) (f : ℝ × ℝ → M), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ Ioo (-δ) (L + δ)) ∧
      (∀ t, f (0, t) = γ t) ∧
      (∀ s, f (s, L) = F (f (s, 0))) ∧
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, 0)) 0 1 : E) = (v : E) ∧
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, L)) 0 1 : E) =
        (mfderiv I I F (γ 0) v : E) ∧
      (∀ t, IsGeodesic (I := I) g (fun s => f (s, t))) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g p w
  let D : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ L) :=
    (mfderiv I I F (γ 0)).toLinearMap
  obtain ⟨δ, W, hδ, hW, hW0, hWL, _⟩ :=
    exists_smooth_endpoint_interpolation g γ hγ hL D v
  let f : ℝ × ℝ → M := fun p => expMapIntrinsic (I := I) g hEnorm (γ p.2) (p.1 • W p.2)
  have hrad := intrinsicExpVariation_radial g hEnorm γ W
  refine ⟨δ, f, hδ, ?_, fun t => (hrad t).2.1, ?_, ?_, ?_, fun t => (hrad t).1⟩
  · have hs := intrinsicExpVariation_contMDiffOn g hEnorm γ W isOpen_Ioo hW
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
    exact hs
  · intro s
    apply intrinsicExpVariation_twisted g hEnorm F hF γ W L htw
    exact hWL.trans (congrArg D hW0.symm)
  · exact (hrad 0).2.2.trans hW0
  · exact (hrad L).2.2.trans hWL

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_twisted_variation_of_field (g : SmoothRiemannianMetric I M)
    (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) {U : Set ℝ} (hU : IsOpen U)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, W t⟩ : TangentBundle I M)) U) (L : ℝ)
    (htw : γ L = F (γ 0))
    (hWL : (W L : E) = (mfderiv I I F (γ 0) (W 0) : E)) :
    ∃ f : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ U) ∧
      (∀ t, f (0, t) = γ t) ∧
      (∀ s, f (s, L) = F (f (s, 0))) ∧
      (∀ t, (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, t)) 0 1 : E) = (W t : E)) ∧
      (∀ t, IsGeodesic (I := I) g (fun s => f (s, t))) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g p w
  let f : ℝ × ℝ → M := fun p => expMapIntrinsic (I := I) g hEnorm (γ p.2) (p.1 • W p.2)
  have hrad := intrinsicExpVariation_radial g hEnorm γ W
  refine ⟨f, ?_, fun t => (hrad t).2.1, ?_, fun t => (hrad t).2.2, fun t => (hrad t).1⟩
  · have hs := intrinsicExpVariation_contMDiffOn g hEnorm γ W hU hW
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
    exact hs
  · exact intrinsicExpVariation_twisted g hEnorm F hF γ W L htw hWL

end DifferentialGeometry.Geometry.Comparison.Variation
