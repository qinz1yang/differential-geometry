module

public import DifferentialGeometry.Geometry.Exponential.HyperbolicComparisonFirstJet
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.ModelAtlas
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false


noncomputable section

open scoped Manifold ContDiff Bundle Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem model_chart_injective_of_inner_preservation
    (A : E₃ →L[ℝ] E₃) (B C : E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (hB : ∀ v : E₃, v ≠ 0 → 0 < B v v)
    (hA : ∀ v : E₃, C (A v) (A v) = B v v) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hz : B v v = 0 := by
    rw [← hA v, hv]
    exact congrArg (fun L : E₃ →L[ℝ] ℝ => L 0) (map_zero C)
  by_contra hne
  exact (ne_of_gt (hB v hne)) hz

private theorem model_chart_isInvertible_of_inner_preservation
    (A : E₃ →L[ℝ] E₃) (B C : E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (hB : ∀ v : E₃, v ≠ 0 → 0 < B v v)
    (hA : ∀ v : E₃, C (A v) (A v) = B v v) : A.IsInvertible := by
  have hinj := model_chart_injective_of_inner_preservation A B C hB hA
  have hsurj := LinearMap.surjective_of_injective hinj
  let D : E₃ ≃L[ℝ] E₃ := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨D, rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_local_isometry_to_hyperboloid_of_curvature_neg_one
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {W : Set M} (hW : IsOpen W) (p : M) (hp : p ∈ W)
    (hR : ∀ q ∈ W, ∀ X Y Z : TangentSpace I q,
      Curvature.riemannOp (Connection.leviCivitaConnection g) q X Y Z =
        (-1 : ℝ) • (g.inner q Y Z • X - g.inner q X Z • Y)) :
    ∃ Φ : PartialDiffeomorph I₃ I (Hyperboloid E₃) M ∞,
      p ∈ Φ.target ∧ (∀ y ∈ Φ.source, Φ y ∈ W) ∧
      ∀ y ∈ Φ.source, ∀ v w : TangentSpace I₃ y,
        g.inner (Φ y) (mfderiv I₃ I Φ y v) (mfderiv I₃ I Φ y w) =
          Hyperboloid.riemannianMetric.inner y v w := by
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let _ : CompleteSpace M := hg.complete
  let _ : NeZero (Module.finrank ℝ E₃) := ⟨by simp⟩
  let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hdim : Module.finrank ℝ (TangentSpace I p) = 3 := by
    change Module.finrank ℝ E₃ = 3
    simp
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I p) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)
  let i := b.repr.symm
  let F := DifferentialGeometry.Geometry.Exponential.hyperbolicComparison g hg p i
  let L := Hyperboloid.expMapIntrinsicOriginDiffeomorph (E := E₃)
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let U : Set (Hyperboloid E₃) := L.symm ⁻¹' Metric.eball (0 : E₃) ε
  have hU : IsOpen U := Metric.isOpen_eball.preimage L.symm.continuous
  have hU0 : Hyperboloid.origin ∈ U := by
    change L.symm Hyperboloid.origin ∈ Metric.eball (0 : E₃) ε
    rw [DifferentialGeometry.Geometry.Exponential.hyperboloid_expMapIntrinsicOriginDiffeomorph_symm_origin]
    simpa only [Metric.mem_eball, edist_self] using hε
  have hstay (y : Hyperboloid E₃) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      Exponential.Intrinsic.Geodesic.intrinsicGeodesic g hEnorm p (i (L.symm y)) t ∈ W := by
    let u : E₃ := L.symm y
    have hu : ENNReal.ofReal ‖u‖ < ε := by
      simpa only [U, Set.mem_preimage, Metric.mem_eball, edist_zero_right,
        ← ofReal_norm] using hy
    have hspeed : Real.sqrt (g.inner p (i u) (i u)) = ‖u‖ := by
      rw [← hEnorm.inner_eq, i.inner_map_map, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg u)]
    have hd := DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le
      g hEnorm p (i u) (s := 0) (t := t) ht.1
    rw [Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero, hspeed, sub_zero] at hd
    have hmul : ‖u‖ * t ≤ ‖u‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (norm_nonneg u)
    apply hball
    apply Metric.mem_eball'.mpr
    rw [IsRiemannianManifold.out (I := I)]
    exact hd.trans_lt ((ENNReal.ofReal_le_ofReal hmul).trans_lt hu)
  have hmetric (y : Hyperboloid E₃) (hy : y ∈ U) (v w : TangentSpace I₃ y) :
      g.inner (F y) (mfderiv I₃ I F y v) (mfderiv I₃ I F y w) =
        Hyperboloid.riemannianMetric.inner y v w := by
    exact DifferentialGeometry.Geometry.Exponential.hyperbolicComparison_inner_of_radial_curvature
      g hg p i y (fun t ht => hR _ (hstay y hy t ht)) v w
  have hloc : IsLocalDiffeomorphOn I₃ I ∞ F U := by
    have hs := DifferentialGeometry.Geometry.Exponential.contMDiff_hyperbolicComparison g hg p i
    apply hs.contMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv hU (by decide)
    intro y hy
    exact model_chart_isInvertible_of_inner_preservation (mfderiv I₃ I F y)
      (Hyperboloid.riemannianMetric.inner y) (g.inner (F y))
      (Hyperboloid.riemannianMetric.pos y) (fun v => hmetric y hy v v)
  obtain ⟨Φ, h₀, hΦ⟩ := hloc ⟨Hyperboloid.origin, hU0⟩
  let Ψ := Topology.PartialDiffeomorph.restrict Φ U hU
  have hΨ0 : Hyperboloid.origin ∈ Ψ.source := ⟨h₀, hU0⟩
  have hbase : Ψ Hyperboloid.origin = p :=
    (hΦ h₀).symm.trans (DifferentialGeometry.Geometry.Exponential.hyperbolicComparison_origin g hg p i)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rw [← hbase]
    exact Ψ.map_source hΨ0
  · intro y hy
    have hfy : F y = Ψ y := hΦ hy.1
    rw [← hfy]
    change DifferentialGeometry.Geometry.Exponential.hyperbolicComparison g hg p i y ∈ W
    rw [DifferentialGeometry.Geometry.Exponential.hyperbolicComparison_apply]
    exact hstay y hy.2 1 (by norm_num)
  · intro y hy v w
    have he : F =ᶠ[nhds y] Ψ := by
      filter_upwards [Ψ.open_source.mem_nhds hy] with z hz
      exact hΦ hz.1
    have hd : (mfderiv I₃ I F y : E₃ →L[ℝ] E₃) = mfderiv I₃ I Ψ y :=
      he.mfderiv_eq
    have hm := hmetric y hy.2 v w
    rw [hd] at hm
    exact (congrArg (fun q : M => g.inner q (mfderiv I₃ I Ψ y v)
      (mfderiv I₃ I Ψ y w)) (hΦ hy.1)).symm.trans hm

end DifferentialGeometry.Geometry.Hyperbolic
