module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPositiveRayDistance
public import DifferentialGeometry.Geometry.Comparison.Volume.RadialComparison
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Comparison.Volume

section LocalRicci

variable {E : Type*} [sourceNorm : NormedAddCommGroup E]
  [sourceSpace : NormedSpace ℝ E] [sourceFinite : FiniteDimensional ℝ E]
  {F : Type*} [targetNorm : NormedAddCommGroup F]
  [targetSpace : NormedSpace ℝ F] [targetFinite : FiniteDimensional ℝ F]
  {H : Type*} [sourceModelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [targetModelTopology : TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [sourceTopology : TopologicalSpace P] [sourceCharts : ChartedSpace H P]
  [sourceSmooth : IsManifold I ∞ P] [sourceT2 : T2Space P]
  [sourceInterior : BoundarylessManifold I P]
  {Q : Type*} [targetTopology : TopologicalSpace Q] [targetCharts : ChartedSpace G Q]
  [targetSmooth : IsManifold J ∞ Q] [targetT2 : T2Space Q]
  [targetInterior : BoundarylessManifold J Q]

theorem boundaryInterior_ricci_localPull (g : SmoothRiemannianMetric J Q) (f : P → Q)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : P) (v w : TangentSpace I x) :
    ricciTensor (DifferentialGeometry.localPullMetric g f hf) x v w =
      ricciTensor g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  classical
  let sourceComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let targetComplete : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
    (DifferentialGeometry.localPullMetric g f hf) x
  let df : TangentSpace I x ≃L[ℝ] TangentSpace J (f x) :=
    hf.mfderivToContinuousLinearEquiv (by simp) x
  let e : Fin (Module.finrank ℝ (TangentSpace I x)) ≃
      Fin (Module.finrank ℝ (TangentSpace J (f x))) := finCongr df.toLinearEquiv.finrank_eq
  let basis' : Module.Basis (Fin (Module.finrank ℝ (TangentSpace J (f x)))) ℝ
      (TangentSpace J (f x)) := (basis.map df.toLinearEquiv).reindex e
  have hdf (z : TangentSpace I x) : df z = mfderiv I J f x z := by
    have hc := hf.mfderivToContinuousLinearEquiv_coe (x := x) (by simp)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (f x) => L z) hc
  have hbasis (j : Fin (Module.finrank ℝ (TangentSpace J (f x)))) :
      basis' j = mfderiv I J f x (basis (e.symm j)) := by
    change ((basis.map df.toLinearEquiv).reindex e) j = _
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    exact hdf _
  have hON' : ∀ i j, g.inner (f x) (basis' i) (basis' j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hbasis, hbasis, ← DifferentialGeometry.localPullMetric_inner g f hf x]
    simpa using hON (e.symm i) (e.symm j)
  rw [ricciTensor_eq_orthonormal_trace (DifferentialGeometry.localPullMetric g f hf)
      x v w (fun i => basis i) hON,
    ricciTensor_eq_orthonormal_trace g (f x) (mfderiv I J f x v) (mfderiv I J f x w)
      (fun i => basis' i) hON']
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  have hcomp : basis' (e i) = mfderiv I J f x (basis i) := by
    simpa using hbasis (e i)
  rw [hcomp]
  rw [(DifferentialGeometry.localPullMetric g f hf).symm x,
    ← metricRm04StandardAt_eq_inner_riemannOp,
    metricRm04StandardAt_localPullMetric g f hf x,
    metricRm04StandardAt_eq_inner_riemannOp,
    g.symm (f x)]

end LocalRicci

section OriginalInterior

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInteriorAtlas_ricci (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
      ricciTensor (boundaryInteriorAtlasMetric g) x v w =
        ricciTensor (g.restrictOpen U) (Φ.symm x)
          (mfderiv 𝓘(ℝ, E) I Φ.symm x v) (mfderiv 𝓘(ℝ, E) I Φ.symm x w) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro x v w
  have hRic := boundaryInterior_ricci_localPull (g.restrictOpen U) Φ.symm
    Φ.symm.isLocalDiffeomorph x v w
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric] at hRic
  exact hRic

theorem boundaryInteriorAtlas_ricci_lower (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ κ : ℝ, (∀ (x : U) (v : TangentSpace I x),
      -2 * κ ^ 2 * (g.restrictOpen U).inner x v v ≤ ricciTensor (g.restrictOpen U) x v v) →
      ∀ (x : U) (v : TangentSpace 𝓘(ℝ, E) x),
        -2 * κ ^ 2 * (boundaryInteriorAtlasMetric g).inner x v v ≤
          ricciTensor (boundaryInteriorAtlasMetric g) x v v := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro κ hRic x v
  have hcurve := boundaryInteriorAtlas_ricci g x v v
  have hinner := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
    (g.restrictOpen U) Φ.symm x v v
  change (boundaryInteriorAtlasMetric g).inner x v v = _ at hinner
  rw [hcurve, hinner]
  exact hRic (Φ.symm x) (mfderiv 𝓘(ℝ, E) I Φ.symm x v)

end OriginalInterior

end DifferentialGeometry.Geometry.Comparison.Volume
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInteriorAtlas_ricci_ball_lower (g : SmoothRiemannianMetric I M) (p : M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ κ L : ℝ,
      (∀ (x : U) (v : TangentSpace I x),
        DifferentialGeometry.riemannianEDistOf g p (x : M) < ENNReal.ofReal L →
        -2 * κ ^ 2 * (g.restrictOpen U).inner x v v ≤
          ricciTensor (g.restrictOpen U) x v v) →
      ∀ (x : U) (v : TangentSpace 𝓘(ℝ, E) x),
        DifferentialGeometry.riemannianEDistOf g p (x : M) < ENNReal.ofReal L →
        -2 * κ ^ 2 * (boundaryInteriorAtlasMetric g).inner x v v ≤
          ricciTensor (boundaryInteriorAtlasMetric g) x v v := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro κ L hRic x v hball
  have hcurve := boundaryInteriorAtlas_ricci g x v v
  have hinner := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
    (g.restrictOpen U) Φ.symm x v v
  change (boundaryInteriorAtlasMetric g).inner x v v = _ at hinner
  rw [hcurve, hinner]
  exact hRic (Φ.symm x) (mfderiv 𝓘(ℝ, E) I Φ.symm x v) hball

end DifferentialGeometry.Geometry.Comparison.Volume
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem boundaryInterior_birth_ratio_antitone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [ambientDimension : NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (κ L η : ℝ)
    (hdim : Module.finrank ℝ E = 3)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hL : 0 < L) (hηL : η < L) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞
      (M := U)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞
      (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (_hRic : ∀ (x : U) (z : TangentSpace I x),
        DifferentialGeometry.riemannianEDistOf g p (x : M) < ENNReal.ofReal L →
        -2 * κ ^ 2 * (g.restrictOpen U).inner x z z ≤
          ricciTensor (g.restrictOpen U) x z z)
      (γ : ℝ → U)
      (V : ι →
        ∀ t, TangentSpace (𝓘(ℝ, E)) (γ t))
      (_hphysical : ∀ t ∈ Ioc (0 : ℝ) η,
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) ∞ γ t ∧
        k.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1 ∧
        (∀ i, ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun s => (⟨γ s, V i s⟩ : TangentBundle (𝓘(ℝ, E)) U)) t) ∧
        (∀ i, Variation.Jacobi.IsJacobiAt k γ (V i) t) ∧
        (∀ i, k.inner (γ t) (curveVelocity γ t) (V i t) = 0) ∧
        (∀ i, k.inner (γ t) (covDerivAlong k γ (V i) t)
          (curveVelocity γ t) = 0) ∧
        (∀ i j, Variation.Jacobi.jacobiWronskian k γ (V i) (V j) t = 0))
      (_hLI : ∀ t ∈ Ioo (0 : ℝ) η,
        LinearIndependent ℝ (fun i => V i t))
      (_hpole : Tendsto (fun t : ℝ => (γ t : M))
        (𝓝[>] (0 : ℝ)) (𝓝 p))
      (_hlim : Tendsto
        (fun t => Variation.Jacobi.Gram.curveDensity k γ V t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 1)),
      AntitoneOn
        (fun t => Variation.Jacobi.Gram.curveDensity k γ V t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)
        (Ioo (0 : ℝ) η) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞
    (M := U)
  let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞
    (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro _hRic γ V _hphysical _hLI _hpole _hlim
  have hdim' : Module.finrank ℝ E - 1 = 2 := by omega
  have hgammaOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) 1 γ (Ioc 0 η) := by
    intro t ht
    exact ((_hphysical t ht).1.of_le
      (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ ⊤))).contMDiffWithinAt
  have hunit : ∀ t ∈ Ioo (0 : ℝ) η,
      k.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1 := by
    intro t ht
    exact (_hphysical t ⟨ht.1, ht.2.le⟩).2.1
  obtain ⟨_, hdistPole⟩ :=
    boundaryInterior_positive_ray_distance g p γ η hgammaOn hunit _hpole
  have hball : ∀ t ∈ Ioo (0 : ℝ) η,
      DifferentialGeometry.riemannianEDistOf g p (γ t : M) < ENNReal.ofReal L := by
    intro t ht
    have htL : t < L := ht.2.trans hηL
    exact (hdistPole t ⟨ht.1, ht.2.le⟩).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hL).mpr htL)
  have hRicAtlas := boundaryInteriorAtlas_ricci_ball_lower g p κ L _hRic
  have hRicK : ∀ t ∈ Ioo (0 : ℝ) η,
      -2 * κ ^ 2 * k.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) ≤
        ricciTensor k (γ t) (curveVelocity γ t) (curveVelocity γ t) := by
    intro t ht
    exact hRicAtlas (γ t) (curveVelocity γ t) (hball t ht)
  have hRicDimension : ∀ t ∈ Ioo (0 : ℝ) η,
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ ^ 2)) *
          k.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) ≤
        ricciTensor k (γ t) (curveVelocity γ t) (curveVelocity γ t) := by
    intro t ht
    have hcoeff :
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ ^ 2) = -2 * κ ^ 2 := by
      rw [hdim']
      norm_num
    rw [hcoeff]
    exact hRicK t ht
  have hadm : ∀ t ∈ Ioo (0 : ℝ) η,
      Volume.Model.modelRadiusAdmissible (-κ ^ 2) t := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro hpositive
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (sq_nonneg κ))) hpositive)
  have hgammaTwo : ∀ t ∈ Ioo (0 : ℝ) η,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact (_hphysical t ⟨ht.1, ht.2.le⟩).1.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hVdiff : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := 𝓘(ℝ, E)) γ (V i) t) t := by
    intro t ht i
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, hV, _, _, _, _⟩
    exact (Derivative.mdifferentiableAt_tangentField_iff.mp
      ((hV i).mdifferentiableAt (by simp))).2
  have hDVdiff : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := 𝓘(ℝ, E)) γ
          (fun s => covDerivAlong k γ (V i) s) t) t := by
    intro t ht i
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, hV, _, _, _, _⟩
    have hDV := Derivative.contMDiffAt_covDerivAlong (I := 𝓘(ℝ, E)) k
      (m := ⊤) (n := ⊤) (by simp) (hV i)
    exact (Derivative.mdifferentiableAt_tangentField_iff.mp
      (hDV.mdifferentiableAt (by simp))).2
  have hVperp : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i,
      k.inner (γ t) (curveVelocity γ t) (V i t) = 0 := by
    intro t ht i
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, _, _, hperp, _, _⟩
    exact hperp i
  have hDVperp : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i,
      k.inner (γ t) (curveVelocity γ t)
        (covDerivAlong k γ (V i) t) = 0 := by
    intro t ht i
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, _, _, _, hperp, _⟩
    exact (k.symm (γ t) (curveVelocity γ t)
      (covDerivAlong k γ (V i) t)).trans (hperp i)
  have hJac : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i,
      Variation.Jacobi.IsJacobiAt k γ (V i) t := by
    intro t ht i
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, _, hJac, _, _, _⟩
    exact hJac i
  have hW : ∀ t ∈ Ioo (0 : ℝ) η, ∀ i j,
      Variation.Jacobi.jacobiWronskian k γ (V i) (V j) t = 0 := by
    intro t ht i j
    rcases _hphysical t ⟨ht.1, ht.2.le⟩ with
      ⟨_, _, _, _, _, _, hW⟩
    exact hW i j
  have hratioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), C ≤
        Variation.Jacobi.Gram.curveDensity k γ V t / Volume.Model.modelDensity (-κ ^ 2)
          (Module.finrank ℝ E - 1) t := by
    have hevent := Filter.Tendsto.eventually_const_lt
      (by norm_num : (1 / 2 : ℝ) < 1) _hlim
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [hevent] with t ht
    simpa only [Volume.Model.modelDensity, hdim, Nat.reduceSub] using ht.le
  have hmean : ∀ t ∈ Ioo (0 : ℝ) η,
      Variation.Jacobi.curveMean k γ V t ≤ Volume.Model.modelMeanCurv (-κ ^ 2)
        (Module.finrank ℝ E - 1) t := by
    have hd : 0 < Module.finrank ℝ E - 1 := by omega
    have hadmScaled : ∀ t ∈ Ioo (0 : ℝ) η,
        Volume.Model.modelRadiusAdmissible (-κ ^ 2 * 1 ^ 2) t := by
      intro t ht
      simpa only [one_pow, mul_one] using hadm t ht
    have hratioLowerScaled : ∃ C : ℝ, 0 < C ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), C ≤
          Variation.Jacobi.Gram.curveDensity k γ V t /
            Volume.Model.modelDensity (-κ ^ 2 * 1 ^ 2) (Module.finrank ℝ E - 1) t := by
      simpa only [one_pow, mul_one] using hratioLower
    simpa only [one_pow, mul_one] using
      curveMean_le_model_on (I := 𝓘(ℝ, E)) (n := (2 : WithTop ℕ∞))
        (by norm_num) k γ V (-κ ^ 2) 1 η zero_lt_one hcard hd hadmScaled hgammaTwo
        (fun t ht => by simpa only [one_pow] using
          (_hphysical t ⟨ht.1, ht.2.le⟩).2.1)
        hVperp hDVperp hVdiff hDVdiff _hLI hW hJac hRicDimension hratioLowerScaled
  have hanti := curveModelRatio_anti (I := 𝓘(ℝ, E))
    (n := (2 : WithTop ℕ∞)) (by norm_num) k γ V (-κ ^ 2) η
      (Module.finrank ℝ E - 1) hadm hgammaTwo hVdiff _hLI hW hmean
  simpa only [Volume.Model.modelDensity, hdim, Nat.reduceSub] using hanti

end DifferentialGeometry.Geometry.Comparison.Volume
