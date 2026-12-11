module

public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSeedReduce
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeLimit
public import DifferentialGeometry.Analysis.Spectral.OperatorTrace

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem scalar_le_zero_of_defect (s : RegularSlice F.observation) (q : s.stage.Carrier)
    (h : NormalizedRicciDefect s q < 1) : metricScalarAt s.normalizedMetric q ≤ 0 := by
  classical
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) = 3 := finrank_euclideanSpace_fin
  obtain ⟨basis, -, -, -, horth, -⟩ := exists_orthonormal_curvature_eigenframe s.normalizedMetric q hdim
  have hON : ∀ i j, s.normalizedMetric.inner q (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [horth i j]
    fin_cases i <;> fin_cases j <;> simp [delta3]
  let c : InnerProductSpace.Core ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) :=
    s.normalizedMetric.toRiemannianMetric.toCore q
  let : NormedAddCommGroup (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) :=
    c.toNormedAddCommGroupOfTopology (s.normalizedMetric.toRiemannianMetric.continuousAt q)
      (s.normalizedMetric.toRiemannianMetric.isVonNBounded q)
  let : InnerProductSpace ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) :=
    InnerProductSpace.ofCoreOfTopology c
      (s.normalizedMetric.toRiemannianMetric.continuousAt q)
      (s.normalizedMetric.toRiemannianMetric.isVonNBounded q)
  have hinner : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
      inner ℝ v w = s.normalizedMetric.inner q v w := fun v w => rfl
  let coef : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q → Fin 3 → ℝ := fun v i =>
    2 * ricciTensor s.normalizedMetric q v (basis i) + s.normalizedMetric.inner q v (basis i)
  let B₀ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q →ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
    { toFun := fun v => ∑ i, coef v i • basis i
      map_add' := by
        intro v w
        simp only [coef, map_add, add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by module)
      map_smul' := by
        intro a v
        simp only [coef, map_smul, smul_apply, smul_eq_mul, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [smul_smul]
          congr 1
          simp only [RingHom.id_apply]
          ring) }
  let B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := B₀.toContinuousLinearMap
  have hBapp : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
      inner ℝ (B v) w = 2 * ricciTensor s.normalizedMetric q v w +
        s.normalizedMetric.inner q v w := by
    intro v w
    have hw : w = ∑ i, basis.repr w i • basis i := (basis.sum_repr w).symm
    have hBv : ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, B v = ∑ j, coef v j • basis j := fun v => rfl
    have hleft : inner ℝ (B v) w = ∑ i, basis.repr w i * coef v i := by
      conv_lhs => rw [hw]
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [_root_.inner_smul_right, hBv, sum_inner]
      congr 1
      simp only [inner_smul_left]
      rw [Finset.sum_eq_single i]
      · rw [hinner, hON i i]
        simp
      · intro j _ hj
        rw [hinner, hON j i]
        simp [hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hright : 2 * ricciTensor s.normalizedMetric q v w +
        s.normalizedMetric.inner q v w = ∑ i, basis.repr w i * coef v i := by
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [coef]
      ring
    rw [hleft, hright]
  have hBhyp : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |inner ℝ (B v) w| < 1 := by
    intro v w hv hw
    have hvv : s.normalizedMetric.inner q v v ≤ 1 := by
      have h1 : ‖v‖ ^ 2 = s.normalizedMetric.inner q v v := by
        rw [← real_inner_self_eq_norm_sq, hinner]
      rw [← h1]
      nlinarith [norm_nonneg v]
    have hww : s.normalizedMetric.inner q w w ≤ 1 := by
      have h1 : ‖w‖ ^ 2 = s.normalizedMetric.inner q w w := by
        rw [← real_inner_self_eq_norm_sq, hinner]
      rw [← h1]
      nlinarith [norm_nonneg w]
    rw [hBapp]
    have hmem : |2 * ricciTensor s.normalizedMetric q v w +
        s.normalizedMetric.inner q v w| ∈ defectSet s.normalizedMetric q :=
      ⟨v, w, hvv, hww, rfl⟩
    have hle := le_csSup (defectSet_bddAbove s.normalizedMetric q) hmem
    have hD : sSup (defectSet s.normalizedMetric q) < 1 := h
    linarith
  have hsa : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, inner ℝ (B v) w = inner ℝ v (B w) := by
    intro v w
    have h1 : inner ℝ v (B w) = 2 * ricciTensor s.normalizedMetric q v w +
        s.normalizedMetric.inner q v w := by
      rw [← real_inner_comm v (B w), hBapp]
      rw [ricciTensor_symm, s.normalizedMetric.symm]
    rw [h1, hBapp]
  have hnt : Nontrivial (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; norm_num)
  have htrace_lt : LinearMap.trace ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) B <
      (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) : ℝ) :=
    DifferentialGeometry.Analysis.Spectral.trace_lt_finrank_of_bilinear_norm_lt_one B hsa hBhyp
  have htrace : LinearMap.trace ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) B =
      2 * metricScalarAt s.normalizedMetric q + 3 := by
    let ob := stdOrthonormalBasis ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q)
    have hONob : ∀ i j : Fin (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q)),
        s.normalizedMetric.inner q (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      simp only [OrthonormalBasis.coe_toBasis]
      rw [← hinner]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, ob.orthonormal.1 i]
        simp
      · rw [ob.orthonormal.2 hij]
        simp [hij]
    have hterm : ∀ i, inner ℝ (B (ob i)) (ob i) =
        2 * ricciTensor s.normalizedMetric q (ob i) (ob i) + 1 := by
      intro i
      rw [hBapp]
      congr 1
      have h2 : (ob.toBasis i) = ob i := rfl
      have h3 : s.normalizedMetric.inner q (ob i) (ob i) = 1 := by
        rw [← h2, hONob i i]
        simp
      exact h3
    have hsum : LinearMap.trace ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) B =
        ∑ i, inner ℝ (B (ob i)) (ob i) := by
      rw [LinearMap.trace_eq_sum_inner
        (B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q →ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) ob]
      exact Finset.sum_congr rfl (fun i _ => (hsa (ob i) (ob i)).symm)
    have hstep : (∑ i, inner ℝ (B (ob i)) (ob i)) =
        ∑ i, (2 * ricciTensor s.normalizedMetric q (ob i) (ob i) + 1) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    have h1 : (∑ i, 2 * ricciTensor s.normalizedMetric q (ob i) (ob i)) =
        2 * metricScalarAt s.normalizedMetric q := by
      rw [← Finset.mul_sum]
      congr 1
      exact (metricScalarAt_eq_orthonormal_trace s.normalizedMetric q ob.toBasis hONob).symm
    have h2 : (∑ _i : Fin (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q)), (1 : ℝ)) =
        (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) : ℝ) := by simp
    calc LinearMap.trace ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) B
        = ∑ i, inner ℝ (B (ob i)) (ob i) := hsum
      _ = ∑ i, (2 * ricciTensor s.normalizedMetric q (ob i) (ob i) + 1) := hstep
      _ = (∑ i, 2 * ricciTensor s.normalizedMetric q (ob i) (ob i)) +
            ∑ _i : Fin (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q)), (1 : ℝ) :=
          Finset.sum_add_distrib
      _ = 2 * metricScalarAt s.normalizedMetric q + 3 := by rw [h1, h2, hdim]; norm_num
  rw [htrace] at htrace_lt
  rw [hdim] at htrace_lt
  norm_num at htrace_lt
  linarith

theorem ballSeeds (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (S : LatePointSequence F) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hseed : ∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) {R : ℝ} (hR : 0 < R) :
    ∃ b w : ℝ, 0 < b ∧ 0 < w ∧ ∀ᶠ j in atTop,
      ∀ q ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) R,
        HasNormalizedSeed (S.slices j) q b w := by
  set Λ : ℝ := 2 * Real.sqrt 3 * (max (0 : ℝ) 0 / 2 + max (0 : ℝ) (Real.exp 4)) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ max (0 : ℝ) (Real.exp 4) := le_max_left _ _
    simp only [hΛ, max_self]; positivity
  obtain ⟨b, w, hb, hw, htr⟩ := seed_transfer.{u} a v R Λ ha hv hR hΛ0
  refine ⟨b, w, hb, hw, ?_⟩
  have hd := hLTF03 S a v (3 * max R a) ha hv (by positivity) hseed 1 one_pos
  filter_upwards [hd] with j hj
  have hsec : ∀ y ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) (3 * max R a),
      SectionalBoundedBelowAt (S.slices j).normalizedMetric y (-Λ) := fun y hy =>
    sec_lower_of_normScalar_le Hp (S.slices j) y (K := 0) (scalar_le_zero_of_defect _ _ (hj y hy))
  intro q hq
  exact htr _ (S.slices j).normalizedMetric (S.point j) (hseed j).2 hsec q hq

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem localJets_component (S : LatePointSequence F) (n : ℕ) (R : ℝ) (m : ℕ) (C : ℝ)
    (h : ∀ q ∈ riemannianBallOf (S.slices n).normalizedMetric (S.point n) (R + 1),
      curvatureDerivativeNorm (S.slices n).normalizedMetric m q ≤ C) (hR : 0 ≤ R) :
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (S.pointedSeq.connectedComponent.obj n)
      (S.pointedSeq.connectedComponent.obj n).basepoint R m C := by
  intro x hx
  let U : TopologicalSpace.Opens (S.slices n).stage.Carrier :=
    connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.point n)
  let y : U := x
  have e := riemannianEDistOf_restrictOpen_of_isClosed (S.slices n).normalizedMetric U
    isClosed_connectedComponent (⟨S.point n, mem_connectedComponent⟩ : U) y
  have hd : riemannianEDistOf (S.slices n).normalizedMetric (S.point n) y.1 ≤ ENNReal.ofReal R := by
    rw [← e]; exact hx
  have hlt : y.1 ∈ riemannianBallOf (S.slices n).normalizedMetric (S.point n) (R + 1) := by
    change riemannianEDistOf (S.slices n).normalizedMetric (S.point n) y.1 < ENNReal.ofReal (R + 1)
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hc := CurvatureOperator.Derivatives.curvDerivNorm_restrictOpen (S.slices n).normalizedMetric U m y
  have h2 := h y.1 hlt
  rw [curvatureDerivativeNorm_eq_curvDerivNorm, ← hc] at h2
  exact h2

end DifferentialGeometry.RicciFlow.LongTime
