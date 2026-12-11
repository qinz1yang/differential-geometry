module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniformTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowBallPlacement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowComparison
public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel

public section

section

noncomputable section

open Set
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Neck.StaticCap

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.exists_tip_cap_spatialCanonicalWitness_with_margins
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (B K G Λ D : ℝ) (hΛ : 1 ≤ Λ)
    (hD : 0 < D) :
    ∃ C1 C2 : ℝ, 1 ≤ C2 ∧ ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      (∀ y, 1 ≤ metricScalarAt g y ∧ metricScalarAt g y ≤ B) →
      (∀ y, Real.sqrt (normSq0S g y 4 (metricRm04 g y)) ≤ K) →
      (∀ y (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) y v)| ≤
          G * Real.sqrt (g.inner y v v)) →
      (∀ y v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, DifferentialGeometry.Geometry.Neck.metric.inner y v v ≤ Λ * g.inner y v v) →
      (∀ y v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, g.inner y v v ≤ Λ * DifferentialGeometry.Geometry.Neck.metric.inner y v v) →
      (∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, D ≤ ‖y‖ → ∀ v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
        ⟪y, v⟫_ℝ ^ 2 * (1 - 1 / 100) ≤ ‖y‖ ^ 2 * g.inner y v v) →
      (∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, D ≤ ‖y‖ → g.inner y y y ≤ (1 + 1 / 100) * ‖y‖ ^ 2) →
      (∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, D ≤ ‖y‖ → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ nk : SpatialNeck g eps y,
        ∀ z : neckBuffer eps,
          nk.map z.val = (‖y‖ + c * z.val.2) • Geometry.Neck.StandardCap.pointedInitialRotation y z.val.1) →
      ∀ x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ‖x‖ ≤ D →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x,
          W.capTubeHasNeckChart eps ∧ W.HasMargins (1 / 20) ∧
            ∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d := by
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.exists_cap_canonical_witness_of_curvature_and_radial_bounds
    heps hsmall B K G Λ D hΛ hD

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Neck.StaticCap

theorem StandardSolution.exists_cap_spatialCanonicalWitness_with_margins
    {eps Θ : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (hΘ : Θ < 1) (Dcore : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      t ∈ Icc 0 Θ → ‖x‖ ≤ Dcore →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.val.metric t) eps C C x,
          W.capTubeHasNeckChart eps ∧ W.HasMargins (1 / 20) ∧
            ∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d := by
  set Θp := max Θ 0 with hΘp
  have hΘp0 : 0 ≤ Θp := le_max_right _ _
  have hΘp1 : Θp < 1 := max_lt hΘ zero_lt_one
  have hlt : ENNReal.ofReal Θp < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one, ← _root_.ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hΘp1
  obtain ⟨hlife, K, hK, hcurv⟩ := uniformStandardLifetime_slab Θp hΘp0 hlt
  obtain ⟨Cd, hCd, hder⟩ := uniformStandardLifetime_curvature_derivative_bounds_closed Θp hΘp0
    hlt 1
  obtain ⟨Λ, hΛ, hcmp⟩ := uniformStandardLifetime_metricComparison Θp hΘp0 hlt
  obtain ⟨D, hD, hfar⟩ := StandardSolution.exists_far_radial_spatialNeck heps hsmall hΘp1
    (show (0 : ℝ) < 1 / 100 by norm_num)
  set D' := max D Dcore with hD'def
  have hDD' : D ≤ D' := le_max_left _ _
  have hD' : 0 < D' := hD.trans_le hDD'
  obtain ⟨C1, C2, hC2, htip⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.exists_tip_cap_spatialCanonicalWitness_with_margins heps hsmall (9 * K) K (9 * Cd) Λ D' hΛ hD'
  refine ⟨max C1 C2, hC2.trans (le_max_right _ _), fun S x t ht hx => ?_⟩
  have htp : t ∈ Icc 0 Θp := ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  have hdom : t ∈ S.val.domain := S.mem_domain_of_mem_Icc hΘp1 htp
  have hRm : ∀ y, Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04 (S.val.metric t) y)) ≤ K :=
    fun y => hcurv S t htp y
  have hR : ∀ y, 1 ≤ metricScalarAt (S.val.metric t) y ∧
      metricScalarAt (S.val.metric t) y ≤ 9 * K := by
    intro y
    refine ⟨S.val.one_le_scalar t hdom y, ?_⟩
    have hrm := hRm y
    rw [metricRm04_apply] at hrm
    have habs := scalar_abs_le_rm (S.val.metric t) y
    have hdim : (Module.finrank ℝ (TangentSpace (𝓡 3) y) : ℝ) = 3 := by
      rw [show Module.finrank ℝ (TangentSpace (𝓡 3) y) = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at habs
    have hle : (3 : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04At (S.val.metric t) y)) ≤ 9 * K := by
      norm_num only [show (3 : ℝ) ^ 2 = 9 by norm_num]
      exact mul_le_mul_of_nonneg_left hrm (by norm_num)
    exact (le_abs_self _).trans (habs.trans hle)
  have hG : ∀ y (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (S.val.metric t)) y v)| ≤
        9 * Cd * Real.sqrt ((S.val.metric t).inner y v v) := by
    intro y v
    have h := Perelman.CanonicalNeighborhood.abs_scalarDifferential_le S.val.toSolutionOn t y v
    have hd := hder S 1 le_rfl t htp y
    have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 = 9 := by
      rw [show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)
  have hlow : ∀ y v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      DifferentialGeometry.Geometry.Neck.metric.inner y v v ≤ Λ * (S.val.metric t).inner y v v := by
    intro y v
    have h := ((hcmp S t htp).2 y v).1
    have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
    rw [inv_mul_le_iff₀ hΛ0] at h
    exact h
  have hup : ∀ y v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      (S.val.metric t).inner y v v ≤ Λ * DifferentialGeometry.Geometry.Neck.metric.inner y v v :=
    fun y v => ((hcmp S t htp).2 y v).2
  obtain ⟨W, hW, hM, c, d, hcd⟩ := htip (S.val.metric t) hR hRm hG hlow hup
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).2.1)
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).2.2)
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).1) x (hx.trans (le_max_right _ _))
  have h1 : C1 ≤ max C1 C2 := le_max_left _ _
  have h2 : C2 ≤ max C1 C2 := le_max_right _ _
  refine ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2, hM.enlarge_constants h1 h2, c, d,
    ?_⟩
  change W.alternative.monoConstant (zero_lt_one.trans_le W.one_le_comparison_constant) h2
    W.Q_pos.le = _
  rw [hcd]
  rfl

end DifferentialGeometry.RicciFlow

end

end

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Neck.StaticCap

theorem exists_window_cap_spatialCanonicalWitness_of_standard_close {ε Θ r : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 11) (hΘ : Θ < 1) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ ρ : ℝ, ∃ (D : ℝ) (N : ℕ) (e : ℝ), r + ρ < D ∧ 0 < e ∧
    ∀ (Q : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ →
    ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (standardCapWindow D),
      (∀ i ≤ N, ∀ v : standardCapWindow D,
        metricDerivNorm i g ((Q.val.metric T).restrictOpen (standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < e) →
    ∀ z : standardCapWindow D, ‖z.val‖ < r →
    ∀ C2 : ℝ, Cw ≤ C2 →
      (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) z v)| ≤
          C2 * metricScalarAt g z * Real.sqrt (metricScalarAt g z) *
            Real.sqrt (g.inner z v v)) →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε Cw C2 z,
        W.capTubeHasNeckChart ε ∧ IsPreconnected (frontier W.domain.carrier) := by
  have ha : 0 < ε / 2 := by positivity
  have hsmall : 2 * (ε / 2) < 1 / 11 := by linarith
  have heps₀ : 0 < Geometry.Neck.neckModelTolerance (ε / 2) := Geometry.Neck.neckModelTolerance_pos ha
  have heps₀s : Geometry.Neck.neckModelTolerance (ε / 2) < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le _).trans_lt (by linarith)
  set Θp := max Θ 0 with hΘp
  have hΘp0 : 0 ≤ Θp := le_max_right _ _
  have hΘp1 : Θp < 1 := max_lt hΘ one_pos
  obtain ⟨Cs, hCs, hstd⟩ :=
    StandardSolution.exists_cap_spatialCanonicalWitness_with_margins heps₀ heps₀s hΘp1 r
  obtain ⟨δ₄, hδ₄, htr⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_uniform_comparison_transport_tolerance
      (P := EuclideanSpace ℝ (Fin 3)) ha hsmall (m := 1 / 20) (by norm_num) (by norm_num) hCs hCs
      one_pos
  obtain ⟨Λ, hΛ, hplace⟩ := StandardSolution.exists_ball_placement hΘp1
  obtain ⟨e₂, he₂, hM2⟩ := StandardSolution.exists_window_metricComparisonOn_of_lt hΘp0 hΘp1
    (max 2 ⌈(2 * (ε / 2))⁻¹⌉₊) (η := min δ₄ (1 / 2)) (lt_min hδ₄ (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 8 * Cs + 3 * ((ε / 2)⁻¹ + 7) * Real.sqrt Cs := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hΛL : 0 ≤ Λ * (L + 1) := by positivity
  refine ⟨1000 * Cs, by linarith, fun ρ => ?_⟩
  refine ⟨r + Λ * (L + 1) + 2 + max ρ 0, max 2 ⌈(2 * (ε / 2))⁻¹⌉₊, e₂,
    by linarith [le_max_left ρ 0, le_max_right ρ 0], he₂, ?_⟩
  set D := r + Λ * (L + 1) + 2 + max ρ 0 with hDdef
  have hρ0 : 0 ≤ max ρ 0 := le_max_right _ _
  intro Q T hT g hclose z hz C2 hC2 hgrad
  have hTp : T ∈ Icc 0 Θp := ⟨hT.1, hT.2.trans (le_max_left _ _)⟩
  obtain ⟨W0, hW0, hM0, c0, _, _⟩ := hstd Q z.val T hTp hz.le
  have hR1 : 1 ≤ metricScalarAt (Q.val.metric T) z.val :=
    Q.val.one_le_scalar T (Q.mem_domain_of_mem_Icc hΘp1 hTp) z.val
  have hsR : 1 ≤ Real.sqrt (metricScalarAt (Q.val.metric T) z.val) := Real.one_le_sqrt.mpr hR1
  have hne : Nonempty (standardCapWindow D) := ⟨z⟩
  set F := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (standardCapWindow D) hne).symm with hFdef
  have hFsrc : F.source = (standardCapWindow D : Set (EuclideanSpace ℝ (Fin 3))) :=
    (standardCapWindow D).openPartialHomeomorphSubtypeCoe_target hne
  have hUF : ((standardCapWindow (D - 1) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆ F.source := by
    rw [hFsrc]
    intro y hy
    change ‖y‖ < D + 1
    have : ‖y‖ < D - 1 + 1 := hy
    linarith
  have hFz : F z.val = z := Subtype.ext
    ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (standardCapWindow D) hne).right_inv' (by
      change z.val ∈ F.source
      rw [hFsrc]
      exact z.2))
  have hRbL : (8 * Cs + 3 * ((ε / 2)⁻¹ + 7) * Real.sqrt Cs) /
      Real.sqrt (metricScalarAt (Q.val.metric T) z.val) ≤ L := by
    rw [← hLdef]
    exact div_le_self hL0 hsR
  have hsubL := riemannianClosedBallOf_mono (Q.val.metric T) z.val hRbL
  obtain ⟨hcptL, hplL⟩ := hplace Q T hTp L z.val hL0
  have hcpt := hcptL.of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hsubL
  have hsub : riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Q.val.metric T) z.val
      ((8 * Cs + 3 * ((ε / 2)⁻¹ + 7) * Real.sqrt Cs) /
        Real.sqrt (metricScalarAt (Q.val.metric T) z.val)) ⊆
      (standardCapWindow (D - 1) : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro y hy
    have h := hplL y (hsubL hy)
    change ‖y‖ < D - 1 + 1
    linarith
  obtain ⟨Cmp⟩ := hM2 D hne Q T hTp g (fun i hi v => hclose i hi v) (D - 1) (by linarith)
  have hC2' : 1000 * Cs ≤ C2 := hC2
  have hgrad' : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F z.val),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (F z.val) v)| ≤
        C2 * metricScalarAt g (F z.val) *
          Real.sqrt (metricScalarAt g (F z.val)) *
          Real.sqrt (g.inner (F z.val) v v) := by
    rw [hFz]
    exact hgrad
  obtain ⟨W', hW', hdom⟩ := htr (Q.val.metric T) z.val W0 hW0 hM0 hR1
    (standardCapWindow (D - 1)) hcpt hsub (standardCapWindow D) g F hUF
    (Cmp.mono subset_rfl le_rfl (min_le_left _ _)) C2 hC2' hgrad'
  have hr0 : 0 < W0.radius := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr W0.Q_pos))
    W0.radius_lower
  have hdomsrc : W0.domain.carrier ⊆ F.source := by
    refine W0.inside_ball.trans (fun y hy => hUF (hsub ?_))
    refine le_of_lt (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_))
    have h1 : 2 * W0.radius ≤ 2 * (Cs / Real.sqrt (metricScalarAt (Q.val.metric T) z.val)) :=
      mul_le_mul_of_nonneg_left W0.radius_upper (by norm_num)
    have hsq : 0 < Real.sqrt (metricScalarAt (Q.val.metric T) z.val) := by linarith
    have h2 : 2 * (Cs / Real.sqrt (metricScalarAt (Q.val.metric T) z.val)) ≤
        (8 * Cs + 3 * ((ε / 2)⁻¹ + 7) * Real.sqrt Cs) /
          Real.sqrt (metricScalarAt (Q.val.metric T) z.val) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hsq.le
      have : 0 ≤ 3 * ((ε / 2)⁻¹ + 7) * Real.sqrt Cs := by positivity
      linarith
    exact h1.trans h2
  have himg : IsClosed (F '' W0.domain.carrier) :=
    (W0.domain.compact.image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono hdomsrc)).isClosed
  have hfr : IsPreconnected (frontier W'.domain.carrier) := by
    rw [hdom, ← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source F
      W0.domain.compact.isClosed hdomsrc himg]
    exact (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.isPreconnected_frontier c0).image _
      (F.contMDiffOn_toFun.continuousOn.mono ((frontier_subset_closure).trans
        (W0.domain.compact.isClosed.closure_subset.trans hdomsrc)))
  have hCw : 2 * Cs ≤ 1000 * Cs := by linarith
  rw [← hFz, show ε = 2 * (ε / 2) by ring]
  exact ⟨W'.enlargeConstants hCw le_rfl, hW'.enlarge_constants hCw le_rfl, hfr⟩

end DifferentialGeometry.RicciFlow
