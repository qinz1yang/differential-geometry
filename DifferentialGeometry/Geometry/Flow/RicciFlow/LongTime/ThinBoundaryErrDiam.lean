module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterCurvatureTransfer
public import DifferentialGeometry.Geometry.Metric.Pullback.Scaling
public import DifferentialGeometry.Geometry.Collapse.ThinBoundary
public import DifferentialGeometry.Geometry.Hyperbolic.ThinBoundaryMetricTransfer
public import DifferentialGeometry.Geometry.Hyperbolic.ThinBoundaryDensity
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryCuspLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationLevelDiam
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

abbrev stageCarrier (Q : ClosedOrientedManifold.{u} 3) : CompactCarrier.{u} where
  kind := .closed
  Carrier := Q.Carrier
  charts := inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q.Carrier)
  smooth := inferInstanceAs (IsManifold (𝓡 3) ∞ Q.Carrier)
  secondCountable := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 3)) Q.Carrier
  orientation := Q.orientation

section Err

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem phi_err (B : BufferedPersistentCores F K) {t : ℝ} (ht : B.start ≤ t)
    (D : TruncatedCutData B.toCores t)
    (hball : ∀ i (q : Fin (D.base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ D.level + 200 →
      (D.base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
        (2 * (B.accuracy t)⁻¹))
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (x : CIdx D ht C) (φ : CuspHalfSpace → (sliceM C).Carrier)
    (hφ : ∀ p ∈ cuspDomain, (φ p).val =
      B.toCores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain) :
    cuspMetricErrorBound (W := Geometrization.carrier (sliceM C))
      ((scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).restrictOpen
        ((postStage F.observation t).toClosedOrientedManifold.componentOpen C))
      K (B.accuracy t) ((D.truncation x.1.1).cusp x.1.2) φ := by
  set gs := scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t) with hgs
  set W := stageCarrier (postStage F.observation t).toClosedOrientedManifold
  have hrange : ∀ p ∈ cuspDomain, (D.truncation x.1.1).cuspMap x.1.2 p ∈ B.toCores.domain x.1.1 t :=
    fun p hp => stageCusp_mem_domain D x.1 hp
  have hf : ContMDiffOn (𝓡 3) W.model ∞ (B.toCores.map x.1.1 t ht) (B.toCores.domain x.1.1 t) :=
    B.toCores.smooth x.1.1 t ht
  have himm : ∀ y : (B.model x.1.1).Carrier, y ∈ B.toCores.domain x.1.1 t →
      Function.Injective (mfderiv (𝓡 3) W.model (B.toCores.map x.1.1 t ht) y) := by
    intro y hy
    exact ((isLocalDiffeomorphAt_map ht x.1.1 hy).mfderivToContinuousLinearEquiv (by simp)).injective
  have e : Metric.Pullback.rawPullbackError gs (B.model x.1.1).metric (B.toCores.map x.1.1 t ht) =
      fun y : (B.model x.1.1).Carrier => ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) y) ℝ).symm.toContinuousLinearMap.comp
        ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (B.toCores.map x.1.1 t ht) y -
          (B.model x.1.1).metric.inner y)).uncurryLeft := by
    funext y
    unfold Metric.Pullback.rawPullbackError
    have hl : localPullInner (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
        (postMetric F.observation t)) (B.toCores.map x.1.1 t ht) y =
        t⁻¹ • localPullInner (postMetric F.observation t) (B.toCores.map x.1.1 t ht) y :=
      localPullInner_scaleMetric (I := 𝓡 3) _ _ _ _ _
    rw [hgs]
    erw [hl]
    rfl
  have herr : ∀ k : ℕ, k ≤ K → ∀ p ∈ cuspDomain,
      tensor0SFiberNorm (B.model x.1.1).metric ((D.truncation x.1.1).cuspMap x.1.2 p) (2 + k)
        (iteratedMetricCovariantDerivative (B.model x.1.1).metric 2
          (Metric.Pullback.rawPullbackError gs (B.model x.1.1).metric (B.toCores.map x.1.1 t ht)) k
          ((D.truncation x.1.1).cuspMap x.1.2 p)) ≤ B.accuracy t := by
    intro k hk p hp
    have hp100 : p.2.val 0 < 100 := hp
    have h0 : 0 ≤ p.2.val 0 + D.level :=
      add_nonneg p.2.2 ((by norm_num : (0 : ℝ) ≤ 2).trans D.two_le)
    have hb : (D.truncation x.1.1).cuspMap x.1.2 p ∈ riemannianBallOf (B.model x.1.1).metric
        (B.model x.1.1).basepoint (2 * (B.accuracy t)⁻¹) :=
      hball x.1.1 x.1.2 (p.1, halfSpaceOneLift (p.2.val 0 + D.level)) (by
        rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg h0]
        calc
          p.2.val 0 + D.level ≤ 200 + D.level :=
            add_le_add_left (hp100.le.trans (by norm_num : (100 : ℝ) ≤ 200)) D.level
          _ = D.level + 200 := add_comm 200 D.level)
    have hbe := B.buffer_error x.1.1 t ht k (hk.trans (le_max_left _ _)) _ hb
    rw [e]
    exact hbe.le
  have hstage : cuspMetricErrorBound (W := W) gs K (B.accuracy t) ((D.truncation x.1.1).cusp x.1.2)
      (B.toCores.map x.1.1 t ht ∘ (D.truncation x.1.1).cuspMap x.1.2) :=
    cuspMetricErrorBound_of_H (W := W) (D.truncation x.1.1) x.1.2 gs K (B.accuracy t)
      (B.toCores.map x.1.1 t ht) (B.toCores.domain x.1.1 t) hrange hf himm herr
  refine cuspMetricErrorBound_transfer (W₀ := W)
    (P := Geometrization.carrier (sliceM C)) gs Subtype.val ?_ _ ?_ K (B.accuracy t)
    ((D.truncation x.1.1).cusp x.1.2) φ _ hsm (fun p hp => hφ p hp) hstage
  · exact contMDiff_subtype_val
  · intro y v w
    have hv := mfderiv_subtype_val_apply (I := 𝓡 3)
      ((postStage F.observation t).toClosedOrientedManifold.componentOpen C) y v
    have hw := mfderiv_subtype_val_apply (I := 𝓡 3)
      ((postStage F.observation t).toClosedOrientedManifold.componentOpen C) y w
    exact congrArg₂ (fun a b => gs.inner y.val a b) hv.symm hw.symm

end Err

section Diam

theorem exists_torus_diam {n : ℕ} {H : Fin n → FiniteVolumeHyperbolicModel.{u}}
    (base : ∀ i, HyperbolicTruncation (H i)) :
    ∃ Dm : ℝ, 0 ≤ Dm ∧ ∀ (S : ℝ) (hS : 2 ≤ S) (i : Fin n) (q : Fin (base i).count) (x y : Torus),
      riemannianEDistOf ((truncationAtLevel (base i) hS).cusp q).torusMetric x y ≤
        ENNReal.ofReal (Real.exp (-S / 2) * Dm) := by
  classical
  have hc : ∀ a : (Σ i : Fin n, Fin (base i).count), ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : Torus,
      riemannianEDistOf ((base a.1).cusp a.2).torusMetric x y ≤ ENNReal.ofReal D := by
    intro a
    obtain ⟨D, hD0, hD⟩ := DifferentialGeometry.Geometry.Metric.exists_uniform_speed_path
      (I := torusModel) (M := Torus) ((base a.1).cusp a.2).torusMetric
    refine ⟨D, hD0, fun x y => ?_⟩
    obtain ⟨c, hc, h0, h1, hs⟩ := hD x y
    have h := riemannianEDistOf_le_of_curve_speed_bound ((base a.1).cusp a.2).torusMetric
      (γ := c) (a := 0) (b := 1) (C := D) zero_le_one
      ((hc.of_le (by exact_mod_cast le_top)).contMDiffOn)
      (fun s _ => Real.sqrt_le_iff.mpr ⟨hD0, hs s⟩)
    rw [h0, h1] at h
    simpa using h
  choose D hD0 hD using hc
  refine ⟨∑ a, D a, Finset.sum_nonneg (fun a _ => hD0 a), fun S hS i q x y => ?_⟩
  have h1 := deepTorus_edist ((base i).cusp q) S (D ⟨i, q⟩) (hD ⟨i, q⟩) x y
  exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := D) (fun a _ => hD0 a) (Finset.mem_univ (⟨i, q⟩ : Σ i : Fin n, Fin (base i).count)))
    (Real.exp_pos _).le))

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem truncCusp_diam (cores : PersistentHyperbolicCores F K)
    (base : ∀ i : Fin cores.count, HyperbolicTruncation (cores.model i)) :
    ∃ Dm : ℝ, 0 ≤ Dm ∧ ∀ (t : ℝ) (D : TruncatedCutData cores t), D.base = base →
      ∀ (c : Fin cores.count) (q : Fin (D.base c).count) (x y : Torus),
        riemannianEDistOf ((D.truncation c).cusp q).torusMetric x y ≤
          ENNReal.ofReal (Real.exp (-D.level / 2) * Dm) := by
  obtain ⟨Dm, hDm, h⟩ := exists_torus_diam base
  refine ⟨Dm, hDm, fun t D hD c q x y => ?_⟩
  subst hD
  exact h D.level D.two_le c q x y

end Diam

end DifferentialGeometry.RicciFlow.LongTime
