module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallSeedLocalFirstExit
public import DifferentialGeometry.Analysis.Calculus.LocalComparison

public section

set_option autoImplicit false


open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)

section Spread

open scoped _root_.Bundle
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem scalar_spread_local {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {ε C1 C2 N Mb ρ : ℝ} (hC2 : 1 ≤ C2) (hMb : 0 < Mb)
    (hNM : N ≤ Mb) (x : M) (hx : metricScalarAt g x ≤ Mb) (hρ : 0 < ρ)
    (hρM : ρ ^ 2 * (2 * C2 * Mb) ≤ 1)
    (hcn : ∀ y ∈ riemannianBallOf g x ρ, N < metricScalarAt g y →
      Nonempty (SpatialCanonicalWitness g ε C1 C2 y)) :
    ∀ y ∈ riemannianBallOf g x ρ, metricScalarAt g y < 2 * C2 * Mb := by
  let : Bundle.RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
  have : WeaklyLocallyCompactSpace M := inferInstance
  have : R1Space M := inferInstance
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := .ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  have hballEq : Metric.eball x (ENNReal.ofReal ρ) = riemannianBallOf g x ρ := by
    ext y
    simp only [Metric.mem_eball, riemannianBallOf, Set.mem_ofPred_eq, edist_comm]
    rfl
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  have hball := isPathConnected_riemannianBallOf g x hρ
  have hlocE : ∀ y, edist x y < ENNReal.ofReal ρ → N < metricScalarAt g y →
      ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
        Metric.eball y (ENNReal.ofReal (Real.sqrt (metricScalarAt g y))⁻¹) ⊆ U ∧
        ∀ z ∈ U, C2⁻¹ * metricScalarAt g y ≤ metricScalarAt g z := by
    intro y hy hyN
    have hyM : y ∈ Metric.eball x (ENNReal.ofReal ρ) := by
      rw [Metric.mem_eball]
      rwa [edist_comm]
    have hyB : y ∈ riemannianBallOf g x ρ := by rwa [hballEq] at hyM
    obtain ⟨W⟩ := hcn y hyB hyN
    have hrad : (Real.sqrt (metricScalarAt g y))⁻¹ ≤ W.radius := W.radius_lower
    have hpos : 0 < W.radius :=
      lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)) hrad
    refine ⟨riemannianBallOf g y W.radius, Geometry.Metric.isOpen_riemannianBallOf g y W.radius, ?_, ?_, ?_⟩
    · change riemannianEDistOf g y y < ENNReal.ofReal W.radius
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hpos
    · intro z hz
      have hballEq' : Metric.eball y (ENNReal.ofReal (Real.sqrt (metricScalarAt g y))⁻¹) =
          riemannianBallOf g y (Real.sqrt (metricScalarAt g y))⁻¹ := by
        ext w
        simp only [Metric.mem_eball, riemannianBallOf, Set.mem_ofPred_eq, edist_comm]
        rfl
      have hz' : z ∈ riemannianBallOf g y (Real.sqrt (metricScalarAt g y))⁻¹ := by
        rwa [hballEq'] at hz
      exact riemannianBallOf_mono g y hrad hz'
    · intro z hz
      exact (W.scalar_bounds z (W.ball_inside hz)).1
  have hmain := DifferentialGeometry.Analysis.Calculus.lt_two_mul_of_local_comparison_emetric
    (x := x) (ρ := ρ) (C := C2) (M := Mb) (N := N) (f := metricScalarAt g)
    (by rw [hballEq]; exact hcont.continuousOn) hC2 hMb hNM hx hρ hρM
    (by rw [hballEq]; exact hball.isConnected.isPreconnected) hlocE
  intro y hy
  refine hmain y ?_
  have hyM : y ∈ Metric.eball x (ENNReal.ofReal ρ) := by
    rw [Metric.mem_eball]
    rwa [edist_comm]
  rwa [hballEq] at hyM

end Spread

section PickedTop

theorem pickedBallTop_of_witness_spread {Rad qthr ε C1 C2 Λ₀ : ℝ}
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (j : Fin K.eventCount) (v : ℝ)
    (w : (K.stage j.castSucc).Carrier)
    (hW : PickedBallWitness Rad qthr ε C1 C2 K j v w)
    (hq : 0 < (K.toHistory.event j).incoming.flow.scalar v w)
    (hC2 : 1 ≤ C2) (hΛ₀ : 1 ≤ Λ₀)
    (hthr : qthr ≤ Λ₀ * (K.toHistory.event j).incoming.flow.scalar v w)
    (hRad : Rad ^ 2 * (2 * C2 * Λ₀) ≤ 1) :
    PickedBallTop (2 * C2 * Λ₀) Rad K j v w := by
  intro x hx
  set q := (K.toHistory.event j).incoming.flow.scalar v w with hqdef
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  by_cases hR0 : 0 < Rad
  · have hρ : 0 < Rad / Real.sqrt q := div_pos hR0 hsq
    have hMb : 0 < Λ₀ * q := mul_pos (by linarith) hq
    have hρM : (Rad / Real.sqrt q) ^ 2 * (2 * C2 * (Λ₀ * q)) ≤ 1 := by
      rw [div_pow, Real.sq_sqrt hq.le]
      calc Rad ^ 2 / q * (2 * C2 * (Λ₀ * q)) = Rad ^ 2 * (2 * C2 * Λ₀) := by
            field_simp
        _ ≤ 1 := hRad
    have hw : metricScalarAt ((K.toHistory.event j).incoming.flow.metric v) w ≤ Λ₀ * q := by
      change q ≤ Λ₀ * q
      nlinarith
    have hcn : ∀ y ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.metric v) w
        (Rad / Real.sqrt q),
        qthr < metricScalarAt ((K.toHistory.event j).incoming.flow.metric v) y →
        Nonempty (SpatialCanonicalWitness ((K.toHistory.event j).incoming.flow.metric v)
          ε C1 C2 y) := by
      intro y hy hyq
      obtain ⟨W, _⟩ := hW y hy hyq
      exact ⟨W⟩
    have h := scalar_spread_local ((K.toHistory.event j).incoming.flow.metric v) hC2
      hMb hthr w hw hρ hρM hcn x hx
    change metricScalarAt ((K.toHistory.event j).incoming.flow.metric v) x ≤ 2 * C2 * Λ₀ * q
    calc metricScalarAt ((K.toHistory.event j).incoming.flow.metric v) x
        ≤ 2 * C2 * (Λ₀ * q) := h.le
      _ = 2 * C2 * Λ₀ * q := by ring
  · exfalso
    have hle : Rad / Real.sqrt q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hR0) hsq.le
    have hx' : riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v) w x <
        ENNReal.ofReal (Rad / Real.sqrt q) := hx
    rw [ENNReal.ofReal_of_nonpos hle] at hx'
    exact (ENNReal.not_lt_zero hx')

theorem pickedBallTop_of_hgood {Cg : ℝ} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 Λ₀ : ℝ}
    {Ctime : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) (j : Fin (K n).eventCount) (v : Icc (0 : ℝ) (K n).toHistory.horizon)
    (hv1 : (K n).time j.castSucc < v) (hv2 : (v : ℝ) < (K n).time j.succ)
    (hav : aSeed n ≤ v) (hvs : v ≤ σ n) (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ))
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j.castSucc)
    (h2 : j.castSucc ≤ (K n).toHistory.activeStage (Tn n))
    (w : ((K n).stage j.castSucc).Carrier) {Rad : ℝ} (hRn : 0 < R n)
    (hRw : R n ≤ ((K n).toHistory.event j).incoming.flow.scalar v w) (hRad0 : 0 ≤ Rad)
    (hRadL : Rad ≤ L n / 2)
    (hw : riemannianEDistOf (((K n).toHistory.event j).incoming.flow.metric v)
        ((seedTrace n).point j.castSucc h1 h2) w ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / 2 / Real.sqrt (R n)))
    (hC2 : 1 ≤ C2) (hΛ₀ : 1 ≤ Λ₀)
    (hthr : Cg * R n ≤ Λ₀ * ((K n).toHistory.event j).incoming.flow.scalar v w)
    (hRad : Rad ^ 2 * (2 * C2 * Λ₀) ≤ 1) :
    PickedBallTop (2 * C2 * Λ₀) Rad (K n) j v w :=
  pickedBallTop_of_witness_spread (K n) j v w
    (pickedBallWitness_of_hgood K hgood n j v hv1 hv2 hav hvs hvL h1 h2 w hRn hRw hRad0
      hRadL hw)
    (hRn.trans_le hRw) hC2 hΛ₀ hthr hRad

end PickedTop

section Single

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_ball_of_hgood {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (y : (H.stageAt σ).Carrier) {R L : ℝ}
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) {s Mb ℓ : ℝ} (hs1 : H.time j.castSucc < s)
    (hs2 : s < H.time j.succ) (haS : (aSeed : ℝ) ≤ s) (hsσ : s ≤ σ)
    (hLs : (σ : ℝ) - L ^ 2 / R ≤ s)
    (h1 : H.activeStage aSeed ≤ j.castSucc) (h2 : j.castSucc ≤ H.activeStage Tn)
    (x : (H.stage j.castSucc).Carrier) (hMb : 0 < Mb) (hCgM : Cg * R ≤ Mb) (hC2 : 1 ≤ C2')
    (hxs : (H.event j).incoming.flow.scalar s x ≤ Mb)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * Mb) ≤ 1)
    (hGx : riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ℓ ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R)) :
    ∀ z : (H.stage j.castSucc).Carrier,
      riemannianEDistOf ((H.event j).incoming.flow.metric s) x z < ENNReal.ofReal ℓ →
      (H.event j).incoming.flow.scalar s z ≤ 2 * C2' * Mb := by
  intro z hz
  have hcn : ∀ y' ∈ riemannianBallOf ((H.event j).incoming.flow.metric s) x ℓ,
      Cg * R < metricScalarAt ((H.event j).incoming.flow.metric s) y' →
      Nonempty (SpatialCanonicalWitness ((H.event j).incoming.flow.metric s)
        eps C1' C2' y') := by
    intro y' hy' hR'
    have hy'' : riemannianEDistOf ((H.event j).incoming.flow.metric s) x y' <
        ENNReal.ofReal ℓ := hy'
    have hd : riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) y' ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) :=
      (riemannianEDistOf_triangle _ (seedTrace.point j.castSucc h1 h2) x y').trans
        ((add_le_add le_rfl hy''.le).trans hGx)
    obtain ⟨W, _⟩ := H.witness_of_hgood_slab_Cg haT hsT has seedTrace y R L hgood j s hs1
      hs2 haS hsσ hLs h1 h2 y' hd hR'.le
    exact ⟨W⟩
  exact (scalar_spread_local ((H.event j).incoming.flow.metric s) hC2 hMb hCgM x hxs
    hℓ hℓM hcn z hz).le

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.endpointRicci_of_witness {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L : ℝ}
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) {s Q ℓ K : ℝ} (hs1 : H.time j.castSucc < s)
    (hs2 : s < H.time j.succ) (haS : (aSeed : ℝ) ≤ s) (hsσ : s ≤ σ)
    (hLs : (σ : ℝ) - L ^ 2 / R ≤ s)
    (h1 : H.activeStage aSeed ≤ j.castSucc) (h2 : j.castSucc ≤ H.activeStage Tn)
    (x : (H.stage j.castSucc).Carrier) (hQ : 0 < Q) (hCgQ : Cg * R ≤ Q) (hC2 : 1 ≤ C2')
    (hxs : (H.event j).incoming.flow.scalar s x ≤ Q)
    (hℓ : 0 < ℓ) (hℓQ : ℓ ^ 2 * (2 * C2' * Q) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * Q ≤ K)
    (hQs : 1 ≤ Q * s)
    (hGx : riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ℓ ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R)) :
    ∀ z : (H.stage j.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf ((H.event j).incoming.flow.metric s)
          (seedTrace.point j.castSucc h1 h2) z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((H.event j).incoming.flow.metric s) x z < ENNReal.ofReal ℓ) →
      ricciTensor ((H.event j).incoming.flow.metric s) z ξ ξ ≤
        (3 / ℓ ^ 2) * ((H.event j).incoming.flow.metric s).inner z ξ ξ := by
  have hσT : (σ : ℝ) ≤ Tn := Subtype.coe_le_coe.mpr hsT
  have hC0 : (0 : ℝ) ≤ 2 * C2' := by linarith
  exact H.ricci_seed_or_scal haT hsmall hclock seedTrace ha₀ hpin j h1 h2 x hQ hℓ hKℓ hℓr
    hKr hC0 hKC hs1 hs2 haS (hsσ.trans hσT) hQs
    (H.scalar_ball_of_hgood haT hsT has seedTrace y hgood j hs1 hs2 haS hsσ hLs h1 h2 x hQ
      hCgQ hC2 hxs hℓ hℓQ hGx)

end Single

section Window

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hdistL_of_witness {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ H.activeStage Tn) (x : (H.stage j.castSucc).Carrier)
    {τ v M ℓ K : ℝ} (hτ1 : H.time j.castSucc < τ) (hτv : τ ≤ v) (hv2 : v < H.time j.succ)
    (haτ : (aSeed : ℝ) ≤ τ) (hvσ : v ≤ σ) (hLτ : (σ : ℝ) - L ^ 2 / R ≤ τ)
    (hM : 0 < M) (hCgM : Cg * R ≤ M) (hC2 : 1 ≤ C2')
    (hxv : (H.event j).incoming.flow.scalar v x ≤ M)
    (hbud : (Ctime' : ℝ) * M * (v - τ) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * M)) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * (2 * M) ≤ K)
    (hMτ : 1 ≤ 2 * M * τ)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc)
    (hmargin : riemannianEDistOf ((H.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ((8 / ℓ) * (v - τ)) <
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R)) :
    ∀ s ∈ Icc τ v, riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf ((H.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ((8 / ℓ) * (v - s)) := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hLcL : ENNReal.ofReal (Lc / Real.sqrt R) ≤ ENNReal.ofReal (L / Real.sqrt R) :=
    ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hℓ.le).trans hLc)
  have h2M : 0 < 2 * M := mul_pos zero_lt_two hM
  have hCg2M : Cg * R ≤ 2 * M :=
    hCgM.trans (by simpa only [two_mul] using
      (le_add_of_nonneg_right hM.le : M ≤ M + M))
  have hCM : (0 : ℝ) ≤ Ctime' * M := mul_nonneg Ctime'.coe_nonneg hM.le
  refine H.firstExit_distance_stopped j hℓ hτv hτ1 hv2
    (seedTrace.point j.castSucc h1 h2) x hmargin ?_
  intro s hs hG
  have hs1 : H.time j.castSucc < s := hτ1.trans hs.1
  have hs2 : s < H.time j.succ := hs.2.trans hv2
  have haS : (aSeed : ℝ) ≤ s := haτ.trans hs.1.le
  have hsσ : s ≤ (σ : ℝ) := hs.2.le.trans hvσ
  have hLs : (σ : ℝ) - L ^ 2 / R ≤ s := hLτ.trans hs.1.le
  have hGood : ∀ r' ∈ Icc s v, riemannianEDistOf ((H.event j).incoming.flow.metric r')
      (seedTrace.point j.castSucc h1 h2) x ≤ riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) :=
    fun r' hr' => (hG r' hr').le.trans (add_le_add le_rfl hLcL)
  have hloc : ∀ r' ∈ Ioo s v, M < (H.event j).incoming.flow.scalar r' x →
      |derivWithin (fun w => (H.event j).incoming.flow.scalar w x) (Iic r') r'| ≤
        Ctime' * (H.event j).incoming.flow.scalar r' x ^ 2 := by
    intro r' hr' hMr
    exact H.scalar_deriv_le_of_good_slab haT hsT has seedTrace y R L hgood j r'
      (hs1.trans hr'.1) (hr'.2.trans hv2) (haS.trans hr'.1.le) (hr'.2.le.trans hvσ)
      (hLs.trans hr'.1.le) h1 h2 x (hGood r' ⟨hr'.1.le, hr'.2.le⟩) (hCgM.trans hMr.le)
  have hbud' : (Ctime' : ℝ) * M * (v - s) ≤ 1 / 2 := by
    calc (Ctime' : ℝ) * M * (v - s) ≤ Ctime' * M * (v - τ) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le v) hCM
      _ ≤ 1 / 2 := hbud
  have hxs : (H.event j).incoming.flow.scalar s x ≤ 2 * M :=
    H.scalar_le_two_mul_of_localDeriv j hM hs1.le hs.2.le hv2 x hloc hxv hbud' s
      ⟨le_rfl, hs.2.le⟩
  have hGx : riemannianEDistOf ((H.event j).incoming.flow.metric s)
      (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ℓ ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) := by
    calc _ ≤ (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R)) + ENNReal.ofReal ℓ :=
          add_le_add (hG s ⟨le_rfl, hs.2.le⟩).le le_rfl
      _ = riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R + ℓ) := by
          rw [add_assoc, ENNReal.ofReal_add (div_nonneg hLc0 hsR.le) hℓ.le]
      _ ≤ riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLc)
  have hQs : 1 ≤ 2 * M * s := by
    exact hMτ.trans (mul_le_mul_of_nonneg_left hs.1.le (mul_nonneg zero_le_two hM.le))
  exact H.endpointRicci_of_witness
    (eps := eps) (C1' := C1') (C2' := C2') (Ctime' := Ctime') (Cg := Cg)
    (Tn := Tn) (aSeed := aSeed) (σ := σ) (pT := pT) (r := r) (a₀ := a₀)
    (R := R) (L := L) (s := s) (Q := 2 * M) (ℓ := ℓ) (K := K)
    haT hsT has hsmall hclock seedTrace ha₀ hpin y hgood j
    hs1 hs2 haS hsσ hLs h1 h2 x h2M hCg2M hC2 hxs hℓ hℓM hℓr hKℓ hKr hKC hQs hGx

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.footprint_of_witness {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ H.activeStage Tn) (x : (H.stage j.castSucc).Carrier)
    {τ v M ℓ K Lv : ℝ} (hτ1 : H.time j.castSucc < τ) (hτv : τ ≤ v) (hv2 : v < H.time j.succ)
    (haτ : (aSeed : ℝ) ≤ τ) (hvσ : v ≤ σ) (hLτ : (σ : ℝ) - L ^ 2 / R ≤ τ)
    (hM : 0 < M) (hCgM : Cg * R ≤ M) (hC2 : 1 ≤ C2')
    (hxv : (H.event j).incoming.flow.scalar v x ≤ M)
    (hbud : (Ctime' : ℝ) * M * (v - τ) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * M)) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * (2 * M) ≤ K)
    (hMτ : 1 ≤ 2 * M * τ)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc) (hLv0 : 0 ≤ Lv)
    (hdv : riemannianEDistOf ((H.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lv / Real.sqrt R))
    (hdrift : Lv / Real.sqrt R + (8 / ℓ) * (v - τ) < Lc / Real.sqrt R)
    (hfin : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y ≠ ⊤) :
    ∀ s ∈ Icc τ v, riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R) := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hv0 : 0 ≤ Lv / Real.sqrt R := div_nonneg hLv0 hsR.le
  have hd0 : 0 ≤ (8 / ℓ) * (v - τ) :=
    mul_nonneg (div_nonneg (by norm_num) hℓ.le) (sub_nonneg.mpr hτv)
  have hmargin : riemannianEDistOf ((H.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ((8 / ℓ) * (v - τ)) <
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R) := by
    calc _ ≤ (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lv / Real.sqrt R)) +
          ENNReal.ofReal ((8 / ℓ) * (v - τ)) := add_le_add hdv le_rfl
      _ = riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y +
          ENNReal.ofReal (Lv / Real.sqrt R + (8 / ℓ) * (v - τ)) := by
          rw [add_assoc, ← ENNReal.ofReal_add hv0 hd0]
      _ < riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R) :=
          ENNReal.add_lt_add_left hfin
            ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (add_nonneg hv0 hd0) hdrift)).2 hdrift)
  have hdist := H.hdistL_of_witness haT hsT has hsmall hclock seedTrace ha₀ hpin y hR hgood j
    h1 h2 x hτ1 hτv hv2 haτ hvσ hLτ hM hCgM hC2 hxv hbud hℓ hℓM hℓr hKℓ hKr hKC hMτ hLc hLc0
    hmargin
  intro s hs
  have hvs : (8 / ℓ) * (v - s) ≤ (8 / ℓ) * (v - τ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 v) (div_nonneg (by norm_num) hℓ.le)
  exact (hdist s hs).trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hvs)).trans hmargin.le)

end Window

end DifferentialGeometry.RicciFlow.LongTime
