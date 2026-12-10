module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowTraceDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniformTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSpatialCanonicalMargins
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowBallPlacement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowComparison
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_window_spatialCanonicalWitness_uniform {ε Θ : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 11) (hΘ : Θ < 1) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ r ρ : ℝ, ∃ (D : ℝ) (N : ℕ) (e : ℝ), r + ρ < D ∧ 0 < e ∧
    ∀ (Q : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ →
    ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D),
      (∀ i ≤ N, ∀ v : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D,
        metricDerivNorm i g ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) v < e) →
    ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖z.val‖ < r →
    ∀ C2 : ℝ, Cw ≤ C2 →
      (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) z v)| ≤
          C2 * metricScalarAt g z * Real.sqrt (metricScalarAt g z) *
            Real.sqrt (g.inner z v v)) →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε Cw C2 z, W.capTubeHasNeckChart ε := by
  have ha : 0 < ε / 2 := by positivity
  have hsmall : 2 * (ε / 2) < 1 / 11 := by linarith
  have heps₀ : 0 < Geometry.Neck.neckModelTolerance (ε / 2) := Geometry.Neck.neckModelTolerance_pos ha
  have heps₀s : Geometry.Neck.neckModelTolerance (ε / 2) < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le _).trans_lt (by linarith)
  set Θp := max Θ 0 with hΘp
  have hΘp0 : 0 ≤ Θp := le_max_right _ _
  have hΘp1 : Θp < 1 := max_lt hΘ one_pos
  obtain ⟨Cs, hCs, hstd⟩ :=
    StandardSolution.exists_spatialCanonicalWitness_with_margins heps₀ heps₀s hΘp1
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
  refine ⟨1000 * Cs, by linarith, fun r ρ => ?_⟩
  refine ⟨r + Λ * (L + 1) + 2 + max ρ 0, max 2 ⌈(2 * (ε / 2))⁻¹⌉₊, e₂,
    by linarith [le_max_left ρ 0, le_max_right ρ 0], he₂, ?_⟩
  set D := r + Λ * (L + 1) + 2 + max ρ 0 with hDdef
  have hρ0 : 0 ≤ max ρ 0 := le_max_right _ _
  intro Q T hT g hclose z hz C2 hC2 hgrad
  have hTp : T ∈ Icc 0 Θp := ⟨hT.1, hT.2.trans (le_max_left _ _)⟩
  obtain ⟨W0, hW0, hM0⟩ := hstd Q z.val T hTp
  have hR1 : 1 ≤ metricScalarAt (Q.val.metric T) z.val :=
    Q.val.one_le_scalar T (Q.mem_domain_of_mem_Icc hΘp1 hTp) z.val
  have hsR : 1 ≤ Real.sqrt (metricScalarAt (Q.val.metric T) z.val) := Real.one_le_sqrt.mpr hR1
  have hne : Nonempty (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) := ⟨z⟩
  set F := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) hne).symm with hFdef
  have hFsrc : F.source = (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D : Set (EuclideanSpace ℝ (Fin 3))) :=
    (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D).openPartialHomeomorphSubtypeCoe_target hne
  have hUF : ((DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (D - 1) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆ F.source := by
    rw [hFsrc]
    intro y hy
    change ‖y‖ < D + 1
    have : ‖y‖ < D - 1 + 1 := hy
    linarith
  have hFz : F z.val = z := Subtype.ext
    ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) hne).right_inv' (by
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
      (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (D - 1) : Set (EuclideanSpace ℝ (Fin 3))) := by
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
  obtain ⟨W', hW', -⟩ := htr (Q.val.metric T) z.val W0 hW0 hM0 hR1
    (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (D - 1)) hcpt hsub (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) g F hUF
    (Cmp.mono subset_rfl le_rfl (min_le_left _ _)) C2 hC2' hgrad'
  have hCw : 2 * Cs ≤ 1000 * Cs := by linarith
  rw [← hFz, show ε = 2 * (ε / 2) by ring]
  exact ⟨W'.enlargeConstants hCw le_rfl, hW'.enlarge_constants hCw le_rfl⟩

end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace RetainedCoreHistory

universe u

theorem capWindow_trace_spatialWitness_theta {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    (Θ : ℝ) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧ ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) {p : CutoffParameters} {T₀ : ℝ}
      (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        GeometricCutoffRecord H.toHistory i p),
      (∀ i hi b, ((records i hi).static b).hasCanonicalWindow) →
      R ≤ p.modelRadius → m₀ ≤ p.modelOrder → p.modelAccuracy ≤ ζ₀ →
    ∀ {pF : CutoffParameters}, (∀ i, GeometricCutoffRecord H.toHistory i pF) →
    ∀ δbound : ℝ, (∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        pF.delta (H.time i.succ) ≤ δbound) →
      δbound ≤ δ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hj : T₀ ≤ H.time j.succ) (hl : j.succ ≤ k)
      (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hj).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j hj).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j hj).static b).neck.scale →
      1 ≤ a₀ * ((records j hj).static b).neck.scale →
    ∀ C1 C2 : ℝ, Cs ≤ C1 → Cs ≤ C2 →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (Gk.flow.metric t) ε C1 C2 y,
        W.capTubeHasNeckChart ε := by
  have radiusBound (r a s B : ℝ) (hr : 0 ≤ r) (hs : (1 / 2 : ℝ) ≤ s)
      (hup : r * s ≤ a) (hB : B = 4 * a + 1) : 2 * r < B := by
    have hprod := mul_le_mul_of_nonneg_left hs hr
    linarith only [hprod, hup, hB]
  obtain ⟨cg, Cg, hcg, hCg, hDt⟩ := capWindow_trace_localDt_theta.{u} Θ hΘ hΘ1
  obtain ⟨Cw, hCw, hM4⟩ := exists_window_spatialCanonicalWitness_uniform (Θ := Θ) hε hε' hΘ1
  obtain ⟨Λ, hΛ, hplace⟩ := StandardSolution.exists_window_ball_placement (Θ := Θ) hΘ1
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  set L := 4 * Cw + 1 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hΛL : 0 ≤ Λ * (L + 1) := by positivity
  refine ⟨max Cw Cg, hCw.trans (le_max_left _ _), fun C => ?_⟩
  obtain ⟨P, Creset, Cb1, -, -, hCb1, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace_late.{u} Θ C hΘ hΘ1
  obtain ⟨Cb2, hCb2, hDg⟩ := hDt C
  refine ⟨min Cb1 Cb2, lt_min hCb1 hCb2, fun D hD => ?_⟩
  obtain ⟨DW, NW, eW, hrD, heW, hwin⟩ := hM4 (D + 1) (Λ * (L + 1))
  obtain ⟨R1, hR1, m1, hm1, ζ1, δ1, hζ1, -, hδ1, hbr⟩ :=
    hbridge DW eW eta (by linarith only [hrD, hD, hΛL]) heW heta NW
  obtain ⟨R2, hR2, m2, hm2, ζ2, δ2, hζ2, -, hδ2, hyc⟩ := hDg D hD
  clear hDt hM4 hbridge hDg
  refine ⟨max R1 R2, hR2.trans_le (le_max_right _ _), max m1 m2, hm1.trans (le_max_left _ _),
    min ζ1 ζ2, min δ1 δ2, lt_min hζ1 hζ2, lt_min hδ1 hδ2, ?_⟩
  intro H p T₀ records hcan hrad hord hacc pF recordsF δbound hdelta hδb qcan a₀ θcap hqcan hθ
    hHI hlow k s Gk hGk hderiv t hkt hts hcur j hj hl y A b x hanchor hage hxD hbirth haq
    C1 C2 hC1 hC2
  set q := ((records j hj).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j hj).static b).neck.scale_pos
  have hbirth1 : qcan ≤ Cb1 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
  have hbirth2 : qcan ≤ Cb2 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
  have hxW : ‖x.val‖ < DW + 1 :=
    (hxD.trans_le (le_add_of_nonneg_right hΛL)).trans (hrD.trans (lt_add_one DW))
  obtain ⟨G, L', hG, -, hL, -, -, -, -, -, -, -, z, hzx, hy, Ξ, hΞs, -, hΞmark, hΞ, gflow, S,
      -, hS2, -, -, hS5, -, -, Q, -, hclose⟩ :=
    hbr H records hcan ((le_max_left _ _).trans hrad) ((le_max_left _ _).trans hord)
      (hacc.trans (min_le_left _ _)) recordsF δbound hdelta (hδb.trans (min_le_left _ _))
      qcan a₀ θcap hqcan hθ hHI hlow k s Gk hGk hderiv t hkt hts hcur
      j hj hl y A b x hanchor hage hxW hbirth1 haq
  obtain ⟨hcR, -, hgradG⟩ := hyc H records hcan ((le_max_right _ _).trans hrad)
    ((le_max_right _ _).trans hord) (hacc.trans (min_le_right _ _)) recordsF δbound hdelta
    (hδb.trans (min_le_right _ _)) qcan a₀ θcap hqcan hθ hHI hlow k s Gk hGk hderiv t hkt hts
    hcur j hj hl y A b x hanchor hage hxD hbirth2 haq
  clear hbr hyc
  have hyz : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  set T := q * (t - H.time j.succ) with hTdef
  have hjt : H.time j.succ < t := hba.trans_lt hkt
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTθ : T ≤ θcap := by
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm θcap, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
  have hTΘ : T ∈ Icc 0 Θ := ⟨hT0, hTθ.trans hθ⟩
  have hTmem : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have htT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    exact add_sub_cancel _ _
  have hST := H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hS2 hS5 T hTmem
    (by rw [htT]; linarith only [hkt, hts])
  rw [htT] at hST
  have hΦ := H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ
  have hinj := H.toHistory.injective_backwardSurvivorIncomingDomain_val_val j.succ k hl G
    hΞs.isEmbedding.injective
  have hclT := hclose T hTmem
  have hlow' : ∀ y' : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow DW,
      (∀ v : TangentSpace (𝓡 3) y',
        (1 / 2) * ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow DW)).inner y' v v ≤
          (S.metric T).inner y' v v) ∧
      (1 / 2) * metricScalarAt ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow DW)) y' ≤
        metricScalarAt (S.metric T) y' := fun y' =>
    hlower Q _ _ T hTΘ y' fun i hi => (hclT.2 i hi y').le
  have hz : ‖z.val‖ < D + 1 := by rw [hzx]; exact hxD
  have hzr : ‖(z : EuclideanSpace ℝ (Fin 3))‖ + Λ * (L + 1) < DW + 1 := by
    linarith only [hz, hrD]
  obtain ⟨hcpt, -⟩ := hplace DW L z hL0 hzr Q T hTΘ (S.metric T) (fun y' v => (hlow' y').1 v)
  clear hplace hlower
  have hCgC2 : Cg ≤ C2 := (le_max_right _ _).trans hC2
  have hCwC2 : Cw ≤ C2 := (le_max_left _ _).trans hC2
  have hR0 : 0 ≤ Gk.flow.scalar t y := le_trans (mul_nonneg hcg.le hq.le) hcR
  clear hanchor A hage hbirth hbirth1 hbirth2 haq hcur hderiv hGk hcan hacc hrad hord
    hδb hdelta hHI hlow
  subst hyz
  have hgradOut : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ((fun v => (Ξ v).val.val) z),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (Gk.flow.metric t))
          ((fun v => (Ξ v).val.val) z) w)| ≤
        C2 * metricScalarAt (Gk.flow.metric t) ((fun v => (Ξ v).val.val) z) *
          Real.sqrt (metricScalarAt (Gk.flow.metric t) ((fun v => (Ξ v).val.val) z)) *
          Real.sqrt ((Gk.flow.metric t).inner ((fun v => (Ξ v).val.val) z) w w) := by
    intro w
    refine (hgradG w).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCgC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hgradS := abs_mfderiv_metricScalarAt_localPullMetric_scaleMetric_le
    (Gk.flow.metric t) (fun v => (Ξ v).val.val) hΦ hq z hgradOut
  have key : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric (scaleMetric q hq
      (Gk.flow.metric t)) (fun v => (Ξ v).val.val) hΦ) ε Cw C2 z,
      W.capTubeHasNeckChart ε ∧ 2 * W.radius < L := by
    rw [← hST] at hgradS ⊢
    obtain ⟨W, hW⟩ := hwin Q T hTΘ (S.metric T) (fun i hi v => hclT.1 i hi v) z hz C2
      hCwC2 hgradS
    refine ⟨W, hW, ?_⟩
    have hQ1 : 1 ≤ metricScalarAt (Q.val.metric T) z.val :=
      Q.val.one_le_scalar T (Q.mem_domain_of_mem_Icc hΘ1 hTΘ) z.val
    have hlowz := (hlow' z).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at hlowz
    have hRS : 1 / 2 ≤ metricScalarAt (S.metric T) z := by
      calc
        (1 / 2 : ℝ) = (1 / 2) * 1 := (mul_one _).symm
        _ ≤ (1 / 2) * metricScalarAt (Q.val.metric T) z.val :=
          mul_le_mul_of_nonneg_left hQ1 (by norm_num)
        _ ≤ metricScalarAt (S.metric T) z := hlowz
    have hs : 1 / 2 ≤ Real.sqrt (metricScalarAt (S.metric T) z) := by
      have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤
        metricScalarAt (S.metric T) z from
          (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans hRS)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hr0 : 0 ≤ W.radius :=
      (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans W.radius_lower
    have hup := W.radius_upper
    rw [le_div_iff₀ (Real.sqrt_pos.mpr
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hRS))] at hup
    exact radiusBound _ _ _ _ hr0 hs hup hLdef
  obtain ⟨W, hW, hWr⟩ := key
  rw [hST] at hcpt
  have hscale : scaleMetric q⁻¹ (inv_pos.mpr hq) (scaleMetric q hq (Gk.flow.metric t)) =
      Gk.flow.metric t :=
    SmoothRiemannianMetric.ext_inner fun v w₁ w₂ => by
      simp only [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  have hC1' : Cw ≤ C1 := (le_max_left _ _).trans hC1
  rw [← hscale]
  exact ⟨((W.pushforwardOfInjectiveULift hΦ hinj hWr hcpt).scaleMetric q⁻¹
      (inv_pos.mpr hq)).enlargeConstants hC1' le_rfl,
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.scaleMetric q⁻¹ (inv_pos.mpr hq)
      (hW.pushforwardOfInjectiveULift hΦ hinj hWr hcpt)).enlarge_constants hC1' le_rfl⟩

theorem spatialWitness_stage_of_incoming (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) {m : Fin (K.eventCount + 1)} (hm : j.castSucc = m) (v : ℝ)
    (z : (K.stage m).Carrier) (zG : (K.stage j.castSucc).Carrier) (hz : HEq z zG)
    {ε C1 C2 : ℝ}
    (h : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((K.toHistory.event j).incoming.flow.metric v)
      ε C1 C2 zG, W.capTubeHasNeckChart ε) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.toHistory.stageMetric m v) ε C1 C2 z,
      W.capTubeHasNeckChart ε := by
  subst hm
  obtain rfl := eq_of_heq hz
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
  exact h

theorem hcww_of_uniformCapWindow {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ < 1) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∃ (Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n : ℕ, ((n : ℝ) + 1) + 1 < Rn n) ∧ (∀ n, 0 < ζ n) ∧ (∀ n, 0 < δ₀ n) ∧
    ∀ {C1' C2' : ℝ}, Cs ≤ C1' → Cs ≤ C2' →
    ∀ {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ},
      (∀ n, (K n).time (j n).castSucc < t n) → (∀ n, t n < (K n).time (j n).succ) →
    ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) → (∀ n, 0 < Q n) →
      (∀ n, (K n).EventSlabsDerivative C (Q n) (j n).castSucc) →
      (∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore C (Q n) (t n)) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        Q n ≤ Cbirth * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
    ∀ {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
      (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier),
      (∀ n, (σ n : ℝ) = t n) → (∀ n, HEq (y n) (yG n)) →
    ∀ n, (∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (σ n)) (σ n)) ε C1' C2' (y n), W.capTubeHasNeckChart ε := by
  obtain ⟨Cs, hCs, hall⟩ := capWindow_trace_spatialWitness_theta.{u} hε hε' θ₀ hθ₀ hθ₀1
  refine ⟨Cs, hCs, fun C => ?_⟩
  obtain ⟨Cb, hCb, hD⟩ := hall C
  choose Rn hRn m₀ _hm₀ ζ δ₀ hζ hδ h4 using fun n : ℕ => hD ((n : ℝ) + 1) (by positivity)
  refine ⟨Cb, hCb, Rn, ζ, δ₀, m₀, hRn, hζ, hδ, ?_⟩
  intro C1' C2' hC1 hC2 K j t hjt htj Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδF hacc hrad hord
    hQ hder hcur hbirth hbirthA yG σ y hσ hyG n hC
  obtain ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩ := hC
  have hjt' : (K n).time (j n).castSucc < (σ n : ℝ) := by
    rw [hσ n]
    exact hjt n
  have htj' : (σ n : ℝ) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact : (K n).toHistory.activeStage (σ n) = (j n).castSucc :=
    (K n).activeStage_eq_of_mem_slab (j n) (σ n) hjt'.le htj'
  have hW := h4 n (K n) (recordsK n) (hcanK n) (hrad n) (hord n) (hacc n) (recordsF n) (δ₀ n)
    (hδF n) le_rfl (Q n) a₀ θ₀ (hQ n) le_rfl (fun x => (hHI n x).1) (fun x => (hHI n x).2)
    (j n).castSucc ((K n).time (j n).succ) ((K n).toHistory.event (j n)).incoming
    ((K n).event_initial (j n)) (hder n) (t n) (hjt n) (htj n) (hcur n) i hi hl (yG n) A b x hx
    hage hxn (hbirth n i hi b hl hage) (hbirthA n i hi b hl hage) C1' C2' hC1 hC2
  have hW' : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      (((K n).toHistory.event (j n)).incoming.flow.metric (σ n : ℝ)) ε C1' C2' (yG n),
      W.capTubeHasNeckChart ε := by
    rw [hσ n]
    exact hW
  exact (K n).spatialWitness_stage_of_incoming (j n) hact.symm (σ n) (y n) (yG n) (hyG n) hW'

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
