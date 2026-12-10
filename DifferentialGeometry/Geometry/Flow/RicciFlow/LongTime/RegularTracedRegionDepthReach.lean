module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardDepthAdvance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceRegularity
public import DifferentialGeometry.Analysis.Order.Archimedean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain

public section

section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem isOpen_traceTube (H : ObservedHistory.{u}) (first j : Fin (H.eventCount + 1))
    {U : Set (H.stage first).Carrier} (hU : IsOpen U) :
    IsOpen {x : (H.stage j).Carrier |
      ∃ (hf : first ≤ j) (A : Surgery.Topology.BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} := by
  by_cases hf : first ≤ j
  · have hset : {x : (H.stage j).Carrier |
        ∃ (hf : first ≤ j) (A : Surgery.Topology.BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} =
        Subtype.val '' ((H.backwardSurvivorMap first j hf first le_rfl hf) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨hf', A, hA⟩
        refine ⟨⟨x, ⟨A⟩⟩, ?_, rfl⟩
        change H.backwardSurvivorMap first j hf first le_rfl hf ⟨x, ⟨A⟩⟩ ∈ U
        rw [H.backwardSurvivorMap_eq_point first j hf first le_rfl hf ⟨x, ⟨A⟩⟩ A]
        exact hA
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hf, Classical.choice z.property, hz⟩
    rw [hset]
    exact (H.backwardSurvivorDomain first j hf).isOpen.isOpenMap_subtype_val _
      (hU.preimage
        (H.backwardSurvivorMap_isSmoothEmbedding first j hf first le_rfl hf).contMDiff.continuous)
  · have hset : {x : (H.stage j).Carrier |
        ∃ (hf : first ≤ j) (A : Surgery.Topology.BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} =
        ∅ := by
      ext x
      exact ⟨fun ⟨hf', _⟩ => (hf hf').elim, fun h => h.elim⟩
    rw [hset]
    exact isOpen_empty

theorem tube_of_tracewise (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    {U : Set (H.stage first).Carrier} (hU : IsOpen U) :
    let W : ∀ j : Fin (H.eventCount + 1), Set (H.stage j).Carrier := fun j =>
      {x | ∃ (hf : first ≤ j) (A : Surgery.Topology.BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U}
    (∀ j, IsOpen (W j)) ∧
    (∀ (j : Fin (H.eventCount + 1)) (hf : first ≤ j), j ≤ last →
      ∀ (x : (H.stage j).Carrier) (A : Surgery.Topology.BackwardPointTrace H first j hf x),
        A.point first le_rfl hf ∈ U → x ∈ W j) ∧
    (∀ (j : Fin (H.eventCount + 1)) (x : (H.stage j).Carrier), x ∈ W j →
      ∃ (hf : first ≤ j) (A : Surgery.Topology.BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U) :=
  ⟨fun j => isOpen_traceTube H first j hU,
    fun _ hf _ _ A hA => ⟨hf, A, hA⟩, fun _ _ hx => hx⟩

theorem dt_on_traceTube_of_tracewise (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) {U : Set (H.stage first).Carrier} {q₀ : ℝ} {C : ℝ≥0}
    (hDt : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : Surgery.Topology.BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ U →
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2) :
    ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier,
        x ∈ {x : (H.stage j.castSucc).Carrier | ∃ (hf : first ≤ j.castSucc)
          (A : Surgery.Topology.BackwardPointTrace H first j.castSucc hf x), A.point first le_rfl hf ∈ U} →
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2 := by
  intro j _ hl x hx
  obtain ⟨hf, A, hA⟩ := hx
  exact hDt j hf hl x A hA

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
   DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem reg_restrict {N : EventData.ObservedHistory.{u}} {a b u : Icc (0 : ℝ) N.horizon}
    (hab : a ≤ b) (hbu : b ≤ u) {hau : a ≤ u} {x : (N.stageAt u).Carrier}
    {X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x}
    {r : ℝ} (h : Reg N hau X r) :
    Reg N hbu (X.restrictFirst (N.activeStage_mono hab) (N.activeStage_mono hbu)) r := by
  obtain ⟨hsec, ⟨K, hK⟩, hev⟩ := h
  exact ⟨fun v hbv hvu q hq => hsec v (hab.trans hbv) hvu q hq,
    ⟨K, fun v hbv hvu q hq => hK v (hab.trans hbv) hvu q hq⟩,
    fun i hf hl => hev i ((N.activeStage_mono hab).trans hf) hl⟩

theorem reg_concat {N : EventData.ObservedHistory.{u}} {ae a u : Icc (0 : ℝ) N.horizon}
    (haa : ae ≤ a) (hau : a ≤ u) {x : (N.stageAt u).Carrier}
    {X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x}
    {Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
      (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))}
    {r : ℝ} (hX : Reg N hau X r) (hZ : Reg N haa Z r) :
    Reg N (haa.trans hau) (X.concat Z) r := by
  obtain ⟨hsecX, ⟨KX, hKX⟩, hevX⟩ := hX
  obtain ⟨hsecZ, ⟨KZ, hKZ⟩, hevZ⟩ := hZ
  refine ⟨fun v hav hvu q hq => ?_, ⟨max KX KZ, fun v hav hvu q hq => ?_⟩, fun i hf hl => ?_⟩
  · rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact hsecZ v hav hva q hq
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact hsecX v hav' hvu q hq
  · rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact (hKZ v hav hva q hq).trans (le_max_right _ _)
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact (hKX v hav' hvu q hq).trans (le_max_left _ _)
  · by_cases hia : i.succ ≤ N.activeStage a
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ hia,
        BackwardPointTrace.concat_point_of_le X Z _ _ _ (i.castSucc_lt_succ.le.trans hia)]
      exact hevZ i hf hia
    · have hai : N.activeStage a ≤ i.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hia)
      rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (hai.trans i.castSucc_lt_succ.le),
        BackwardPointTrace.concat_point_of_ge X Z _ _ _ hai]
      exact hevX i hai hl

theorem depth_reach_R {w τ' : ℝ} (hτ'1 : τ' ≤ 1)
    (hKLvol : ∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon)
        (x0 : (H.stageAt top).Carrier) (r0 τ : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
        (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
          (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
          curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
            (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
            (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
        0 < r0 → 0 < τ → τ ≤ τ' → (a : ℝ) = top - τ * r0 ^ 2 →
        Reg H hat X r0 →
        ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
        ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
            (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4)) :
    ∀ (H : EventData.ObservedHistory.{u}) (E : Set ℝ) (Phi : ℝ → ℝ) (u : Icc (0 : ℝ) H.horizon),
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ v : Icc (0 : ℝ) H.horizon, v ≤ u → ∀ x,
        curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
          (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
      (E ∩ Ioc 0 (u : ℝ)).Finite → (u : ℝ) ∉ E →
    ∀ (x : (H.stageAt u).Carrier) (r c : ℝ), 0 < r → 0 < c → r ^ 2 < u →
      (∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage u) u) x r,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage u) u) q (-(r ^ 2)⁻¹)) →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage u) u) x r →
      ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage u) u) x (r / 4) →
      (∀ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
          (0 < (a : ℝ) ∧ (a : ℝ) ∉ E) → (u : ℝ) - r ^ 2 ≤ a →
          Reg H hau X r →
          ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hau)) (r / 4) →
          ∃ (ae : Icc (0 : ℝ) H.horizon) (haa : ae ≤ a)
            (Z : BackwardPointTrace H (H.activeStage ae) (H.activeStage a)
              (H.activeStage_mono haa) (X.point (H.activeStage a) le_rfl (H.activeStage_mono hau))),
            (ae : ℝ) = a - c * r ^ 2 ∧ Reg H (haa.trans hau) (X.concat Z) r) →
      ∀ d : ℝ, 0 ≤ d → d < τ' →
        ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
          (a : ℝ) = u - d * r ^ 2 ∧ Reg H hau X r := by
  intro H E Phi u hPhi hpinch hfin hu x r c hr hc hru hsec0 hvol hvol4 hExt
  have hr2 : 0 < r ^ 2 := by positivity
  let 𝒟 : Set ℝ := {d | 0 ≤ d ∧ ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
    (a : ℝ) = u - d * r ^ 2 ∧ Reg H hau X r}
  have h0 : (0 : ℝ) ∈ 𝒟 :=
    ⟨le_rfl, u, le_rfl, BackwardPointTrace.singleton H (H.activeStage u) x, by ring,
      reg_top H u x hsec0⟩
  have hdown : ∀ d ∈ 𝒟, ∀ d' : ℝ, 0 ≤ d' → d' ≤ d → d' ∈ 𝒟 := by
    rintro d ⟨-, a, hau, X, ha, hreg⟩ d' hd' hdd
    have hdr : d' * r ^ 2 ≤ d * r ^ 2 := mul_le_mul_of_nonneg_right hdd hr2.le
    have hab' : (a : ℝ) ≤ u - d' * r ^ 2 := by rw [ha]; linarith
    have hd'r : 0 ≤ d' * r ^ 2 := mul_nonneg hd' hr2.le
    let b : Icc (0 : ℝ) H.horizon :=
      ⟨u - d' * r ^ 2, a.2.1.trans hab', (sub_le_self _ hd'r).trans u.2.2⟩
    have hab : a ≤ b := hab'
    have hbu : b ≤ u := show (u : ℝ) - d' * r ^ 2 ≤ u from sub_le_self _ hd'r
    exact ⟨hd', b, hbu, X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbu),
      rfl, reg_restrict hab hbu hreg⟩
  have hstep : ∀ d ∈ 𝒟, d < τ' → ∃ e ∈ 𝒟, d + c / 2 ≤ e := by
    rintro d ⟨hd0, a, hau, X, ha, hreg⟩ hdτ
    have hd1 : d ≤ 1 := hdτ.le.trans hτ'1
    have hdr1 : d * r ^ 2 ≤ r ^ 2 := by nlinarith
    have hpick : ∃ (as : Icc (0 : ℝ) H.horizon) (has : a ≤ as) (hasu : as ≤ u),
        (0 < (as : ℝ) ∧ (as : ℝ) ∉ E) ∧ (u : ℝ) - r ^ 2 ≤ as ∧
        (as : ℝ) ≤ u - (d - c / 2) * r ^ 2 ∧
        ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage as) as)
            ((X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)).point
              (H.activeStage as) le_rfl (H.activeStage_mono hasu)) (r / 4) := by
      rcases hd0.eq_or_lt with hd | hd
      · subst hd
        have hau' : a = u := Subtype.ext (by rw [ha]; ring)
        subst hau'
        have hx : X.point (H.activeStage a) (H.activeStage_mono hau) le_rfl = x := X.endpoint_eq
        refine ⟨a, le_rfl, hau, ⟨by linarith [hru], hu⟩, by linarith, by nlinarith, ?_⟩
        change ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
            (X.point (H.activeStage a) (H.activeStage_mono hau) le_rfl) (r / 4)
        rw [hx]
        exact hvol4
      · set m := min d (c / 2) with hm
        have hm0 : 0 < m := lt_min hd (half_pos hc)
        have hmd : m ≤ d := min_le_left _ _
        have hmc : m ≤ c / 2 := min_le_right _ _
        have hlohi : (a : ℝ) < a + m * r ^ 2 := by
          have : 0 < m * r ^ 2 := mul_pos hm0 hr2
          linarith
        obtain ⟨t, ⟨htlo, hthi⟩, htE⟩ :=
          ((Set.Ioo_infinite hlohi).sdiff hfin).nonempty
        have hmr : m * r ^ 2 ≤ d * r ^ 2 := mul_le_mul_of_nonneg_right hmd hr2.le
        have hmr' : m * r ^ 2 ≤ c / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hmc hr2.le
        have ht0 : 0 < t := by linarith
        have htu : t ≤ u := by linarith
        let as : Icc (0 : ℝ) H.horizon := ⟨t, ht0.le, htu.trans u.2.2⟩
        have has : a ≤ as := show (a : ℝ) ≤ t from htlo.le
        have hasu : as ≤ u := show t ≤ (u : ℝ) from htu
        have htE' : t ∉ E := fun h => htE ⟨h, ht0, htu⟩
        have hd' : 0 < (u - t) / r ^ 2 := div_pos (by linarith) hr2
        have hd'τ : (u - t) / r ^ 2 ≤ τ' := by
          rw [div_le_iff₀ hr2]; nlinarith
        have hast : (as : ℝ) = u - (u - t) / r ^ 2 * r ^ 2 := by
          change t = u - (u - t) / r ^ 2 * r ^ 2
          rw [div_mul_cancel₀ _ hr2.ne']; ring
        refine ⟨as, has, hasu, ⟨ht0, htE'⟩, by linarith, by nlinarith, ?_⟩
        exact hKLvol H u x r ((u - t) / r ^ 2) as hasu
          (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)) hPhi hpinch hr hd'
          hd'τ hast (reg_restrict has hasu hreg) hvol
    obtain ⟨as, has, hasu, hregt, hlow, hprog, hvolb⟩ := hpick
    obtain ⟨ae, haa, Z, hae, hregZ⟩ :=
      hExt as hasu (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)) hregt hlow
        (reg_restrict has hasu hreg) hvolb
    have hcr : 0 < c * r ^ 2 := mul_pos hc hr2
    have hae_u : (ae : ℝ) ≤ u := haa.trans hasu
    refine ⟨((u : ℝ) - ae) / r ^ 2, ⟨div_nonneg (by linarith) hr2.le, ae, haa.trans hasu,
      (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)).concat Z,
      by rw [div_mul_cancel₀ _ hr2.ne']; ring, hregZ⟩, ?_⟩
    rw [le_div_iff₀ hr2]
    nlinarith
  intro d hd hdτ
  obtain ⟨-, a, hau, X, ha, hreg⟩ := DifferentialGeometry.Analysis.Order.depth_advance 𝒟 (half_pos hc) h0 hdown hstep d hd hdτ
  exact ⟨a, hau, X, ha, hreg⟩

end DifferentialGeometry.RicciFlow.LongTime
