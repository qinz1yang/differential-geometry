module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindow.UniformBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTraceConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Manifold ContDiff ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH uM
theorem exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_upper_bound
    (D r eps a₀ B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ ε₀ δ₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ c : ℝ, 0 < c → ∃ Qmin R εprod : ℝ,
        0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ : ℝ), 0 < q → 0 < q₀ →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∀ (Q : ℝ) (hQ : 0 < Q), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q →
      2 * q₀ < metricScalarAt L.metric x → Qmin ≤ Q → q ≤ 4 * B * Q →
      Q * (s - H.time first) ≤ θ →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) → False := by
  obtain ⟨C₀, hC₀, hscalar, η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hexclude⟩ :=
    exists_uniform_prepared_incoming_cap_product_exclusion.{u,uE,uH,uM}
      D r eps C heps hepssmall hr hfit
  let θ := min (η / (4 * B)) ((C : ℝ) * B + 1)⁻¹
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  refine ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,?_⟩
  intro c hc
  let Qmin := 2 * C₀ / (c * a₀)
  let R := 4 * Real.sqrt (2 * C₀ / c) * r
  let εprod := min (1 / 8) (((7 / 8 : ℝ) / (2 * C₀ / c)) / 23040)
  have hr0 : 0 < r := by linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
  have hQmin : 0 < Qmin := by dsimp [Qmin]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hεprod : 0 < εprod := lt_min (by norm_num) (by positivity)
  have hεquarter : εprod ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hεsmall : 720 * εprod < ((7 / 8 : ℝ) / (2 * C₀ / c)) / 16 := by
    have hsmall : εprod ≤ ((7 / 8 : ℝ) / (2 * C₀ / c)) / 23040 := min_le_right _ _
    have hb : 0 < (7 / 8 : ℝ) / (2 * C₀ / c) := by positivity
    linarith only [hsmall, hb]
  refine ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ hq hq₀ hzero parameters records
    hfixed hlower hδ hderiv hfinal z x Atrace hz hanchor Q hQ hscalarLower hscalarUpper hthreshold hQlower
    hqQ hage F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  have hbirthscalar :
      metricScalarAt (H.initialMetric first) (Atrace.point first le_rfl hle) ≤ C₀ * q := by
    rw [hanchor]
    exact (le_abs_self _).trans (hscalar (E := E) (H := H0) (M := M)
      (N := (H.stage first).Carrier) (I := I) (g := g) (x₀ := x₀) (δ := δ) (k := k)
      (d := d) (A := A) (hA := hA) (D := Dbig) (m := m) (ε := ζ)
      w (hζ.trans hεhalf) (by omega) (H.initialMetric first) Jbig hJbig q hq hzero
      (inc z) (z.property.trans_le hmargin))
  have hCθ : (C : ℝ) * B * θ ≤ 1 := by
    have hh : θ ≤ ((C : ℝ) * B + 1)⁻¹ := min_le_right _ _
    have hb := (le_div_iff₀ (by positivity : 0 < (C : ℝ) * B + 1)).mp
      (show θ ≤ 1 / ((C : ℝ) * B + 1) by simpa only [one_div] using hh)
    nlinarith only [hb, hθ.le]
  have hdt0 : 0 ≤ s - H.time first :=
    sub_nonneg.mpr ((H.time_strictMono.monotone hle).trans G.lt.le)
  have htime : C * (s - H.time first) * metricScalarAt L.metric x ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hscalarUpper
      (mul_nonneg C.coe_nonneg hdt0)
    have h₂ := mul_le_mul_of_nonneg_left hage (mul_nonneg C.coe_nonneg hB.le)
    nlinarith only [h₁,h₂,hCθ]
  obtain ⟨hlowerScale, hthresholdScale⟩ := Atrace.terminal_scalar_div_le_birth_scale_of_time_sub_le
    G L hinit x hq₀
    (fun j hf hl => hderiv j hf hl (Atrace.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)))
    (hfinal x.val) hC₀ hbirthscalar hthreshold htime
  have hscaledBirth : c * Q ≤ 2 * C₀ * q := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * C₀)).mp hlowerScale
    nlinarith only [hscalarLower,hh]
  have hratio : Q / q ≤ 2 * C₀ / c := by
    apply (div_le_div_iff₀ hq hc).mpr
    nlinarith only [hscaledBirth]
  have haq : 1 ≤ a₀ * q := by
    have hh := (div_le_iff₀ (mul_pos hc ha₀)).mp hQlower
    have ht := mul_le_mul_of_nonneg_left hscaledBirth ha₀.le
    nlinarith only [hh,ht,hC₀]
  have hdt : 0 ≤ s - H.time first :=
    sub_nonneg.mpr ((H.time_strictMono.monotone hle).trans G.lt.le)
  have htimecap : q * (s - H.time first) ≤ η := by
    calc
      q * (s - H.time first) ≤ (4 * B * Q) * (s - H.time first) :=
        mul_le_mul_of_nonneg_right hqQ hdt
      _ = (4 * B) * (Q * (s - H.time first)) := by ring
      _ ≤ (4 * B) * θ := mul_le_mul_of_nonneg_left hage (by positivity)
      _ ≤ η := by
        have hh := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp
          (show θ ≤ η / (4 * B) from min_le_left _ _)
        nlinarith only [hh]
  exact hexclude (E := E) (H := H0) (M := M) (I := I) (g := g) (x₀ := x₀)
    (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (Dbig := Dbig) (m := m) (ζ := ζ)
    w hmargin hm hζ H first last hle s G L hinit Jbig hJbig q q₀ a₀ hq hq₀
    hthresholdScale.le haq hzero parameters records hfixed hlower hδ hderiv hfinal htimecap
    z x Atrace hz hanchor Q (2 * C₀ / c) hQ hratio hprod hdim O V Φ hcapture
    εprod hεquarter hεsmall hproduct

theorem exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_bounds
    (D r eps a₀ c B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hc : 0 < c) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ : ℝ), 0 < q → 0 < q₀ →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∀ (Q : ℝ) (hQ : 0 < Q), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q →
      2 * q₀ < metricScalarAt L.metric x → Qmin ≤ Q → q ≤ 4 * B * Q →
      Q * (s - H.time first) ≤ θ →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) → False := by
  obtain ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,hall⟩ :=
    exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_upper_bound.{u,uE,uH,uM}
      D r eps a₀ B C ha₀ hB heps hepssmall hr hfit
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,hcase⟩ := hall c hc
  exact ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,hcase⟩

theorem exists_uniform_recent_prepared_cap_product_exclusion
    (D r eps a₀ : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ : ℝ), 0 < q → 0 < q₀ →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∀ (Q : ℝ) (hQ : 0 < Q), Q = metricScalarAt L.metric x →
      2 * q₀ < Q → Qmin ≤ Q → q ≤ 4 * Q → Q * (s - H.time first) ≤ θ →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) → False := by
  obtain ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,hexclude⟩ :=
    exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_bounds.{u,uE,uH,uM}
      D r eps a₀ 1 1 C ha₀ (by norm_num) (by norm_num) heps hepssmall hr hfit
  refine ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ hq hq₀ hzero parameters records
    hfixed hlower hδ hderiv hfinal z x Atrace hz hanchor Q hQ hQeq hthreshold hQlower
    hqQ hage F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  exact hexclude w hmargin hm hζ H first last hle s G L hinit Jbig hJbig q q₀ hq hq₀
    hzero parameters records hfixed hlower hδ hderiv hfinal z x Atrace hz hanchor Q hQ
    (by simpa only [one_mul] using hQeq.le) (by simpa only [one_mul] using hQeq.ge)
    (by simpa only [hQeq] using hthreshold) hQlower (by simpa only [mul_one] using hqQ)
    hage hprod hdim O V Φ hcapture hproduct


theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_upper_bound
    (D r eps a₀ B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ ε₀ δ₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ c : ℝ, 0 < c → ∃ Qmin R εprod : ℝ,
        0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hQ : 0 < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          Surgery.StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → StaticCap.standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : StaticCap.standardCapWindow D,
        ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q → 2 * q₀ < metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ₀,ε₀,δ₀,hθ₀,hε₀,hεhalf,hδ₀,hall⟩ :=
    exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_upper_bound.{u, 0, 0, u}
      D r eps a₀ B C ha₀ hB heps hepssmall hr hfit
  let θ := min θ₀ (min (1/(4*B)) (6 * (C : ℝ) * B + 1)⁻¹)
  have hθ : 0 < θ := lt_min hθ₀ (lt_min (by positivity) (by positivity))
  have hθsmall : B * θ ≤ 1/4 := by
    have hh : θ ≤ 1 / (4 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp hh
    nlinarith only [hd]
  have hbudget : 6 * (C : ℝ) * (B * θ) ≤ 1 := by
    have hh : θ ≤ (6 * (C : ℝ) * B + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hb := (le_div_iff₀ (by positivity : 0 < 6 * (C : ℝ) * B + 1)).mp
      (show θ ≤ 1 / (6 * (C : ℝ) * B + 1) by simpa only [one_div] using hh)
    nlinarith only [hb,hθ.le]
  refine ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,?_⟩
  intro c hc
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,hexclude⟩ := hall c hc
  refine ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,?_⟩
  intro H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ hQ hQlower hderiv hfinal hcrossTime fixed Dbig ζ m hmargin
    hm hζ S hcap center precision order d w Jbig hJbig hzero hmark x hscalarLower hscalarUpper hthreshold
    F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  have hQx : 0 < metricScalarAt L.metric x := (mul_pos hc hQ).trans_le hscalarLower
  rcases H.exists_backwardPointTrace_or_recent_presented_cap_of_incoming_slab
      first last hle G L hinit x hq₀ (Q := B * Q) (θ := B * θ)
      (by linarith) hθsmall hbudget (by
        intro j hf hl
        have heq : (B * θ) / (B * Q) = θ / Q := by field_simp
        rw [heq]
        exact hcrossTime j hf hl)
      (by nlinarith only [hscalarUpper,mul_pos hB hQ]) (fun j hf hl => hderiv j hf.le hl) (hfinal x.val)
      (fun j _ _ => (records j).old_eq_retained) S hcap with htrace | ⟨j,hf,hl,A,b,z,hpres,hbirth,hscalar,hqcap,hagepos,hage,_⟩
  · exact htrace
  · obtain ⟨u,hu,hmarku⟩ := hmark j hf hl b z
    have hageQ : Q * (s - H.time j.succ) ≤ θ₀ := by
      have hh := hcrossTime j hf hl
      have ht : s - H.time j.succ < θ / Q := by linarith
      have hm := (lt_div_iff₀ hQ).mp ht
      exact (by nlinarith : Q * (s - H.time j.succ) ≤ θ).trans (min_le_left _ _)
    have hrmark : ‖u.val‖ < r := hu.trans_lt (by linarith [inv_pos.mpr heps])
    let _ : Fact (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
    exact False.elim (hexclude (w j hf hl b) hmargin hm hζ H j.succ last hl s G L hinit
      (Jbig j hf hl b) (hJbig j hf hl b) (S j hf hl b).neck.scale q₀
      (S j hf hl b).neck.scale_pos hq₀ (hzero j hf hl b) parameters records hfixed hlower
      (fun k hk hkl => hδ k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      (fun k hk hkl => hderiv k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      hfinal u x A hrmark (hbirth.trans hmarku.symm) Q hQ hscalarLower hscalarUpper hthreshold hQlower
      (by nlinarith only [hqcap]) hageQ hprod hdim O V Φ hcapture hproduct)

theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_bounds
    (D r eps a₀ c B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hc : 0 < c) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hQ : 0 < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          Surgery.StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → StaticCap.standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : StaticCap.standardCapWindow D,
        ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q → 2 * q₀ < metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,hall⟩ :=
    exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_upper_bound
      D r eps a₀ B C ha₀ hB heps hepssmall hr hfit
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,hcase⟩ := hall c hc
  exact ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,hcase⟩

theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart
    (D r eps a₀ : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hthreshold : 2 * q₀ < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          Surgery.StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → StaticCap.standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : StaticCap.standardCapWindow D,
        ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), Q = metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q (by linarith) L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((scaleMetric Q (by linarith) L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,htrace⟩ :=
    exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_bounds
      D r eps a₀ 1 1 C ha₀ (by norm_num) (by norm_num) heps hepssmall hr hfit
  refine ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,?_⟩
  intro H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ hthreshold hQlower hderiv hfinal hcrossTime fixed Dbig ζ m hmargin
    hm hζ S hcap center precision order d w Jbig hJbig hzero hmark x hQeq
    F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  exact htrace H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ (by linarith) hQlower hderiv hfinal hcrossTime hmargin hm hζ S hcap
    center precision order d w Jbig hJbig hzero hmark x
    (by simpa only [one_mul] using hQeq.le) (by simpa only [one_mul] using hQeq.ge)
    (by simpa only [hQeq] using hthreshold) hprod hdim O V Φ hcapture hproduct


end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem exists_stage_covering_time_before
    (H : EventData.ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ first : Fin (H.eventCount + 1), first ≤ last ∧ H.time first ≤ t ∧
      ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → t < H.time j.succ := by
  by_cases hlast : H.time last ≤ t
  · refine ⟨last,le_rfl,hlast,?_⟩
    intro j hj hnext
    exact False.elim ((not_le_of_gt j.castSucc_lt_succ) (hnext.trans hj))
  · let tH : Icc (0 : ℝ) H.horizon := ⟨t,ht,(not_le.mp hlast).le.trans (H.time_le_horizon_at last)⟩
    have hle : H.activeStage tH ≤ last := by
      apply H.time_strictMono.le_iff_le.mp
      exact (H.activeStage_time_le tH).trans (not_le.mp hlast).le
    refine ⟨H.activeStage tH,hle,H.activeStage_time_le tH,?_⟩
    intro j hj hnext
    have hn : (H.activeStage tH).val < H.eventCount := lt_of_le_of_lt hj j.isLt
    exact (H.activeStage_before_next tH hn).trans_le
      (H.time_strictMono.monotone (show (⟨(H.activeStage tH).val + 1,by omega⟩ : Fin (H.eventCount+1)) ≤ j.succ from
        Nat.succ_le_succ hj))

theorem exists_eventually_backward_traces_on_compact_of_pointed_product_limit
    (D r eps a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D)
    (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    (s : ℕ → ℝ) (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (L : ∀ i, (G i).TerminalLimitMetric)
    (hinit : ∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
    (x : ∀ i, (G i).terminalRegularOpen) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hQlim : Tendsto Q atTop atTop) {a : ℝ} (ha : 0 < a) (hsa : ∀ i, a ≤ s i) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun i => {
          M := (G i).terminalRegularOpen
          basepoint := x i
          metric := scaleMetric (Q i) (hQ i) (L i).metric } };
    ∀ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (subseq : ℕ → ℕ), StrictMono subseq →
    ∀ (Phi : Convergence.PointedRiemannianConvergenceMaps X P subseq) (Cm : Convergence.MetricConvergenceData Phi),
    (∀ i, Cm.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i) →
    MetricComplete P →
    ∀ {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
      [T2Space N] [ConnectedSpace N]
      (hprod : SmoothRiemannianMetric J N), Module.finrank ℝ F = 2 →
    ∀ e : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ P.M,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P.metric e = hprod.prod (euclideanMetric (E := ℝ)) →
    ∀ (K : Set P.M), IsCompact K →
    (∀ y ∈ K, 0 < metricScalarAt P.metric y) →
    ∃ θ ε₀ δ₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ (parameters : ℕ → CutoffParameters)
      (records : ∀ i, ∀ j : Fin (H i).eventCount, GeometricCutoffRecord (H i) j (parameters i)),
    (∀ i y, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ y) →
    (∀ i y, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) y) →
    (∀ᶠ i in atTop, ∀ j : Fin (H i).eventCount, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ₀) →
    (∀ᶠ i in atTop, (parameters i).modelAccuracy ≤ ε₀) →
    (∀ i, D + 1 ≤ (parameters i).modelRadius) →
    (∀ i, ⌈eps⁻¹⌉₊ + 2 ≤ (parameters i).modelOrder) →
    ∀ (q₀ : ℝ), 0 < q₀ →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ y : ((H i).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q₀ < ((H i).event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (s i), q₀ < (G i).flow.scalar t y →
      |derivWithin (fun v => (G i).flow.scalar v y) (Iic t) t| ≤ Ctime * (G i).flow.scalar t y ^ 2) →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤ metricScalarAt ((records i j).static b).witness.metric
          (((records i j).static b).witness.cap z)) →
    ∀ (center : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ((H i).event j).incoming.terminalRegularOpen)
      (precision : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        normalizedDatum ((H i).event j).terminal.metric (center i j hj b) (precision i j hj b) (order i j hj b))
      (w : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d i j hj b)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos (parameters i).modelRadius
          (parameters i).modelOrder (parameters i).modelAccuracy)
      (Jbig : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → StaticCap.standardCapWindow (parameters i).modelRadius → ((H i).stage j.succ).Carrier),
    (∀ i j hj b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig i j hj b)) →
    (∀ i j hj b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w i j hj b).windowMetric.inner y v z =
      ((records i j).static b).neck.scale * ((H i).initialMetric j.succ).inner (Jbig i j hj b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y z)) →
    (∀ i j hj b z, ∃ u : StaticCap.standardCapWindow (parameters i).modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig i j hj b u = ((records i j).static b).inclusion (((records i j).static b).witness.cap z)) →
    ∀ᶠ i in atTop, ∃ first : Fin ((H (subseq i)).eventCount + 1),
      ∃ hle : first ≤ last (subseq i),
        (H (subseq i)).time first ≤ s (subseq i) - θ / Q (subseq i) ∧
        0 ≤ s (subseq i) - θ / Q (subseq i) ∧
        ∀ y ∈ K, Nonempty (BackwardPointTrace (H (subseq i)) first (last (subseq i)) hle
          (Phi.map i y).val) := by
  intro X P subseq hsubseq Phi Cm hcanonical hcomplete
    F H' M hnorm hspace hfinite htop J hboundary hMtop hMchart hMsmooth hMt2 hMconn
    hprod hdim e he K hK hpositive
  let projection := fun z : P.M => (e.symm z).1
  have hprojection : Function.Surjective projection := fun z => ⟨e (z, 0),by simp [projection]⟩
  let _ : SigmaCompactSpace M := isSigmaCompact_univ_iff.mp (by
    rw [← hprojection.range_eq]
    exact isSigmaCompact_range (continuous_fst.comp e.symm.continuous))
  have hPconn : ConnectedSpace P.M := by
    exact e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let _ : ConnectedSpace P.M := hPconn
  have hdistCont : Continuous (fun y : P.M => (riemannianEDistOf P.metric P.basepoint y).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top P.metric P.basepoint y)).comp
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist P.metric P.basepoint).continuousAt
  obtain ⟨A₀,hA₀⟩ := hK.bddAbove_image hdistCont.continuousOn
  let A : ℝ := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hKA : K ⊆ riemannianClosedBallOf P.metric P.basepoint A := by
    intro y hy
    apply (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top P.metric P.basepoint y) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hA]
    exact (hA₀ ⟨y,hy,rfl⟩).trans (le_max_left _ _)
  obtain ⟨c,B,hc,hB,hcB,hscalar⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_positive_pointed_scalar_bounds_on_compact Phi Cm hcanonical K hK hpositive
  obtain ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,htrace⟩ :=
    EventData.ObservedHistory.exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_bounds
      D r eps a₀ c B Ctime ha₀ hc hB heps hepssmall hr hfit
  have hclosed : RiemannianMetricComplete P.metric := ⟨hcomplete⟩
  obtain ⟨O,hO,hcharts⟩ := Convergence.exists_eventually_fixed_domain_diffeomorph_capturing_balls
    Phi Cm hcanonical e P.basepoint hA hR.le
    (lt_add_one (2 * (2 * A + R)))
    (hclosed.closedEBall_isCompact P.basepoint (2 * (2 * A + R) + 1))
  refine ⟨θ,ε₀,δ₀,hθ,hε₀,hδ₀,?_⟩
  intro parameters records hfixed hlower hdelta haccuracy hmargin hm q₀ hq₀ hderiv hfinal
    hcap center precision order d w Jbig hJbig hzero hmark
  have hlarge : ∀ᶠ i in atTop,
      Qmin ≤ Q (subseq i) ∧ 2 * q₀ < c * Q (subseq i) ∧ θ / Q (subseq i) ≤ a := by
    have hQsub : Tendsto (fun i => Q (subseq i)) atTop atTop := hQlim.comp hsubseq.tendsto_atTop
    filter_upwards [hQsub.eventually (eventually_ge_atTop Qmin),
      hQsub.eventually (eventually_gt_atTop (2 * q₀ / c)),
      hQsub.eventually (eventually_ge_atTop (θ / a))] with i h₁ h₂ h₃
    refine ⟨h₁,?_,?_⟩
    · have hh := (div_lt_iff₀ hc).mp h₂
      simpa only [mul_comm] using hh
    · apply (div_le_iff₀ (hQ (subseq i))).mpr
      have hh := (div_le_iff₀ ha).mp h₃
      simpa only [mul_comm] using hh
  filter_upwards [hscalar,hcharts 2 εprod hεprod,hlarge,
    hsubseq.tendsto_atTop.eventually hdelta,hsubseq.tendsto_atTop.eventually haccuracy]
      with i hsc hchart hlargei hdi hacc
  obtain ⟨V,Ψ,hΨ,hcapture,hjets⟩ := hchart
  have hnonneg : 0 ≤ s (subseq i) - θ / Q (subseq i) :=
    sub_nonneg.mpr (hlargei.2.2.trans (hsa (subseq i)))
  obtain ⟨first,hle,hfirst,hcross⟩ := exists_stage_covering_time_before
    (H (subseq i)) (last (subseq i)) hnonneg
  refine ⟨first,hle,hfirst,hnonneg,?_⟩
  intro y hy
  have hlo : c * Q (subseq i) ≤ metricScalarAt (L (subseq i)).metric (Phi.map i y) := by
    have hh := (hsc.2 y hy).1
    change c ≤ metricScalarAt (scaleMetric (Q (subseq i)) (hQ (subseq i)) (L (subseq i)).metric) (Phi.map i y) at hh
    rw [metricScalarAt_scaleMetric,← div_eq_inv_mul] at hh
    exact (le_div_iff₀ (hQ (subseq i))).mp hh
  have hhi : metricScalarAt (L (subseq i)).metric (Phi.map i y) ≤ B * Q (subseq i) := by
    have hh := (hsc.2 y hy).2
    change metricScalarAt (scaleMetric (Q (subseq i)) (hQ (subseq i)) (L (subseq i)).metric) (Phi.map i y) ≤ B at hh
    rw [metricScalarAt_scaleMetric,← div_eq_inv_mul] at hh
    exact (div_le_iff₀ (hQ (subseq i))).mp hh
  apply htrace (H (subseq i)) first (last (subseq i)) hle (s (subseq i))
    (G (subseq i)) (L (subseq i)) (hinit (subseq i))
    (parameters (subseq i)) (records (subseq i)) (hfixed (subseq i)) (hlower (subseq i))
    (fun j _ hj b => hdi j hj b) q₀ (Q (subseq i)) hq₀ (hQ (subseq i)) hlargei.1
    (fun j _ hj => hderiv (subseq i) j hj) (hfinal (subseq i)) hcross (hmargin (subseq i))
    (hm (subseq i)) hacc (fun j _ _ b => (records (subseq i) j).static b)
    (fun j _ hj => hcap (subseq i) j hj)
    (fun j _ hj => center (subseq i) j hj) (fun j _ hj => precision (subseq i) j hj)
    (fun j _ hj => order (subseq i) j hj) (fun j _ hj => d (subseq i) j hj)
    (fun j _ hj => w (subseq i) j hj) (fun j _ hj => Jbig (subseq i) j hj)
    (fun j _ hj => hJbig (subseq i) j hj) (fun j _ hj => hzero (subseq i) j hj) ?_
    (Phi.map i y) hlo hhi (hlargei.2.1.trans_le hlo) hprod hdim O V Ψ ?_ ?_
  · intro j hf hj b z
    obtain ⟨v,hv,hvmark⟩ := hmark (subseq i) j hj b z
    have hD : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1 := by
      have hri : 0 < r := by
        linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
      have hi : 0 < eps⁻¹ := inv_pos.mpr heps
      linarith only [hr, hfit, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, hri, hi]
    let u : StaticCap.standardCapWindow D := ⟨v.val,hv.trans_lt hD⟩
    exact ⟨u,hv,hvmark⟩
  · intro z hz
    have hz' : z ∈ riemannianClosedBallOf (X.obj (subseq i)).metric (Phi.map i y) R := by
      change riemannianEDistOf (X.obj (subseq i)).metric (Phi.map i y) z ≤ ENNReal.ofReal R
      exact le_of_lt (show riemannianEDistOf (X.obj (subseq i)).metric (Phi.map i y) z < ENNReal.ofReal R from hz)
    exact hcapture y (hKA hy) hz'
  · intro z n hn
    have hh := (hjets z n hn).le
    rw [he] at hh
    exact hh

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_common_backward_trace_window_of_pointed_product_limit
    (D r eps a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ θ ε₀ δ₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    (s : ℕ → ℝ) (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (L : ∀ i, (G i).TerminalLimitMetric),
    (∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
    ∀ (x : ∀ i, (G i).terminalRegularOpen) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i),
    Tendsto Q atTop atTop → ∀ {a : ℝ}, 0 < a → (∀ i, a ≤ s i) →
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun i => {
          M := (G i).terminalRegularOpen
          basepoint := x i
          metric := scaleMetric (Q i) (hQ i) (L i).metric } };
    ∀ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (subseq : ℕ → ℕ), StrictMono subseq →
    ∀ (Phi : Convergence.PointedRiemannianConvergenceMaps X P subseq) (Cm : Convergence.MetricConvergenceData Phi),
    (∀ i, Cm.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i) →
    MetricComplete P →
    ∀ {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
      [T2Space N] [ConnectedSpace N]
      (hprod : SmoothRiemannianMetric J N), Module.finrank ℝ F = 2 →
    ∀ e : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ P.M,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P.metric e = hprod.prod (euclideanMetric (E := ℝ)) →
    (∀ y, metricScalarAt P.metric y ≤ B₀) →
    ∀ (K : Set P.M), IsCompact K → (∀ y ∈ K, 0 < metricScalarAt P.metric y) →
    ∀ (parameters : ℕ → CutoffParameters)
      (records : ∀ i, ∀ j : Fin (H i).eventCount, GeometricCutoffRecord (H i) j (parameters i)),
    (∀ i y, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ y) →
    (∀ i y, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) y) →
    (∀ᶠ i in atTop, ∀ j : Fin (H i).eventCount, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ₀) →
    (∀ᶠ i in atTop, (parameters i).modelAccuracy ≤ ε₀) →
    (∀ i, D + 1 ≤ (parameters i).modelRadius) →
    (∀ i, ⌈eps⁻¹⌉₊ + 2 ≤ (parameters i).modelOrder) →
    ∀ (q₀ : ℝ), 0 < q₀ →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ y : ((H i).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q₀ < ((H i).event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (s i), q₀ < (G i).flow.scalar t y →
      |derivWithin (fun v => (G i).flow.scalar v y) (Iic t) t| ≤ Ctime * (G i).flow.scalar t y ^ 2) →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤ metricScalarAt ((records i j).static b).witness.metric
          (((records i j).static b).witness.cap z)) →
    ∀ (center : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ((H i).event j).incoming.terminalRegularOpen)
      (precision : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        normalizedDatum ((H i).event j).terminal.metric (center i j hj b) (precision i j hj b) (order i j hj b))
      (w : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d i j hj b)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos (parameters i).modelRadius
          (parameters i).modelOrder (parameters i).modelAccuracy)
      (Jbig : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → StaticCap.standardCapWindow (parameters i).modelRadius → ((H i).stage j.succ).Carrier),
    (∀ i j hj b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig i j hj b)) →
    (∀ i j hj b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w i j hj b).windowMetric.inner y v z =
      ((records i j).static b).neck.scale * ((H i).initialMetric j.succ).inner (Jbig i j hj b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y z)) →
    (∀ i j hj b z, ∃ u : StaticCap.standardCapWindow (parameters i).modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig i j hj b u = ((records i j).static b).inclusion (((records i j).static b).witness.cap z)) →
    ∀ᶠ i in atTop, ∃ first : Fin ((H (subseq i)).eventCount + 1),
      ∃ hle : first ≤ last (subseq i),
        (H (subseq i)).time first ≤ s (subseq i) - θ / Q (subseq i) ∧
        0 ≤ s (subseq i) - θ / Q (subseq i) ∧
        ∀ y ∈ K, Nonempty (BackwardPointTrace (H (subseq i)) first (last (subseq i)) hle
          (Phi.map i y).val) := by
  obtain ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,hall⟩ :=
    EventData.ObservedHistory.exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_upper_bound
      D r eps a₀ (B₀ + 1) Ctime ha₀ (add_pos hB₀ zero_lt_one) heps hepssmall hr hfit
  refine ⟨θ,ε₀,δ₀,hθ,hε₀,hδ₀,?_⟩
  intro H last s G L hinit x Q hQ hQlim a ha hsa X P subseq hsubseq Phi Cm hcanonical
    hcomplete F H' M hnorm hspace hfinite htop J hboundary hMtop hMchart hMsmooth hMt2
    hMconn hprod hdim e he hupper K hK hpositive
  let projection := fun z : P.M => (e.symm z).1
  have hprojection : Function.Surjective projection := fun z => ⟨e (z, 0),by simp [projection]⟩
  let _ : SigmaCompactSpace M := isSigmaCompact_univ_iff.mp (by
    rw [← hprojection.range_eq]
    exact isSigmaCompact_range (continuous_fst.comp e.symm.continuous))
  have hPconn : ConnectedSpace P.M := by
    exact e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let _ : ConnectedSpace P.M := hPconn
  have hdistCont : Continuous (fun y : P.M => (riemannianEDistOf P.metric P.basepoint y).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top P.metric P.basepoint y)).comp
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist P.metric P.basepoint).continuousAt
  obtain ⟨A₀,hA₀⟩ := hK.bddAbove_image hdistCont.continuousOn
  let A : ℝ := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hKA : K ⊆ riemannianClosedBallOf P.metric P.basepoint A := by
    intro y hy
    apply (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top P.metric P.basepoint y) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hA]
    exact (hA₀ ⟨y,hy,rfl⟩).trans (le_max_left _ _)
  obtain ⟨c,B,hc,hB,hcB,hscalar⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_positive_pointed_scalar_bounds_on_compact Phi Cm hcanonical K hK hpositive
  obtain ⟨Nupper,hNupper⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains
    Cm hcanonical K hK 1 zero_lt_one
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,htrace⟩ := hall c hc
  have hclosed : RiemannianMetricComplete P.metric := ⟨hcomplete⟩
  obtain ⟨O,hO,hcharts⟩ := Convergence.exists_eventually_fixed_domain_diffeomorph_capturing_balls
    Phi Cm hcanonical e P.basepoint hA hR.le
    (lt_add_one (2 * (2 * A + R)))
    (hclosed.closedEBall_isCompact P.basepoint (2 * (2 * A + R) + 1))
  intro parameters records hfixed hlower hdelta haccuracy hmargin hm q₀ hq₀ hderiv hfinal
    hcap center precision order d w Jbig hJbig hzero hmark
  have hlarge : ∀ᶠ i in atTop,
      Qmin ≤ Q (subseq i) ∧ 2 * q₀ < c * Q (subseq i) ∧ θ / Q (subseq i) ≤ a := by
    have hQsub : Tendsto (fun i => Q (subseq i)) atTop atTop := hQlim.comp hsubseq.tendsto_atTop
    filter_upwards [hQsub.eventually (eventually_ge_atTop Qmin),
      hQsub.eventually (eventually_gt_atTop (2 * q₀ / c)),
      hQsub.eventually (eventually_ge_atTop (θ / a))] with i h₁ h₂ h₃
    refine ⟨h₁,?_,?_⟩
    · have hh := (div_lt_iff₀ hc).mp h₂
      simpa only [mul_comm] using hh
    · apply (div_le_iff₀ (hQ (subseq i))).mpr
      have hh := (div_le_iff₀ ha).mp h₃
      simpa only [mul_comm] using hh
  filter_upwards [hscalar,eventually_ge_atTop Nupper,hcharts 2 εprod hεprod,hlarge,
    hsubseq.tendsto_atTop.eventually hdelta,hsubseq.tendsto_atTop.eventually haccuracy]
      with i hsc hiUpper hchart hlargei hdi hacc
  obtain ⟨V,Ψ,hΨ,hcapture,hjets⟩ := hchart
  have hnonneg : 0 ≤ s (subseq i) - θ / Q (subseq i) :=
    sub_nonneg.mpr (hlargei.2.2.trans (hsa (subseq i)))
  obtain ⟨first,hle,hfirst,hcross⟩ := exists_stage_covering_time_before
    (H (subseq i)) (last (subseq i)) hnonneg
  refine ⟨first,hle,hfirst,hnonneg,?_⟩
  intro y hy
  have hlo : c * Q (subseq i) ≤ metricScalarAt (L (subseq i)).metric (Phi.map i y) := by
    have hh := (hsc.2 y hy).1
    change c ≤ metricScalarAt (scaleMetric (Q (subseq i)) (hQ (subseq i)) (L (subseq i)).metric) (Phi.map i y) at hh
    rw [metricScalarAt_scaleMetric,← div_eq_inv_mul] at hh
    exact (le_div_iff₀ (hQ (subseq i))).mp hh
  have hhi : metricScalarAt (L (subseq i)).metric (Phi.map i y) ≤ (B₀ + 1) * Q (subseq i) := by
    have herr := (abs_lt.mp ((hNupper i hiUpper).2 y hy)).2
    have hh : metricScalarAt (X.obj (subseq i)).metric (Phi.map i y) ≤ B₀ + 1 := by
      linarith only [herr, hupper y]
    change metricScalarAt (scaleMetric (Q (subseq i)) (hQ (subseq i)) (L (subseq i)).metric) (Phi.map i y) ≤ B₀ + 1 at hh
    rw [metricScalarAt_scaleMetric,← div_eq_inv_mul] at hh
    exact (div_le_iff₀ (hQ (subseq i))).mp hh
  apply htrace (H (subseq i)) first (last (subseq i)) hle (s (subseq i))
    (G (subseq i)) (L (subseq i)) (hinit (subseq i))
    (parameters (subseq i)) (records (subseq i)) (hfixed (subseq i)) (hlower (subseq i))
    (fun j _ hj b => hdi j hj b) q₀ (Q (subseq i)) hq₀ (hQ (subseq i)) hlargei.1
    (fun j _ hj => hderiv (subseq i) j hj) (hfinal (subseq i)) hcross (hmargin (subseq i))
    (hm (subseq i)) hacc (fun j _ _ b => (records (subseq i) j).static b)
    (fun j _ hj => hcap (subseq i) j hj)
    (fun j _ hj => center (subseq i) j hj) (fun j _ hj => precision (subseq i) j hj)
    (fun j _ hj => order (subseq i) j hj) (fun j _ hj => d (subseq i) j hj)
    (fun j _ hj => w (subseq i) j hj) (fun j _ hj => Jbig (subseq i) j hj)
    (fun j _ hj => hJbig (subseq i) j hj) (fun j _ hj => hzero (subseq i) j hj) ?_
    (Phi.map i y) hlo hhi (hlargei.2.1.trans_le hlo) hprod hdim O V Ψ ?_ ?_
  · intro j hf hj b z
    obtain ⟨v,hv,hvmark⟩ := hmark (subseq i) j hj b z
    have hD : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1 := by
      have hri : 0 < r := by
        linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
      have hi : 0 < eps⁻¹ := inv_pos.mpr heps
      linarith only [hr, hfit, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, hri, hi]
    let u : StaticCap.standardCapWindow D := ⟨v.val,hv.trans_lt hD⟩
    exact ⟨u,hv,hvmark⟩
  · intro z hz
    have hz' : z ∈ riemannianClosedBallOf (X.obj (subseq i)).metric (Phi.map i y) R := by
      change riemannianEDistOf (X.obj (subseq i)).metric (Phi.map i y) z ≤ ENNReal.ofReal R
      exact le_of_lt (show riemannianEDistOf (X.obj (subseq i)).metric (Phi.map i y) z < ENNReal.ofReal R from hz)
    exact hcapture y (hKA hy) hz'
  · intro z n hn
    have hh := (hjets z n hn).le
    rw [he] at hh
    exact hh

end DifferentialGeometry.RicciFlow.Surgery.Topology
