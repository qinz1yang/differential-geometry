module

public import DifferentialGeometry.Geometry.Neck.StandardCap.WindowCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindow.UniformBounds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section PreparedCapWindowSurvivalMerge

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_prepared_cap_window_survival_time
    (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
          by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : StaticCap.standardCapWindow D → H.backwardSurvivorDomain first last hle,
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x := by
  obtain ⟨C₀,hC₀,hscalar_bound⟩ := Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD65 : 65 ≤ D := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  have hceil : 2 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) from
      (by linarith : (2 : ℝ) ≤ eps⁻¹).trans (Nat.le_ceil _))
  obtain ⟨η,ε₀,hη,hε₀,hεhalf,hsurvive⟩ :=
    exists_uniform_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  obtain ⟨δ₀,hδ₀,hsurvive⟩ := hsurvive D hD65
  refine ⟨C₀,η,ε₀,δ₀,hC₀,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero parameters records hfixed hlower hδ hderiv htime
    z endpoint Atrace hanchor
  have hD : 0 < D := by linarith only [hD65]
  have hDD : D ≤ Dbig := by linarith only [hmargin]
  obtain ⟨wsmall,hwsmall⟩ : ∃ ws : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ,
      ws = w.restrictWindow hD hDD := ⟨_,rfl⟩
  obtain ⟨hJ,hupperRaw,hmetricRaw,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hscalar_bound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hupper : ∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace Background.ThreeModel x,
      wsmall.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    rw [hwsmall]
    exact hupperRaw
  have hmetric : ∀ x (v t : TangentSpace Background.ThreeModel x), wsmall.windowMetric.inner x v t =
      q*(H.initialMetric first).inner (J x)
        (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x t) := by
    rw [hwsmall]
    exact hmetricRaw
  exact hsurvive wsmall (by omega) hζ hupper H first last hle J hJ q q₀ a₀ hq hq₀ hq₀Q haq
    hmetric hscalar parameters records hfixed hlower hδ hderiv htime z endpoint Atrace hanchor

theorem exists_uniform_prepared_incoming_cap_window_survival_time
    (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
          by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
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
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x).val = J x := by
  obtain ⟨C₀,hC₀,hscalar_bound⟩ := Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  obtain ⟨η,ε₀,δ₀,hη,hε₀,hεhalf,hδ₀,hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time D r eps C₀ C hC₀ heps hepssmall hr hfit
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD65 : 65 ≤ D := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  refine ⟨C₀,η,ε₀,δ₀,hC₀,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero parameters records hfixed hlower hδ hderiv hfinal htime
    z endpoint Atrace hanchor
  have hD : 0 < D := by linarith only [hD65]
  have hDD : D ≤ Dbig := by linarith only [hmargin]
  obtain ⟨wsmall,hwsmall⟩ : ∃ ws : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ,
      ws = w.restrictWindow hD hDD := ⟨_,rfl⟩
  obtain ⟨hJ,hupperRaw,hmetricRaw,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hscalar_bound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hupper : ∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace Background.ThreeModel x,
      wsmall.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    rw [hwsmall]
    exact hupperRaw
  have hmetric : ∀ x (v t : TangentSpace Background.ThreeModel x), wsmall.windowMetric.inner x v t =
      q*(H.initialMetric first).inner (J x)
        (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x t) := by
    rw [hwsmall]
    exact hmetricRaw
  exact hsurvive wsmall hm hζ hupper H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq
    hmetric hscalar parameters records hfixed hlower hδ hderiv hfinal htime z endpoint Atrace hanchor

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end PreparedCapWindowSurvivalMerge


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u uE uH uM

theorem exists_uniform_prepared_incoming_cap_closedBall_curvature_derivative_bound
    (N : ℕ) (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ η ε₀ δ₀ B : ℝ, 1 ≤ B ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      max ⌈eps⁻¹⌉₊ N + 2 ≤ m → ζ ≤ ε₀ →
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
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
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
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B) ∧
        ∀ (Q Cscale d ρ : ℝ) (hQ : 0 < Q),
          0 < Cscale → q ≤ Cscale * Q → 0 ≤ d → 0 ≤ ρ →
          ∀ y : G.terminalRegularOpen,
            riemannianEDistOf L.metric x y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
            2 * ‖z.val‖ + (d + ρ) * Real.sqrt Cscale < r / 2 →
            ∀ p ∈ riemannianClosedBallOf L.metric y (ρ / Real.sqrt Q), ∀ j ≤ N,
              curvDerivNormSq j (scaleMetric Q hQ L.metric) p ≤ Cscale ^ (j+2) * B ∧
              curvDerivNorm j (scaleMetric Q hQ L.metric) p ≤ Real.sqrt (Cscale ^ (j+2) * B) := by
  obtain ⟨C₀,hC₀,hscalar,η,ε₀,δ₀,B,hB,hη,hε₀,hεhalf,hδ₀,hprepared⟩ :=
    exists_uniform_prepared_incoming_cap_curvature_derivative_bound N D r eps C
      heps hepssmall hr hfit
  refine ⟨C₀,hC₀,hscalar,η,ε₀,δ₀,B,hB,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  obtain ⟨Ξ,hΞ,hbirth,hpoint,hmetric,hjets⟩ :=
    hprepared w hmargin hm hζ H first last hle s G L hinit Jbig hJbig
      q q₀ a₀ hq hq₀ hq₀Q haq hzero parameters records hfixed hlower hδ hderiv hfinal
      htime z x Atrace hanchor
  refine ⟨Ξ,hΞ,hbirth,hpoint,hmetric,hjets,?_⟩
  intro Q Cscale d ρ hQ hCscale hscale hd hρ y hnear hreserve
  let Φ := H.backwardSurvivorIncomingMap first last hle G ∘ Ξ
  have hlocal : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G)
      (fun p => DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
        (hΞ.isImmersion.isImmersionAt p))
  have hinj : Injective Φ :=
    (H.backwardSurvivorIncomingMap_injective first last hle G).comp hΞ.isEmbedding.injective
  have hrpos : 0 < r := by
    linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
  have hrD : r < D := by linarith only [hfit, hrpos, inv_pos.mpr heps]
  let gap := r / 2 - (2 * ‖z.val‖ + (d + ρ) * Real.sqrt Cscale)
  have hgap : 0 < gap := sub_pos.mpr hreserve
  have hsqrt : 0 < Real.sqrt Cscale := Real.sqrt_pos.mpr hCscale
  let ρcapture := ρ + gap / (2 * Real.sqrt Cscale)
  have hρcapture : ρ < ρcapture := by
    exact lt_add_of_pos_right _ (div_pos hgap (mul_pos (by norm_num) hsqrt))
  have hquot : gap / (2 * Real.sqrt Cscale) * Real.sqrt Cscale = gap / 2 := by
    field_simp [hsqrt.ne']
  have houter : 2 * ‖z.val‖ + (d + ρcapture) * Real.sqrt Cscale ≤ r / 2 := by
    dsimp only [ρcapture]
    dsimp only [gap] at hquot
    nlinarith only [hquot, hreserve]
  have hinner : 2 * ‖z.val‖ + d * Real.sqrt Cscale < r / 2 := by
    nlinarith only [hreserve, mul_nonneg hρ hsqrt.le]
  have hanchorRadius : ‖z.val‖ < r := by
    nlinarith only [hinner, mul_nonneg hd hsqrt.le, norm_nonneg z.val]
  obtain ⟨_,hball⟩ := StandardCap.curvature_derivative_bound_near_window_anchor L.metric
    hrpos (le_refl r) (by linarith only [hrpos, hrD]) hq hQ hCscale
    (by linarith only [hB]) hscale hd
    (hρ.trans hρcapture.le) Φ hlocal hinj
    (fun p hp => hmetric p (hp.trans_lt hrD)) N hjets z (le_refl _) hanchorRadius y
    (by simpa only [Φ, Function.comp_apply, hpoint] using hnear) hinner houter
  intro p hp j hj
  have hmem : p ∈ riemannianBallOf L.metric y (ρcapture / Real.sqrt Q) :=
    hp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos (hρ.trans_lt hρcapture)
      (Real.sqrt_pos.mpr hQ))).mpr ((div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hQ)).mpr hρcapture))
  have hb := hball p hmem j hj
  exact ⟨hb,Real.sqrt_le_sqrt hb⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
