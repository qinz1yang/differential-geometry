module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.FirstContact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialScalarDerivativeBounds

public section

noncomputable section
open Set
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_pos_le_positive_stage_time_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ last : Fin (H.eventCount + 1), last ≠ 0 → a ≤ H.time last := by
  obtain ⟨a, ha, htime⟩ := exists_pos_le_singular_incoming_time_of_initialIdentification P g
  refine ⟨a, ha, ?_⟩
  intro H A hsing last hlast
  cases last using Fin.cases with
  | zero => exact (hlast rfl).elim
  | succ i =>
    let j : Fin H.eventCount := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hfirst := htime H A hsing j.castSucc (H.time j.succ)
      (H.event j).incoming (H.event_initial j) (hsing j)
    exact hfirst.trans (H.time_strictMono.monotone
      (show j.succ ≤ i.succ from Nat.succ_le_succ (Nat.zero_le _)))

theorem exists_pos_lt_scalar_derivative_failure_time_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a : ℝ, 0 < a ∧ ∀ C : ℝ, 0 < C → ∃ q : ℝ, 0 < q ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ (last : Fin (H.eventCount + 1)) (finish : ℝ)
        (G : (H.stage last).IncomingSlab (H.time last) finish),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ t ∈ Ioo (H.time last) finish, ∀ x : (H.stage last).Carrier,
        q ≤ G.flow.scalar t x →
        (C ^ 2 * G.flow.scalar t x ^ 3 ≤
          (G.flow.metric t).inner x (gradientFun (G.flow.metric t) (G.flow.scalar t) x)
            (gradientFun (G.flow.metric t) (G.flow.scalar t) x) ∨
          C * G.flow.scalar t x ^ 2 ≤ |derivWithin (fun v => G.flow.scalar v x) (Iic t) t|) →
        a < t := by
  obtain ⟨aSing, haSing, hstage⟩ := exists_pos_le_positive_stage_time_of_initialIdentification P g
  obtain ⟨τ, hτ, hseed⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_uniform_initial_scalar_derivative_bounds_of_isometry P g
  refine ⟨min aSing τ, lt_min haSing hτ, ?_⟩
  intro C hC
  obtain ⟨q, hq, hbound⟩ := hseed C hC
  refine ⟨q, hq, ?_⟩
  intro H A hsing last finish G hinit t ht x hqx hfail
  by_cases hlast : last = 0
  · subst last
    have hz : H.time 0 = 0 := H.time_zero
    let F : (H.stage 0).IncomingSlab 0 finish := hz ▸ G
    have hFmetric : F.flow.metric = G.flow.metric := incomingSlab_cast_metric hz G
    have hFscalar : F.flow.scalar = G.flow.scalar := by
      funext r y
      change metricScalarAt (F.flow.metric r) y = metricScalarAt (G.flow.metric r) y
      rw [hFmetric]
    have hmetric : ∀ y : P.Carrier, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        (F.flow.metric 0).inner (A.map y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.map y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.map y w) = g.inner y v w := by
      intro y v w
      rw [hFmetric, ← hz, hinit]
      exact A.metric_eq y v w
    have ht0 : 0 < t := by simpa only [H.time_zero] using ht.1
    by_contra hn
    have httau : t ≤ τ := (le_of_not_gt hn).trans (min_le_right _ _)
    have hb := hbound F A.map hmetric t ⟨ht0, httau⟩ ht.2 x
    rw [hFmetric, hFscalar, max_eq_right hqx] at hb
    exact hfail.elim (fun h => (not_le_of_gt hb.1) h) (fun h => (not_le_of_gt hb.2) h)
  · exact (min_le_left aSing τ).trans_lt ((hstage H A hsing last hlast).trans_lt ht.1)

private theorem gradient_norm_sq_ge_of_direction_eq
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric) (f : P.Carrier → ℝ) (x : P.Carrier)
    {A : ℝ} (hA : 0 < A) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (hv : v ≠ 0)
    (heq : A * Real.sqrt (g.inner x v v) =
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) f x v)|) :
    A ^ 2 ≤ g.inner x (gradientFun g f x) (gradientFun g f x) := by
  by_contra h
  have hn := metric_inner_self_nonneg g x (gradientFun g f x)
  have hs : Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) < A :=
    (Real.sqrt_lt hn hA.le).mpr (lt_of_not_ge h)
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g x (gradientFun g f x) v
  rw [inner_gradientFun] at hcs
  have hvpos : 0 < Real.sqrt (g.inner x v v) := Real.sqrt_pos.mpr (g.pos x v hv)
  exact (not_lt_of_ge (heq.trans_le hcs)) (mul_lt_mul_of_pos_right hs hvpos)

theorem exists_pos_lt_scalar_derivative_contact_time_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a : ℝ, 0 < a ∧ ∀ C : ℝ, 0 < C → ∃ q : ℝ, 0 < q ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ (last : Fin (H.eventCount + 1)) (finish : ℝ)
        (G : (H.stage last).IncomingSlab (H.time last) finish),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ t ∈ Ioo (H.time last) finish, ∀ x : (H.stage last).Carrier,
        q ≤ G.flow.scalar t x →
        ((∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x, v ≠ 0 ∧
          C * G.flow.scalar t x * Real.sqrt (G.flow.scalar t x) *
            Real.sqrt ((G.flow.metric t).inner x v v) =
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (G.flow.scalar t) x v)|) ∨
          |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| = C * G.flow.scalar t x ^ 2) →
        a < t := by
  obtain ⟨a, ha, hfloor⟩ := exists_pos_lt_scalar_derivative_failure_time_of_initialIdentification P g
  refine ⟨a, ha, ?_⟩
  intro C hC
  obtain ⟨q, hq, hbound⟩ := hfloor C hC
  refine ⟨q, hq, ?_⟩
  intro H A hsing last finish G hinit t ht x hqx hcontact
  apply hbound H A hsing last finish G hinit t ht x hqx
  rcases hcontact with ⟨v, hv, heq⟩ | heq
  · left
    have hR : 0 < G.flow.scalar t x := hq.trans_le hqx
    have hb := gradient_norm_sq_ge_of_direction_eq (G.flow.metric t)
      (G.flow.scalar t) x (by positivity) v hv heq
    have hs := Real.sq_sqrt hR.le
    have hpow : (C * G.flow.scalar t x * Real.sqrt (G.flow.scalar t x)) ^ 2 =
        C ^ 2 * G.flow.scalar t x ^ 3 := by
      calc
        _ = C ^ 2 * G.flow.scalar t x ^ 2 * Real.sqrt (G.flow.scalar t x) ^ 2 := by ring
        _ = _ := by rw [hs]; ring
    rw [hpow] at hb
    exact hb
  · exact Or.inr heq.ge

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem IncomingSlab.exists_closedPrefix_first_scalar_derivative_contact
    {P : OrientedThreeStage.{u}} {start finish : ℝ} (G : P.IncomingSlab start finish)
    {a b C q Q : ℝ} (hstart : start < a) (hab : a ≤ b) (hfinish : b < finish)
    (hC : 0 < C) (hq : 0 < q) (hqQ : q ≤ Q)
    (hinitial : ∀ x : P.Carrier,
      (G.flow.metric a).inner x (gradientFun (G.flow.metric a) (G.flow.scalar a) x)
        (gradientFun (G.flow.metric a) (G.flow.scalar a) x) < C ^ 2 * (max q (G.flow.scalar a x)) ^ 3 ∧
      |derivWithin (fun t => G.flow.scalar t x) (Iic a) a| < C * (max q (G.flow.scalar a x)) ^ 2)
    (hlow : ∀ t ∈ Icc a b, ∀ x : P.Carrier, G.flow.scalar t x ≤ Q →
      (G.flow.metric t).inner x (gradientFun (G.flow.metric t) (G.flow.scalar t) x)
        (gradientFun (G.flow.metric t) (G.flow.scalar t) x) < C ^ 2 * (max q (G.flow.scalar t x)) ^ 3 ∧
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| < C * (max q (G.flow.scalar t x)) ^ 2)
    (hpast : ∀ t ∈ Ioo start a, ∀ y : P.Carrier, q ≤ G.flow.scalar t y →
      (G.flow.metric t).inner y (gradientFun (G.flow.metric t) (G.flow.scalar t) y)
        (gradientFun (G.flow.metric t) (G.flow.scalar t) y) < C ^ 2 * G.flow.scalar t y ^ 3 ∧
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| < C * G.flow.scalar t y ^ 2)
    (hfail : ∃ x : P.Carrier,
      C ^ 2 * (max q (G.flow.scalar b x)) ^ 3 ≤
        (G.flow.metric b).inner x (gradientFun (G.flow.metric b) (G.flow.scalar b) x)
          (gradientFun (G.flow.metric b) (G.flow.scalar b) x) ∨
      C * (max q (G.flow.scalar b x)) ^ 2 ≤ |derivWithin (fun t => G.flow.scalar t x) (Iic b) b|) :
    ∃ (τ : ℝ) (hτ : τ ∈ Ioc a b),
      let S := G.closedPrefix τ (hstart.trans hτ.1) (hτ.2.trans_lt hfinish);
      ∃ x : P.Carrier, Q < S.flow.scalar τ x ∧
      ((∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x, v ≠ 0 ∧
        C * S.flow.scalar τ x * Real.sqrt (S.flow.scalar τ x) *
            Real.sqrt ((S.flow.metric τ).inner x v v) =
          |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (S.flow.scalar τ) x v)|) ∨
        |derivWithin (fun t => S.flow.scalar t x) (Iic τ) τ| = C * S.flow.scalar τ x ^ 2) ∧
      (∀ t ∈ Ico a τ, ∀ y : P.Carrier, q ≤ S.flow.scalar t y →
        (S.flow.metric t).inner y (gradientFun (S.flow.metric t) (S.flow.scalar t) y)
          (gradientFun (S.flow.metric t) (S.flow.scalar t) y) < C ^ 2 * S.flow.scalar t y ^ 3 ∧
        (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y, |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (S.flow.scalar t) y v)| ≤
          C * S.flow.scalar t y * Real.sqrt (S.flow.scalar t y) *
            Real.sqrt ((S.flow.metric t).inner y v v)) ∧
        |derivWithin (fun v => S.flow.scalar v y) (Iic t) t| < C * S.flow.scalar t y ^ 2) ∧
      (∀ t ∈ Ioo start τ, ∀ y : P.Carrier, q ≤ S.flow.scalar t y →
        (S.flow.metric t).inner y (gradientFun (S.flow.metric t) (S.flow.scalar t) y)
          (gradientFun (S.flow.metric t) (S.flow.scalar t) y) < C ^ 2 * S.flow.scalar t y ^ 3 ∧
        |derivWithin (fun v => S.flow.scalar v y) (Iic t) t| < C * S.flow.scalar t y ^ 2) ∧
      (∀ y : P.Carrier, q ≤ S.flow.scalar τ y →
        (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y, |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (S.flow.scalar τ) y v)| ≤
          C * S.flow.scalar τ y * Real.sqrt (S.flow.scalar τ y) *
            Real.sqrt ((S.flow.metric τ).inner y v v)) ∧
        |derivWithin (fun v => S.flow.scalar v y) (Iic τ) τ| ≤ C * S.flow.scalar τ y ^ 2) := by
  have hinterval : Icc a b ⊆ Ioo start finish := fun t ht =>
    ⟨hstart.trans_le ht.1, ht.2.trans_lt hfinish⟩
  obtain ⟨τ, hτ, x, hhigh, hcontact, hbefore, hat⟩ :=
    G.flow.exists_first_scalar_derivative_contact_above_scalar_bound G.equation hab hinterval
      hC hq hqQ hinitial hlow hfail
  refine ⟨τ, hτ, x, hhigh, hcontact, hbefore, ?_, hat⟩
  intro t ht y hy
  by_cases hta : t < a
  · exact hpast t ⟨ht.1, hta⟩ y hy
  · have hb := hbefore t ⟨le_of_not_gt hta, ht.2⟩ y hy
    exact ⟨hb.1, hb.2.2⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Filter
open scoped _root_.Topology

universe v

theorem exists_scalar_derivative_contact_sequence_of_failures
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}) (g : P.Metric) (Dbig : ℝ) (m : ℕ) {C q amin δ₀ : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hamin : 0 < amin)
    (hcounter : ∀ Q : ℝ, q ≤ Q → ∀ ε : ℝ, 0 < ε →
      ∃ (H : RetainedCoreHistory.{v}) (_ : InitialIdentification P g H.toHistory)
        (parameters : CutoffParameters)
        (records : ∀ j, GeometricCutoffRecord H.toHistory j parameters)
        (finish : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) finish) (a b : ℝ),
        G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) ∧
        H.time (Fin.last H.eventCount) < a ∧ a ≤ b ∧ b < finish ∧ amin ≤ a ∧
        parameters.modelRadius = Dbig ∧ m ≤ parameters.modelOrder ∧
        (∀ j boundary, ((records j).static boundary).hasCanonicalWindow) ∧
        parameters.modelAccuracy ≤ ε ∧
        (∀ j boundary, (records j).delta boundary ≤ δ₀) ∧
        (∀ j, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          ∀ y : (H.stage j.castSucc).Carrier, q < (H.toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
        (∀ x,
          (G.flow.metric a).inner x (gradientFun (G.flow.metric a) (G.flow.scalar a) x)
            (gradientFun (G.flow.metric a) (G.flow.scalar a) x) < C ^ 2 * (max q (G.flow.scalar a x)) ^ 3 ∧
          |derivWithin (fun t => G.flow.scalar t x) (Iic a) a| < C * (max q (G.flow.scalar a x)) ^ 2) ∧
        (∀ t ∈ Icc a b, ∀ x, G.flow.scalar t x ≤ Q →
          (G.flow.metric t).inner x (gradientFun (G.flow.metric t) (G.flow.scalar t) x)
            (gradientFun (G.flow.metric t) (G.flow.scalar t) x) < C ^ 2 * (max q (G.flow.scalar t x)) ^ 3 ∧
          |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| < C * (max q (G.flow.scalar t x)) ^ 2) ∧
        (∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) a, ∀ y, q ≤ G.flow.scalar t y →
          (G.flow.metric t).inner y (gradientFun (G.flow.metric t) (G.flow.scalar t) y)
            (gradientFun (G.flow.metric t) (G.flow.scalar t) y) < C ^ 2 * G.flow.scalar t y ^ 3 ∧
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| < C * G.flow.scalar t y ^ 2) ∧
        (∃ x,
          C ^ 2 * (max q (G.flow.scalar b x)) ^ 3 ≤
            (G.flow.metric b).inner x (gradientFun (G.flow.metric b) (G.flow.scalar b) x)
              (gradientFun (G.flow.metric b) (G.flow.scalar b) x) ∨
          C * (max q (G.flow.scalar b x)) ^ 2 ≤ |derivWithin (fun t => G.flow.scalar t x) (Iic b) b|)) :
    ∃ (H : ℕ → RetainedCoreHistory.{v}) (_ : ∀ i, InitialIdentification P g (H i).toHistory)
      (parameters : ℕ → CutoffParameters)
      (records : ∀ i j, GeometricCutoffRecord (H i).toHistory j (parameters i))
      (finish : ℕ → ℝ)
      (G : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).IncomingSlab
        ((H i).time (Fin.last (H i).eventCount)) (finish i)) (a b : ℕ → ℝ)
      (hstart : ∀ i, (H i).time (Fin.last (H i).eventCount) < a i)
      (hfinish : ∀ i, b i < finish i) (τ : ℕ → ℝ) (hτ : ∀ i, τ i ∈ Ioc (a i) (b i)),
      let A := fun i => (G i).closedPrefix (τ i) ((hstart i).trans (hτ i).1)
        ((hτ i).2.trans_lt (hfinish i));
      ∃ x : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).Carrier,
        (∀ i, (G i).flow.metric ((H i).time (Fin.last (H i).eventCount)) =
          (H i).initialMetric (Fin.last (H i).eventCount)) ∧
        (∀ i, 0 < τ i ∧ amin ≤ τ i) ∧
        (∀ i, (parameters i).modelRadius = Dbig) ∧
        (∀ i, m ≤ (parameters i).modelOrder) ∧
        (∀ i j boundary, ((records i j).static boundary).hasCanonicalWindow) ∧
        (∀ i j boundary, (records i j).delta boundary ≤ δ₀) ∧
        (∀ i j, ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          ∀ y : ((H i).stage j.castSucc).Carrier,
          q < ((H i).toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
        Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) ∧
        Tendsto (fun i => (A i).flow.scalar (τ i) (x i)) atTop atTop ∧
        (∀ i : ℕ, q + (i : ℝ) + 1 < (A i).flow.scalar (τ i) (x i) ∧
          ((∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i), v ≠ 0 ∧
            C * (A i).flow.scalar (τ i) (x i) * Real.sqrt ((A i).flow.scalar (τ i) (x i)) *
                Real.sqrt (((A i).flow.metric (τ i)).inner (x i) v v) =
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (τ i)) (x i) v)|) ∨
            |derivWithin (fun t => (A i).flow.scalar t (x i)) (Iic (τ i)) (τ i)| =
              C * (A i).flow.scalar (τ i) (x i) ^ 2) ∧
          (∀ t ∈ Ico (a i) (τ i), ∀ y, q ≤ (A i).flow.scalar t y →
            ((A i).flow.metric t).inner y
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y)
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y) <
                C ^ 2 * (A i).flow.scalar t y ^ 3 ∧
            (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar t) y v)| ≤
                C * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
                  Real.sqrt (((A i).flow.metric t).inner y v v)) ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| <
              C * (A i).flow.scalar t y ^ 2) ∧
          (∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (τ i), ∀ y,
            q ≤ (A i).flow.scalar t y →
            ((A i).flow.metric t).inner y
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y)
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y) <
                C ^ 2 * (A i).flow.scalar t y ^ 3 ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| <
              C * (A i).flow.scalar t y ^ 2) ∧
          (∀ y, q ≤ (A i).flow.scalar (τ i) y →
            (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (τ i)) y v)| ≤
                C * (A i).flow.scalar (τ i) y * Real.sqrt ((A i).flow.scalar (τ i) y) *
                  Real.sqrt (((A i).flow.metric (τ i)).inner y v v)) ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic (τ i)) (τ i)| ≤
              C * (A i).flow.scalar (τ i) y ^ 2)) := by
  classical
  have hchoice (i : ℕ) := hcounter (q + (i : ℝ) + 1)
    (by have hi := Nat.cast_nonneg (α := ℝ) i; linarith)
    (1 / ((i : ℝ) + 1)) (by positivity)
  choose H identification parameters records finish G a b hinit hstart hab hfinish hminimum
    hmodelradius hmodelorder hwindows haccuracy hdelta hold hinitial hlow hpast hfail using hchoice
  have hcontact (i : ℕ) := (G i).exists_closedPrefix_first_scalar_derivative_contact
    (hstart i) (hab i) (hfinish i) hC hq
    (show q ≤ q + (i : ℝ) + 1 by have hi := Nat.cast_nonneg (α := ℝ) i; linarith)
    (hinitial i) (hlow i) (hpast i) (hfail i)
  choose τ hτ x hhigh hcontact hbefore hpast hat using hcontact
  refine ⟨H, identification, parameters, records, finish, G, a, b, hstart, hfinish, τ, hτ,
    x, hinit, ?_, hmodelradius, hmodelorder, hwindows, hdelta, hold, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hamin.trans_le ((hminimum i).trans (hτ i).1.le),
      (hminimum i).trans (hτ i).1.le⟩
  · exact squeeze_zero (fun i => (parameters i).modelAccuracy_pos.le) haccuracy
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have hQ : Tendsto (fun i : ℕ => q + (i : ℝ) + 1) atTop atTop := by
      have hnat := tendsto_atTop_add_const_right atTop (q + 1)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      convert hnat using 1
      ext i
      ring
    exact tendsto_atTop_mono (fun i => (hhigh i).le) hQ
  · exact fun i => ⟨hhigh i, hcontact i, hbefore i, hpast i, hat i⟩

theorem exists_scalar_derivative_contact_sequence_of_bounded_failures
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}) (g : P.Metric) (Dbig : ℝ) (m : ℕ) (B δ₀ : ℝ) :
    ∃ amin : ℝ, 0 < amin ∧ ∀ C : ℝ, 0 < C → ∃ q : ℝ, 0 < q ∧
    ((∀ Q : ℝ, q ≤ Q → ∀ ε : ℝ, 0 < ε →
      ∃ (H : RetainedCoreHistory.{v}) (_ : InitialIdentification P g H.toHistory)
        (parameters : CutoffParameters)
        (records : ∀ j, GeometricCutoffRecord H.toHistory j parameters)
        (finish : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) finish) (a b : ℝ),
        G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) ∧
        H.time (Fin.last H.eventCount) = H.horizon ∧ finish ≤ B ∧
        H.time (Fin.last H.eventCount) < a ∧ a ≤ b ∧ b < finish ∧
        parameters.modelRadius = Dbig ∧ m ≤ parameters.modelOrder ∧
        (∀ j boundary, ((records j).static boundary).hasCanonicalWindow) ∧
        parameters.modelAccuracy ≤ ε ∧
        (∀ j boundary, (records j).delta boundary ≤ δ₀) ∧
        (∀ j, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          ∀ y : (H.stage j.castSucc).Carrier, q < (H.toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
        (∀ x,
          (G.flow.metric a).inner x (gradientFun (G.flow.metric a) (G.flow.scalar a) x)
            (gradientFun (G.flow.metric a) (G.flow.scalar a) x) < C ^ 2 * (max q (G.flow.scalar a x)) ^ 3 ∧
          |derivWithin (fun t => G.flow.scalar t x) (Iic a) a| < C * (max q (G.flow.scalar a x)) ^ 2) ∧
        (∀ t ∈ Icc a b, ∀ x, G.flow.scalar t x ≤ Q →
          (G.flow.metric t).inner x (gradientFun (G.flow.metric t) (G.flow.scalar t) x)
            (gradientFun (G.flow.metric t) (G.flow.scalar t) x) < C ^ 2 * (max q (G.flow.scalar t x)) ^ 3 ∧
          |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| < C * (max q (G.flow.scalar t x)) ^ 2) ∧
        (∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) a, ∀ y, q ≤ G.flow.scalar t y →
          (G.flow.metric t).inner y (gradientFun (G.flow.metric t) (G.flow.scalar t) y)
            (gradientFun (G.flow.metric t) (G.flow.scalar t) y) < C ^ 2 * G.flow.scalar t y ^ 3 ∧
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| < C * G.flow.scalar t y ^ 2) ∧
        (∃ x,
          C ^ 2 * (max q (G.flow.scalar b x)) ^ 3 ≤
            (G.flow.metric b).inner x (gradientFun (G.flow.metric b) (G.flow.scalar b) x)
              (gradientFun (G.flow.metric b) (G.flow.scalar b) x) ∨
          C * (max q (G.flow.scalar b x)) ^ 2 ≤ |derivWithin (fun t => G.flow.scalar t x) (Iic b) b|)) →
    ∃ (H : ℕ → RetainedCoreHistory.{v}) (_ : ∀ i, InitialIdentification P g (H i).toHistory)
      (parameters : ℕ → CutoffParameters)
      (records : ∀ i j, GeometricCutoffRecord (H i).toHistory j (parameters i))
      (finish : ℕ → ℝ)
      (G : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).IncomingSlab
        ((H i).time (Fin.last (H i).eventCount)) (finish i)) (a b : ℕ → ℝ)
      (hstart : ∀ i, (H i).time (Fin.last (H i).eventCount) < a i)
      (hfinish : ∀ i, b i < finish i) (τ : ℕ → ℝ) (hτ : ∀ i, τ i ∈ Ioc (a i) (b i)),
      let A := fun i => (G i).closedPrefix (τ i) ((hstart i).trans (hτ i).1)
        ((hτ i).2.trans_lt (hfinish i));
      ∃ x : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).Carrier,
        (∀ i, (G i).flow.metric ((H i).time (Fin.last (H i).eventCount)) =
          (H i).initialMetric (Fin.last (H i).eventCount)) ∧
        (∀ i, (H i).time (Fin.last (H i).eventCount) = (H i).horizon) ∧
        (∀ i, finish i ≤ B) ∧
        (∀ i, amin < τ i ∧ τ i ≤ B ∧ (H i).horizon < τ i) ∧
        (∀ i, (parameters i).modelRadius = Dbig) ∧
        (∀ i, m ≤ (parameters i).modelOrder) ∧
        (∀ i j boundary, ((records i j).static boundary).hasCanonicalWindow) ∧
        (∀ i j boundary, (records i j).delta boundary ≤ δ₀) ∧
        (∀ i j, ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          ∀ y : ((H i).stage j.castSucc).Carrier,
          q < ((H i).toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
        Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) ∧
        Tendsto (fun i => (A i).flow.scalar (τ i) (x i)) atTop atTop ∧
        (∀ i : ℕ, q + (i : ℝ) + 1 < (A i).flow.scalar (τ i) (x i) ∧
          ((∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i), v ≠ 0 ∧
            C * (A i).flow.scalar (τ i) (x i) * Real.sqrt ((A i).flow.scalar (τ i) (x i)) *
                Real.sqrt (((A i).flow.metric (τ i)).inner (x i) v v) =
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (τ i)) (x i) v)|) ∨
            |derivWithin (fun t => (A i).flow.scalar t (x i)) (Iic (τ i)) (τ i)| =
              C * (A i).flow.scalar (τ i) (x i) ^ 2) ∧
          (∀ t ∈ Ico (a i) (τ i), ∀ y, q ≤ (A i).flow.scalar t y →
            ((A i).flow.metric t).inner y
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y)
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y) <
                C ^ 2 * (A i).flow.scalar t y ^ 3 ∧
            (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar t) y v)| ≤
                C * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
                  Real.sqrt (((A i).flow.metric t).inner y v v)) ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| <
              C * (A i).flow.scalar t y ^ 2) ∧
          (∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (τ i), ∀ y,
            q ≤ (A i).flow.scalar t y →
            ((A i).flow.metric t).inner y
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y)
              (gradientFun ((A i).flow.metric t) ((A i).flow.scalar t) y) <
                C ^ 2 * (A i).flow.scalar t y ^ 3 ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| <
              C * (A i).flow.scalar t y ^ 2) ∧
          (∀ y, q ≤ (A i).flow.scalar (τ i) y →
            (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (τ i)) y v)| ≤
                C * (A i).flow.scalar (τ i) y * Real.sqrt ((A i).flow.scalar (τ i) y) *
                  Real.sqrt (((A i).flow.metric (τ i)).inner y v v)) ∧
            |derivWithin (fun v => (A i).flow.scalar v y) (Iic (τ i)) (τ i)| ≤
              C * (A i).flow.scalar (τ i) y ^ 2))) := by
  classical
  obtain ⟨amin, hamin, hfloor⟩ :=
    exists_pos_lt_scalar_derivative_contact_time_of_initialIdentification P g
  refine ⟨amin, hamin, ?_⟩
  intro C hC
  obtain ⟨q, hq, htime⟩ := hfloor C hC
  refine ⟨q, hq, ?_⟩
  intro hcounter
  have hchoice (i : ℕ) := hcounter (q + (i : ℝ) + 1)
    (by have hi := Nat.cast_nonneg (α := ℝ) i; linarith)
    (1 / ((i : ℝ) + 1)) (by positivity)
  choose H identification parameters records finish G a b hinit hhorizon hbounded hstart hab hfinish
    hmodelradius hmodelorder hwindows haccuracy hdelta hold hinitial hlow hpast hfail using hchoice
  have hcontact (i : ℕ) := (G i).exists_closedPrefix_first_scalar_derivative_contact
    (hstart i) (hab i) (hfinish i) hC hq
    (show q ≤ q + (i : ℝ) + 1 by have hi := Nat.cast_nonneg (α := ℝ) i; linarith)
    (hinitial i) (hlow i) (hpast i) (hfail i)
  choose τ hτ x hhigh hcontact hbefore hpast hat using hcontact
  refine ⟨H, identification, parameters, records, finish, G, a, b, hstart, hfinish, τ, hτ,
    x, hinit, hhorizon, hbounded, ?_, hmodelradius, hmodelorder, hwindows, hdelta, hold, ?_, ?_, ?_⟩
  · intro i
    have hregular : τ i ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (finish i) :=
      ⟨(hstart i).trans (hτ i).1, (hτ i).2.trans_lt (hfinish i)⟩
    have hqQ : q ≤ q + (i : ℝ) + 1 := by
      have hi := Nat.cast_nonneg (α := ℝ) i
      linarith
    have ht := htime (H i).toHistory (identification i) (fun j => (records i j).singular)
      (Fin.last (H i).eventCount) (finish i) (G i) (hinit i) (τ i) hregular (x i)
      (hqQ.trans (hhigh i).le) (hcontact i)
    exact ⟨ht, ((hτ i).2.trans (hfinish i).le).trans (hbounded i),
      by rw [← hhorizon i]; exact hregular.1⟩
  · exact squeeze_zero (fun i => (parameters i).modelAccuracy_pos.le) haccuracy
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have hQ : Tendsto (fun i : ℕ => q + (i : ℝ) + 1) atTop atTop := by
      have hnat := tendsto_atTop_add_const_right atTop (q + 1)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      convert hnat using 1
      ext i
      ring
    exact tendsto_atTop_mono (fun i => (hhigh i).le) hQ
  · exact fun i => ⟨hhigh i, hcontact i, hbefore i, hpast i, hat i⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
