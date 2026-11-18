module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HEndInitial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeSmoothingPatch
public import DifferentialGeometry.Analysis.Order.DiscreteInvariant

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u v

theorem anchor_escape {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (S : LatePointSequence F) (H : FiniteVolumeHyperbolicModel.{u})
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id) (i : ℕ)
    (hT : 0 < (S.slices i).time) (θ : ℝ → ℝ) (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * (S.slices i).time) (2 ^ (j + 1) * (S.slices i).time) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (ρ : ℕ → ℝ) (hρpos : ∀ j, 0 < ρ j)
    (hE0 : ∀ j p, E j (0, p) = p)
    (hanchor : ∀ (h0 : 2 ^ 0 * (S.slices i).time ∈ Icc (2 ^ 0 * (S.slices i).time) (2 ^ (0 + 1) * (S.slices i).time)),
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ 0),
        HEq (f 0 _ h0 p) (sliceApprox S H Φ i p)) :
    sliceCast (S.slices i) (smoothedPhysicalMap H (S.slices i).time hT θ f E (S.slices i).time le_rfl H.basepoint) =
      S.point i := by
  have hj : dyadicIndex (S.slices i).time (S.slices i).time = 0 := by
    apply dyadicIndex_eq hT
    refine ⟨by simp [dyadicTime], ?_⟩
    simp only [dyadicTime]; norm_num; linarith
  have hbp : H.basepoint ∈ riemannianBallOf H.metric H.basepoint (4 * ρ 0) :=
    (by change riemannianEDistOf H.metric H.basepoint H.basepoint < ENNReal.ofReal (4 * ρ 0)
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr (by linarith [hρpos 0]))
  have gen : ∀ (j : ℕ), j = 0 → ∀ (hm : (S.slices i).time ∈ Icc (2 ^ j * (S.slices i).time)
      (2 ^ (j + 1) * (S.slices i).time)),
      sliceCast (S.slices i) (f j (S.slices i).time hm
        (E j (θ ((S.slices i).time / (2 ^ j * (S.slices i).time)), H.basepoint))) = S.point i := by
    intro j hj0 hm
    subst hj0
    have h1 : θ ((S.slices i).time / (2 ^ 0 * (S.slices i).time)) = 0 :=
      hθ0 _ (by simp [div_self hT.ne']; norm_num)
    rw [h1, hE0]
    have hcongr : ∀ (t t' : ℝ) (e : t = t') (h : t ∈ Icc (2 ^ 0 * (S.slices i).time)
        (2 ^ (0 + 1) * (S.slices i).time)) (h' : t' ∈ Icc (2 ^ 0 * (S.slices i).time)
        (2 ^ (0 + 1) * (S.slices i).time)), HEq (f 0 t h H.basepoint) (f 0 t' h' H.basepoint) := by
      intro t t' e h h'; subst e; rfl
    have hh := hanchor ⟨le_rfl, by norm_num; linarith⟩ H.basepoint hbp
    have h2 := (hcongr _ _ (by simp) hm ⟨le_rfl, by norm_num; linarith⟩).trans hh
    have h3 : HEq (sliceApprox S H Φ i H.basepoint) (Φ.partialDiffeomorph i H.basepoint) :=
      cast_heq _ _
    have h4 : Φ.partialDiffeomorph i H.basepoint = S.point i := Φ.basepoint_map i
    exact eq_of_heq ((cast_heq _ _).trans ((h2.trans h3).trans (heq_of_eq h4)))
  exact gen _ hj _

end DifferentialGeometry.RicciFlow.LongTime
