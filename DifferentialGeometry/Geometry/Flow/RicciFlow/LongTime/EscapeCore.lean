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

theorem no_reentry_dyadic {X : ℝ → Type v} (T : ℝ) (hT : 0 < T)
    (x : ∀ t, T ≤ t → X t) (C0 C1 : ∀ t, Set (X t))
    (hband : ∀ t (ht : T ≤ t), x t ht ∈ C1 t → x t ht ∈ C0 t)
    (hdrift : ∀ r t (hr : T ≤ r) (ht : T ≤ t), r ≤ t → t ≤ 2 * r → x t ht ∈ C0 t → x r hr ∈ C1 r)
    (hstart : x T le_rfl ∉ C1 T) : ∀ t (ht : T ≤ t), x t ht ∉ C1 t := by
  intro t ht
  let R : ℝ → ℝ → Prop := fun r s => T ≤ r ∧ T ≤ s ∧ r ≤ s ∧ s ≤ 2 * r
  let C0' : Set ℝ := fun s => ∃ hs : T ≤ s, x s hs ∈ C0 s
  let C1' : Set ℝ := fun s => ∃ hs : T ≤ s, x s hs ∈ C1 s
  have hsub : C1' ⊆ C0' := by
    rintro s ⟨hs, hmem⟩
    exact ⟨hs, hband s hs hmem⟩
  have hstep : ∀ {a b}, R a b → b ∈ C0' → a ∈ C1' := by
    rintro a b ⟨ha, hb, hab, hba⟩ ⟨_, hmem⟩
    exact ⟨ha, hdrift a b ha hb hab hba hmem⟩
  have hx : T ∉ C1' := by
    rintro ⟨hT', hmem⟩
    have hp : hT' = le_rfl := Subsingleton.elim _ _
    exact hstart (by simpa [hp] using hmem)
  have hge : ∀ k : ℕ, T ≤ 2 ^ k * T := fun k =>
    le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
  have hdy : ∀ k : ℕ, Relation.ReflTransGen R T (2 ^ k * T) := by
    intro k
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R T T)
    | succ k ih =>
      refine ih.tail ⟨hge k, hge (k + 1), ?_, ?_⟩
      · rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k, hT]
      · rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k, hT]
  let k := dyadicIndex T t
  have hk := dyadicIndex_mem hT ht
  have hfinal : R (2 ^ k * T) t := by
    refine ⟨hge k, ht, hk.1, ?_⟩
    calc
      t ≤ dyadicTime T (k + 1) := hk.2.le
      _ = 2 * dyadicTime T k := dyadicTime_succ T k
      _ = 2 * (2 ^ k * T) := rfl
  have hpath : Relation.ReflTransGen R T t := (hdy k).tail hfinal
  have hbarrier := DifferentialGeometry.Analysis.not_mem_of_reflTransGen_barrier
    R C0' C1' hsub hstep hx hpath
  intro hmem
  exact hbarrier ⟨ht, hmem⟩

theorem thick_thin_false {α : Type*} (cr : α → ENNReal) (vol : α → ℝ → ENNReal) (w : ℝ) (y : α)
    (hk : ∃ r : ℝ, 0 < r ∧ cr y = ENNReal.ofReal r ∧ ENNReal.ofReal (w * r ^ 3) ≤ vol y r)
    (hn : ∀ r : ℝ, 0 < r → cr y = ENNReal.ofReal r → vol y r < ENNReal.ofReal (w * r ^ 3)) : False := by
  obtain ⟨r, hr, hcr, hv⟩ := hk
  exact absurd (hn r hr hcr) (not_lt.mpr hv)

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
