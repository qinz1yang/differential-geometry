module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

omit [SigmaCompactSpace N] in
theorem jet_eq_on_overlap
    {h₁ h₂ : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M} {K : Set N}
    {l a s b : ℝ} (hla : l ≤ a) (hsb : s ≤ b)
    {order : ℕ} {eps : ℝ}
    (C₁ : MetricComparisonOn h₁ g F K (Icc l s) order eps)
    (C₂ : MetricComparisonOn h₂ g F K (Icc a b) order eps)
    (heq : EqOn h₁ h₂ (Icc a s)) :
    ∀ q t, t ∈ Ioo a s → ∀ y ∈ K, ∀ v,
      C₁.jet q t y v = C₂.jet q t y v := by
  intro q
  induction q with
  | zero =>
    intro t ht y hy v
    rw [C₁.jet_zero, C₂.jet_zero, C₁.pullback_eq t y hy,
      C₂.pullback_eq t y hy, heq ⟨ht.1.le, ht.2.le⟩]
  | succ q ih =>
    intro t ht y hy v
    rw [C₁.jet_succ q t ⟨hla.trans ht.1.le, ht.2.le⟩ y hy,
      C₂.jet_succ q t ⟨ht.1.le, ht.2.le.trans hsb⟩ y hy,
      derivWithin_of_mem_nhds (Icc_mem_nhds (hla.trans_lt ht.1) ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hsb))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact ih r hr y hy v

omit [SigmaCompactSpace N] in
theorem glue
    {h₁ h₂ : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M} {K : Set N}
    {l a c s b : ℝ} (hla : l ≤ a) (hac : a < c) (hcs : c < s) (hsb : s ≤ b)
    {order : ℕ} {eps : ℝ}
    (C₁ : MetricComparisonOn h₁ g F K (Icc l s) order eps)
    (C₂ : MetricComparisonOn h₂ g F K (Icc a b) order eps)
    (heq : EqOn h₁ h₂ (Icc a s)) :
    Nonempty (MetricComparisonOn (fun t => if t ≤ c then h₁ t else h₂ t)
      g F K (Icc l b) order eps) := by
  classical
  let jet (q : ℕ) (t : ℝ) := if t ≤ c then C₁.jet q t else C₂.jet q t
  refine ⟨{
    pullback := fun t => if t ≤ c then C₁.pullback t else C₂.pullback t
    pullback_eq := ?_
    jet := jet
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }⟩
  · intro t y hy v
    split_ifs <;> [exact C₁.pullback_eq t y hy v; exact C₂.pullback_eq t y hy v]
  · intro t y v
    dsimp [jet]
    split_ifs <;> [exact C₁.jet_zero t y v; exact C₂.jet_zero t y v]
  · intro q t ht y hy v
    by_cases htc : t ≤ c
    · have hnear : (fun r => jet q r y v) =ᶠ[𝓝 t] (fun r => C₁.jet q r y v) := by
        filter_upwards [Iio_mem_nhds (htc.trans_lt hcs)] with r hr
        dsimp [jet]
        split_ifs with hrc
        · rfl
        · exact (MetricComparisonOn.jet_eq_on_overlap hla hsb C₁ C₂ heq
            q r ⟨hac.trans (lt_of_not_ge hrc), hr⟩ y hy v).symm
      have hsets : Icc l b =ᶠ[𝓝 t] Icc l s := by
        filter_upwards [Iio_mem_nhds (htc.trans_lt hcs)] with r hr
        exact ⟨fun h => ⟨h.1, hr.le⟩, fun h => ⟨h.1, hr.le.trans hsb⟩⟩
      dsimp [jet]
      rw [ite_eq_left htc, hnear.derivWithin_eq_of_nhds, derivWithin_congr_set hsets]
      exact C₁.jet_succ q t ⟨ht.1, htc.trans hcs.le⟩ y hy v
    · have hct : c < t := lt_of_not_ge htc
      have hnear : (fun r => jet q r y v) =ᶠ[𝓝 t] (fun r => C₂.jet q r y v) := by
        filter_upwards [Ioi_mem_nhds hct] with r hr
        dsimp [jet]
        rw [ite_eq_right (not_le.mpr hr)]
      have hsets : Icc l b =ᶠ[𝓝 t] Icc a b := by
        filter_upwards [Ioi_mem_nhds (hac.trans hct)] with r hr
        exact ⟨fun h => ⟨hr.le, h.2⟩, fun h => ⟨hla.trans h.1, h.2⟩⟩
      dsimp [jet]
      rw [ite_eq_right htc, hnear.derivWithin_eq_of_nhds, derivWithin_congr_set hsets]
      exact C₂.jet_succ q t ⟨(hac.trans hct).le, ht.2⟩ y hy v
  · intro t ht y hy v
    split_ifs with htc
    · exact C₁.equivalence t ⟨ht.1, htc.trans hcs.le⟩ y hy v
    · exact C₂.equivalence t ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩ y hy v
  · intro p q hpq t ht y hy
    dsimp [jet]
    split_ifs with htc
    · exact C₁.close p q hpq t ⟨ht.1, htc.trans hcs.le⟩ y hy
    · exact C₂.close p q hpq t ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩ y hy

omit [SigmaCompactSpace N] in
theorem congr_reference
    {h h' : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M}
    {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps)
    (heq : EqOn h' h times) :
    Nonempty (MetricComparisonOn h' g F U times order eps) := by
  let jet : ℕ → ℝ → TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) ∞ 2 := fun b s =>
    match b with
    | 0 => C.pullback s - metricTensorField (h' s)
    | b + 1 => C.jet (b + 1) s
  have hj : ∀ b s, s ∈ times → jet b s = C.jet b s := by
    intro b s hs
    cases b with
    | zero =>
      apply DFunLike.ext
      intro y
      apply DFunLike.ext
      intro v
      change C.pullback s y v - metricTensorField (h' s) y v = C.jet 0 s y v
      rw [metricTensorField_apply, heq hs, C.jet_zero]
    | succ b => rfl
  refine ⟨{ pullback := C.pullback
            pullback_eq := C.pullback_eq
            jet := jet
            jet_zero := ?_
            jet_succ := ?_
            equivalence := ?_
            close := ?_ }⟩
  · intro s y v
    change C.pullback s y v - metricTensorField (h' s) y v = _
    rw [metricTensorField_apply]
  · intro b s hs y hy v
    rw [hj (b + 1) s hs, C.jet_succ b s hs y hy v]
    exact derivWithin_congr (fun a ha => by rw [hj b a ha]) (by rw [hj b s hs])
  · intro s hs y hy v
    rw [heq hs]
    exact C.equivalence s hs y hy v
  · intro a b hab s hs y hy
    rw [hj b s hs, heq hs]
    exact C.close a b hab s hs y hy

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn
