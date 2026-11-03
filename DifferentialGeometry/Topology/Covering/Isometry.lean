module

public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.MetricSpace.CoveringLipschitz
public import DifferentialGeometry.Topology.MetricSpace.LocalLipschitzComposition
public import DifferentialGeometry.Topology.MetricSpace.Lipschitz

@[expose] public section

open Set Function
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry

theorem LipschitzWith.of_locallyLipschitzOnWith_of_isometry_through
    {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (hthrough : ∀ x y : X, x ≠ y → ∃ c : ℝ → X, Isometry c ∧ c 0 = x ∧ c (dist x y) = y)
    {f : X → Y} {L : ℝ≥0}
    (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U) :
    LipschitzWith L f := by
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨c, hc, hc0, hc1⟩ := hthrough x y hxy
  have hcomp := DifferentialGeometry.Topology.lipschitzOnWith_comp_of_locally_lipschitzOn
    (a := 0) (b := dist x y) hc.lipschitzWith.lipschitzOnWith
    (fun z _ => hf z)
  have hbound := hcomp (show (0 : ℝ) ∈ Set.Icc 0 (dist x y) from ⟨le_rfl, dist_nonneg⟩)
    (show dist x y ∈ Set.Icc 0 (dist x y) from ⟨dist_nonneg, le_rfl⟩)
  simpa only [Function.comp_apply, ← hc.edist_eq, hc0, hc1, mul_one] using hbound

namespace IsCoveringMap

theorem exists_isometryEquiv_eq_lift
    {X Y A B : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hthroughX : ∀ x y : X, x ≠ y → ∃ c : ℝ → X, Isometry c ∧ c 0 = x ∧ c (dist x y) = y)
    (hthroughY : ∀ x y : Y, x ≠ y → ∃ c : ℝ → Y, Isometry c ∧ c 0 = x ∧ c (dist x y) = y)
    (q : X → A) (p : Y → B) (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (hqball : ∀ x r, 0 < r → q '' Metric.ball x r = Metric.eball (q x) (ENNReal.ofReal r))
    (hpball : ∀ y r, 0 < r → p '' Metric.ball y r = Metric.eball (p y) (ENNReal.ofReal r))
    (a : A ≃ᵢ B) (f : C(X, Y)) (hcomm : ∀ x, p (f x) = a (q x)) :
    ∃ e : X ≃ᵢ Y, ∀ x, e x = f x := by
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  let b : C(Y, A) := (a.symm : C(B, A)).comp ⟨p, hp.continuous⟩
  have hb : q x₀ = b (f x₀) := by
    change q x₀ = a.symm (p (f x₀))
    rw [hcomm, a.symm_apply_apply]
  obtain ⟨g, ⟨hg0, hgproj⟩, _⟩ := hq.existsUnique_continuousMap_lifts b (f x₀) x₀ hb
  have hgpoint (y : Y) : q (g y) = a.symm (p y) := congrFun hgproj y
  have hleft : Function.LeftInverse g f := by
    have hgf : (g : Y → X) ∘ f = id := hq.eq_of_comp_eq
      (g.continuous.comp f.continuous) continuous_id
      (by
        funext x
        change q (g (f x)) = q x
        rw [hgpoint, hcomm, a.symm_apply_apply]) x₀ hg0
    exact fun x => congrFun hgf x
  have hright : Function.RightInverse g f := by
    have hfg : (f : X → Y) ∘ g = id := hp.eq_of_comp_eq
      (f.continuous.comp g.continuous) continuous_id
      (by
        funext y
        change p (f (g y)) = p y
        rw [hcomm, hgpoint, a.apply_symm_apply]) (f x₀)
      (by change f (g (f x₀)) = f x₀; rw [hg0])
    exact fun y => congrFun hfg y
  have hqLip : LipschitzWith 1 q := DifferentialGeometry.lipschitzWith_one_of_image_ball q hqball
  have hpLip : LipschitzWith 1 p := DifferentialGeometry.lipschitzWith_one_of_image_ball p hpball
  have hqnhds : ∀ x, ∃ V ∈ 𝓝 x, ∀ u ∈ V, ∀ v ∈ V,
      edist u v ≤ edist (q u) (q v) :=
    Metric.exists_nhds_edist_le_of_image_ball hq.isLocalHomeomorph.isLocallyInjective hqball
  have hpnhds : ∀ y, ∃ V ∈ 𝓝 y, ∀ u ∈ V, ∀ v ∈ V,
      edist u v ≤ edist (p u) (p v) :=
    Metric.exists_nhds_edist_le_of_image_ball hp.isLocalHomeomorph.isLocallyInjective hpball
  have hcompf : LipschitzWith 1 (p ∘ f) := by
    have heq : p ∘ f = a ∘ q := funext hcomm
    rw [heq]
    simpa only [one_mul] using a.isometry.lipschitzWith.comp hqLip
  have hcompg : LipschitzWith 1 (q ∘ g) := by
    have heq : q ∘ g = a.symm ∘ p := funext hgpoint
    rw [heq]
    simpa only [one_mul] using a.symm.isometry.lipschitzWith.comp hpLip
  have hfloc : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith 1 f U :=
    fun x => Metric.exists_lipschitzOnWith_nhds_of_comp f.continuous hpnhds hcompf x
  have hgloc : ∀ y, ∃ U ∈ 𝓝 y, LipschitzOnWith 1 g U :=
    fun y => Metric.exists_lipschitzOnWith_nhds_of_comp g.continuous hqnhds hcompg y
  have hfLip : LipschitzWith 1 f :=
    LipschitzWith.of_locallyLipschitzOnWith_of_isometry_through hthroughX hfloc
  have hgLip : LipschitzWith 1 g :=
    LipschitzWith.of_locallyLipschitzOnWith_of_isometry_through hthroughY hgloc
  have hiso : Isometry f := by
    intro x y
    apply le_antisymm
    · simpa only [ENNReal.coe_one, one_mul] using hfLip x y
    · simpa only [hleft x, hleft y, ENNReal.coe_one, one_mul] using hgLip (f x) (f y)
  let e : X ≃ᵢ Y :=
    { toEquiv := Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
      isometry_toFun := hiso }
  exact ⟨e, fun _ => rfl⟩

end IsCoveringMap
end DifferentialGeometry
