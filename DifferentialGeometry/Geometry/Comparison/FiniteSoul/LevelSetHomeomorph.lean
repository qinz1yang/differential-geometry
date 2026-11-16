module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.ClosedBall.UnitDisk
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Surface.Recognition.CircleOpenMap
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.FiniteSoul

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface
open DifferentialGeometry.Geometry.FiniteSoul

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Kernels

variable {X : Type*} [TopologicalSpace X]

theorem exists_disk_of_homeomorph_recognition {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (hY : ∀ D' : Set Y, IsCompact D' → (interior D').Nonempty → ∀ c' : Circle → Y,
      Continuous c' → Injective c' → frontier D' = range c' →
        ∃ e : Disk 2 → Y, IsClosedEmbedding e ∧ range e = D' ∧ e '' diskSphere 2 = range c')
    {D : Set X} (hD : IsCompact D) (hint : (interior D).Nonempty) {c : Circle → X}
    (hc : Continuous c) (hinj : Injective c) (hfr : frontier D = range c) :
    ∃ e : Disk 2 → X, IsClosedEmbedding e ∧ range e = D ∧ e '' diskSphere 2 = range c := by
  obtain ⟨e', he', hr', hb'⟩ := hY (φ '' D) (hD.image φ.continuous)
    (by rw [← φ.image_interior]; exact hint.image φ) (φ ∘ c) (φ.continuous.comp hc)
    (φ.injective.comp hinj) (by rw [← φ.image_frontier, hfr, range_comp])
  refine ⟨φ.symm ∘ e', φ.symm.isClosedEmbedding.comp he', ?_, ?_⟩
  · rw [range_comp, hr']
    exact φ.toEquiv.symm_image_image D
  · rw [image_comp, hb', range_comp]
    exact φ.toEquiv.symm_image_image (range c)

theorem exists_homeomorph_level_of_hittingTime {Φ : ℝ → X → X}
    (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ} (hη : Continuous η) {U : Set X}
    (hU : IsOpen U) {κ a b : ℝ} (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    (hcont : ContinuousOn (fun p : X × ℝ => Flow.FlowBand.hittingTime Φ η p.1 p.2) ((η ⁻¹' Icc a b) ×ˢ Icc a b))
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) :
    ∃ h : {x : X // η x = s} ≃ₜ {x : X // η x = s'},
      ∀ x, (h x : X) = Φ (Flow.FlowBand.hittingTime Φ η x s') x := by
  have hmap : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b → ∀ x : {x : X // η x = t},
      η (Φ (Flow.FlowBand.hittingTime Φ η x t') x) = t' := fun ht ht' x =>
    (hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate (by rw [x.2]; exact ht) ht').1
  have hcont' : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b →
      Continuous (fun x : {x : X // η x = t} => Φ (Flow.FlowBand.hittingTime Φ η x t') x) := by
    intro t t' ht ht'
    have h1 : Continuous (fun x : {x : X // η x = t} => Flow.FlowBand.hittingTime Φ η x t') :=
      hcont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x => ⟨by change η x ∈ Icc a b; rw [x.2]; exact ht, ht'⟩
    exact hΦ.comp (h1.prodMk continuous_subtype_val)
  have hinv : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b → ∀ x : {x : X // η x = t},
      Φ (Flow.FlowBand.hittingTime Φ η (Φ (Flow.FlowBand.hittingTime Φ η x t') x) t) (Φ (Flow.FlowBand.hittingTime Φ η x t') x) = x := by
    intro t t' ht ht' x
    have h := hittingTime_flow_hittingTime hΦ hΦ0 hΦadd hη hU hκ hbandU hrate
      (by rw [x.2]; exact ht) ht'
    rw [x.2] at h
    rw [h, flow_neg_apply_flow hΦ0 hΦadd]
  refine ⟨{ toFun := fun x => ⟨Φ (Flow.FlowBand.hittingTime Φ η x s') x, hmap hs hs' x⟩
            invFun := fun y => ⟨Φ (Flow.FlowBand.hittingTime Φ η y s) y, hmap hs' hs y⟩
            left_inv := fun x => Subtype.ext (hinv hs hs' x)
            right_inv := fun y => Subtype.ext (hinv hs' hs y)
            continuous_toFun := (hcont' hs hs').subtype_mk _
            continuous_invFun := (hcont' hs' hs).subtype_mk _ }, fun x => rfl⟩

end Kernels

end DifferentialGeometry.Geometry.FiniteSoul
