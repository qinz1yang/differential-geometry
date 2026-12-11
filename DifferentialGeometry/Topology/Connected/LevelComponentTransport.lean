module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.Manifold.Background

public section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem image_connectedComponentIn_superlevel_inter_level
    {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {h : M → ℝ} {e : M → X × ℝ} (he : Topology.IsEmbedding e)
    (hheight : ∀ x, (e x).2 = h x) {a b : ℝ} (hab : a ≤ b) {p : M}
    (hcomp : ∀ t ∈ Icc a b,
      connectedComponentIn {x | a ≤ h x} p ∩ {x | t ≤ h x} =
        connectedComponentIn {x | t ≤ h x} p)
    {Φ : ℝ → X → X}
    (hcont : ∀ x, h x = a → ContinuousOn (fun t => Φ t (e x).1) (Icc a b))
    (hΦa : EqOn (Φ a) id ((fun x => (e x).1) '' {x | h x = a}))
    (hlevel : ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) '' {x | h x = a}) =
        (fun x => (e x).1) '' {x | h x = t}) :
    ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) ''
        (connectedComponentIn {x | a ≤ h x} p ∩ {x | h x = a})) =
      (fun x => (e x).1) ''
        (connectedComponentIn {x | t ≤ h x} p ∩ {x | h x = t}) := by
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpath (x : M) (hx : h x = a) :
      ∃ γ : Icc a b → M, Continuous γ ∧
        (∀ t, e (γ t) = (Φ t.val (e x).1, t.val)) ∧
        γ ⟨a, le_rfl, hab⟩ = x := by
    have hrange (t : Icc a b) : (Φ t.val (e x).1, t.val) ∈ range e := by
      have hm : Φ t.val (e x).1 ∈ (fun x => (e x).1) '' {x | h x = t.val} := by
        rw [← hlevel t.val t.property]
        exact ⟨(e x).1, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyeq⟩ := hm
      exact ⟨y, Prod.ext hyeq (by rw [hheight, hy])⟩
    let γ : Icc a b → M := fun t => he.toHomeomorph.symm
      ⟨(Φ t.val (e x).1, t.val), hrange t⟩
    have heq (t : Icc a b) : e (γ t) = (Φ t.val (e x).1, t.val) :=
      congrArg Subtype.val (he.toHomeomorph.apply_symm_apply
        ⟨(Φ t.val (e x).1, t.val), hrange t⟩)
    refine ⟨γ, he.toHomeomorph.symm.continuous.comp
      (((continuousOn_iff_continuous_domRestrict.mp (hcont x hx)).prodMk
        continuous_subtype_val).subtype_mk _), heq, ?_⟩
    apply he.injective
    rw [heq]
    exact Prod.ext (hΦa ⟨x, hx, rfl⟩) ((hheight x).trans hx).symm
  have hpathmem (x : M) (hx : h x = a) (t : Icc a b) :
      ∃ y ∈ connectedComponentIn {x | a ≤ h x} x,
        e y = (Φ t.val (e x).1, t.val) := by
    obtain ⟨γ, hγ, heq, hγa⟩ := hpath x hx
    refine ⟨γ t, ?_, heq t⟩
    apply (isPreconnected_range hγ).subset_connectedComponentIn
      (show x ∈ range γ from ⟨⟨a, le_rfl, hab⟩, hγa⟩)
    · rintro _ ⟨u, rfl⟩
      change a ≤ h (γ u)
      rw [← hheight (γ u), heq]
      exact u.property.1
    · exact mem_range_self t
  intro t ht
  have hnested := hcomp t ht
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, ⟨hxC, hxlevel⟩, rfl⟩, rfl⟩
    obtain ⟨y, hyC, hyeq⟩ := hpathmem x hxlevel ⟨t, ht⟩
    have hylevel : h y = t := (hheight y).symm.trans (congrArg Prod.snd hyeq)
    refine ⟨y, ⟨?_, hylevel⟩, congrArg Prod.fst hyeq⟩
    rw [← hnested]
    refine ⟨?_, hylevel.ge⟩
    rw [connectedComponentIn_eq hxC]
    exact hyC
  · rintro _ ⟨y, ⟨hyC, hylevel⟩, rfl⟩
    have hylevel' : (e y).2 = t := (hheight y).trans hylevel
    have hymem : (e y).1 ∈ (fun x => (e x).1) '' {x | h x = t} := ⟨y, hylevel, rfl⟩
    rw [← hlevel t ht] at hymem
    obtain ⟨_, ⟨x, hxlevel, rfl⟩, hxy⟩ := hymem
    obtain ⟨z, hzC, hzeq⟩ := hpathmem x hxlevel ⟨t, ht⟩
    have hzy : z = y := he.injective (hzeq.trans (Prod.ext hxy hylevel'.symm))
    subst z
    refine ⟨(e x).1, ⟨x, ⟨?_, hxlevel⟩, rfl⟩, hxy⟩
    have hyCa : y ∈ connectedComponentIn {x | a ≤ h x} p :=
      connectedComponentIn_mono p (fun z hz => ht.1.trans (show t ≤ h z from hz)) hyC
    rw [connectedComponentIn_eq hyCa, ← connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hxlevel.ge


open DifferentialGeometry.Topology.Manifold.Background DifferentialGeometry.Geometry.Curvature in
theorem exists_level_point_between {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ a b c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : M} (hy₁ : y₁ ∈ riemannianBallOf g p ρ) (hy₂ : y₂ ∈ riemannianBallOf g p ρ)
    (h₁ : metricScalarAt g y₁ ≤ a) (h₂ : b ≤ metricScalarAt g y₂) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∃ z ∈ riemannianBallOf g p ρ, metricScalarAt g z = c ∧ z ∈ connectedComponent p := by
  have hSigma_keep : SigmaCompactSpace M := ‹SigmaCompactSpace M›
  have hpc := isPathConnected_riemannianBallOf (I := ThreeModel) g p hρ
  have hpre := hpc.isConnected.isPreconnected
  have hpm : p ∈ riemannianBallOf g p ρ := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  obtain ⟨z, hz, hzc⟩ := hpre.intermediate_value hy₁ hy₂ hcont.continuousOn
    ⟨(h₁.trans hac), (hcb.trans h₂)⟩
  exact ⟨z, hz, hzc, hpre.subset_connectedComponent hpm hz⟩

end DifferentialGeometry.Topology
