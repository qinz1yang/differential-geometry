module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs

public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothConnectedSum

universe u v w uE uH

section LocalMapsContent

variable {M : ClosedOrientedManifold.{u} 3} {N : ClosedOrientedManifold.{v} 3}
  {c : OrientedBallChart M} {d : OrientedBallChart N} {a : BoundaryAttachment}
  (s : SmoothConnectedSum c d a)
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {P : Type w} [TopologicalSpace P] [ChartedSpace H P]

theorem isLocalDiffeomorphOn_of_comp
    (F : s.toConnectedClosedOrientedManifold.Carrier → P)
    (U : Set s.toConnectedClosedOrientedManifold.Carrier)
    (hleft : ∀ x, ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt (𝓡 3) J ∞
        (F ∘ ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1) x)
    (hright : ∀ x, ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt (𝓡 3) J ∞
        (F ∘ ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1) x)
    (hcollar : ∀ x, ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) J ∞
        (F ∘ ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1) x) :
    IsLocalDiffeomorphOn (𝓡 3) J ∞ F U := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) s.toConnectedClosedOrientedManifold.Carrier :=
    s.charts
  intro x
  rcases ConnectedSumQuotient.interior_collar_cover c.toBallChart d.toBallChart a.1 x.val with
    ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
  · have hmem : ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1 y ∈ U :=
      hy.symm ▸ x.property
    rw [← hy]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hleft y hmem)
      (s.interiorLeft_localDiffeomorph y)
  · have hmem : ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1 y ∈ U :=
      hy.symm ▸ x.property
    rw [← hy]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hright y hmem)
      (s.interiorRight_localDiffeomorph y)
  · have hmem : ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 y ∈ U :=
      hy.symm ▸ x.property
    rw [← hy]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hcollar y hmem)
      (s.collar_localDiffeomorph y)

theorem isLocalDiffeomorph_restrict_of_comp
    (F : s.toConnectedClosedOrientedManifold.Carrier → P)
    (U : TopologicalSpace.Opens s.toConnectedClosedOrientedManifold.Carrier)
    (hleft : ∀ x, ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt (𝓡 3) J ∞
        (F ∘ ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1) x)
    (hright : ∀ x, ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt (𝓡 3) J ∞
        (F ∘ ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1) x)
    (hcollar : ∀ x, ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 x ∈ U →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) J ∞
        (F ∘ ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1) x) :
    IsLocalDiffeomorph (𝓡 3) J ∞ (fun x : U => F x) :=
  DifferentialGeometry.isLocalDiffeomorph_restrict_open U
    (s.isLocalDiffeomorphOn_of_comp F U hleft hright hcollar)

end LocalMapsContent

section InteriorCompositionContent

variable {M : ClosedOrientedManifold.{u} 3} {N : ClosedOrientedManifold.{v} 3}
  {c : OrientedBallChart M} {d : OrientedBallChart N} {a : BoundaryAttachment}
  (s : SmoothConnectedSum c d a)
  {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]

theorem isLocalDiffeomorphAt_inr_comp
    (f : P → d.Punctured) (x : P)
    (hf : IsLocalDiffeomorphAt I (𝓡 3) ∞ (fun y => (f y).val) x)
    (hx : (f x).val ∈ d.interior) :
    let _ := s.charts
    IsLocalDiffeomorphAt I (𝓡 3) ∞ (ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.val.toHomeomorph ∘ f) x := by
  classical
  let _ := s.charts
  let g : P → d.interior := fun y => if hy : (f y).val ∈ d.interior then ⟨(f y).val, hy⟩ else ⟨(f x).val, hx⟩
  have hnb := hf.contMDiffAt.continuousAt.preimage_mem_nhds (d.interior.isOpen.mem_nhds hx)
  have hg : (fun y => (g y).val) =ᶠ[𝓝 x] (fun y => (f y).val) := by
    filter_upwards [hnb] with y hy
    rw [show g y = ⟨(f y).val, hy⟩ from dite_eq_left hy]
  have hgl : IsLocalDiffeomorphAt I (𝓡 3) ∞ g x :=
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict (fun y => (g y).property)
      (DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq hg hf)
  have hcomp := hgl.comp (K := 𝓡 3) (P := s.toConnectedClosedOrientedManifold.Carrier)
    (s.interiorRight_localDiffeomorph (g x))
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ hcomp
  filter_upwards [hnb] with y hy
  change ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.val.toHomeomorph (f y) =
    ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.val (g y)
  rw [show g y = ⟨(f y).val, hy⟩ from dite_eq_left hy]
  rfl

theorem isLocalDiffeomorphAt_inl_comp
    (f : P → c.Punctured) (x : P)
    (hf : IsLocalDiffeomorphAt I (𝓡 3) ∞ (fun y => (f y).val) x)
    (hx : (f x).val ∈ c.interior) :
    let _ := s.charts
    IsLocalDiffeomorphAt I (𝓡 3) ∞ (ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.val.toHomeomorph ∘ f) x := by
  classical
  let _ := s.charts
  let g : P → c.interior := fun y => if hy : (f y).val ∈ c.interior then ⟨(f y).val, hy⟩ else ⟨(f x).val, hx⟩
  have hnb := hf.contMDiffAt.continuousAt.preimage_mem_nhds (c.interior.isOpen.mem_nhds hx)
  have hg : (fun y => (g y).val) =ᶠ[𝓝 x] (fun y => (f y).val) := by
    filter_upwards [hnb] with y hy
    rw [show g y = ⟨(f y).val, hy⟩ from dite_eq_left hy]
  have hgl : IsLocalDiffeomorphAt I (𝓡 3) ∞ g x :=
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict (fun y => (g y).property)
      (DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq hg hf)
  have hcomp := hgl.comp (K := 𝓡 3) (P := s.toConnectedClosedOrientedManifold.Carrier)
    (s.interiorLeft_localDiffeomorph (g x))
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ hcomp
  filter_upwards [hnb] with y hy
  change ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.val.toHomeomorph (f y) =
    ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.val (g y)
  rw [show g y = ⟨(f y).val, hy⟩ from dite_eq_left hy]
  rfl

end InteriorCompositionContent

end DifferentialGeometry.Topology.SmoothConnectedSum
