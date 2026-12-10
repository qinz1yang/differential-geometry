module

public import DifferentialGeometry.Geometry.Collapse.ZeroModel.KleinZeroModel
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.PuncturedRP3ZeroModel
public import DifferentialGeometry.Topology.VectorBundle.SphereBundleEnds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle

universe u uB uF uV uN uS

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

section Twisted

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem exists_puncturedRP3_embedding_sphere_of_antipodal_unit_map
    (hd : finrank ℝ (E2 × F) = 2 + 1)
    (ν : S2 → TotalSpace F V) (hν : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ x, ‖(ν x).2‖ = 1) (hνinj : Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z)
    (hνneg : ∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) :
    letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    ∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → projectiveThreeSpaceLift.{u}.Carrier),
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {x | x ∉ c.chart '' Metric.ball (0 : E3) 1} ∧
      (∀ z, f z ∈ c.chart '' Metric.sphere (0 : E3) 1 ↔ ‖z.val.2‖ = 1) ∧
      ∃ j : S2 ≃ₜ (c.chart '' Metric.sphere (0 : E3) 1 : Set projectiveThreeSpaceLift.{u}.Carrier),
        ∀ x, (j x).val = f ⟨ν x, (hνS x).le⟩ := by
  let csNorm_LFR54ROW := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  obtain ⟨c, f, hf, hrange, hbd⟩ :=
    ZeroModel.VectorBundle.exists_puncturedRP3_embedding_boundary_of_antipodal_unit_map.{u} hd ν hν hνS hνinj hνsurj
      hνneg hνloc
  refine ⟨c, f, hf, hrange, hbd, ?_⟩
  let g : S2 → (c.chart '' Metric.sphere (0 : E3) 1 : Set projectiveThreeSpaceLift.{u}.Carrier) :=
    fun x => ⟨f ⟨ν x, (hνS x).le⟩, (hbd ⟨ν x, (hνS x).le⟩).mpr (hνS x)⟩
  have hg : Continuous g :=
    (hf.contMDiff.continuous.comp (hν.continuous.subtype_mk _)).subtype_mk _
  have hginj : Injective g := by
    intro x y hxy
    have h := hf.isEmbedding.injective (congrArg Subtype.val hxy)
    exact hνinj (congrArg Subtype.val h)
  have hgsurj : Surjective g := by
    rintro ⟨y, hy⟩
    have hyr : y ∈ range f := by
      rw [hrange]
      rintro ⟨w, hw, hwy⟩
      obtain ⟨w', hw', hw'y⟩ := hy
      have hw'2 : w' ∈ c.chart.source := c.closedBall_subset_source (by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_sphere] at hw'
        linarith)
      have hw2 : w ∈ c.chart.source := c.closedBall_subset_source (by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_ball] at hw
        linarith)
      have := c.chart.toPartialEquiv.injOn hw'2 hw2 (hw'y.trans hwy.symm)
      rw [this, Metric.mem_sphere] at hw'
      rw [Metric.mem_ball] at hw
      linarith
    obtain ⟨z, rfl⟩ := hyr
    have hz : ‖z.val.2‖ = 1 := (hbd z).mp hy
    obtain ⟨x, hx⟩ := hνsurj z.val hz
    refine ⟨x, Subtype.ext ?_⟩
    change f ⟨ν x, _⟩ = f z
    congr 1
    exact Subtype.ext hx
  exact ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩), fun x => rfl⟩

theorem exists_mobiusBundleSet_diffeomorph_torus_of_klein_unit_map
    (hd : finrank ℝ (E2 × F) = 2 + 1)
    (ν : T2 → TotalSpace F V) (hν : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ p, ‖(ν p).2‖ = 1) (hνinj : Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z)
    (hνneg : ∀ x y : AddCircle (1 : ℝ),
      ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj)) :
    letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    Nonempty (ManifoldOrientation (𝓡∂ 3) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} 3) ∧
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {z : TotalSpace F V // ‖z.2‖ ≤ 1} DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} ∞,
      (∀ z, ‖z.val.2‖ = 1 ↔ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction (Φ z).val = 0) ∧
      ∃ j : T2 ≃ₜ {y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} // DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction y.val = 0},
        ∀ p, (j p).val = Φ ⟨ν p, (hνS p).le⟩ := by
  let csNorm_LFR54ROW := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  obtain ⟨Φ, hΦ⟩ :=
    ZeroModel.VectorBundle.exists_mobiusBundleSet_diffeomorph_boundary_of_klein_unit_map.{u} hd ν hν hνS hνinj hνsurj
      hνneg hνloc
  refine ⟨⟨DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleCarrier.{u}.orientation⟩, Φ, hΦ, ?_⟩
  let g : T2 → {y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} // DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction y.val = 0} :=
    fun p => ⟨Φ ⟨ν p, (hνS p).le⟩, (hΦ ⟨ν p, (hνS p).le⟩).mp (hνS p)⟩
  have hg : Continuous g :=
    (Φ.continuous.comp (hν.continuous.subtype_mk _)).subtype_mk _
  have hginj : Injective g := by
    intro p q hpq
    have h := Φ.injective (congrArg Subtype.val hpq)
    exact hνinj (congrArg Subtype.val h)
  have hgsurj : Surjective g := by
    rintro ⟨y, hy⟩
    have hz : ‖(Φ.symm y).val.2‖ = 1 := by
      rw [hΦ, Diffeomorph.apply_symm_apply]
      exact hy
    obtain ⟨p, hp⟩ := hνsurj (Φ.symm y).val hz
    refine ⟨p, Subtype.ext ?_⟩
    change Φ ⟨ν p, _⟩ = y
    have : (⟨ν p, (hνS p).le⟩ : {z : TotalSpace F V // ‖z.2‖ ≤ 1}) = Φ.symm y := Subtype.ext hp
    rw [this, Diffeomorph.apply_symm_apply]
  exact ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩), fun p => rfl⟩

end Twisted


theorem twisted_core_identifications_and_ends :
    (∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {B : Type uB} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
      [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
      (hd : finrank ℝ (E2 × F) = 2 + 1) (ν : S2 → TotalSpace F V),
      ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν → ∀ (hνS : ∀ x, ‖(ν x).2‖ = 1), Injective ν →
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) →
      (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) →
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj) →
      letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
      ∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
        (f : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → projectiveThreeSpaceLift.{u}.Carrier),
        IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
        range f = {x | x ∉ c.chart '' Metric.ball (0 : E3) 1} ∧
        (∀ z, f z ∈ c.chart '' Metric.sphere (0 : E3) 1 ↔ ‖z.val.2‖ = 1) ∧
        ∃ j : S2 ≃ₜ (c.chart '' Metric.sphere (0 : E3) 1 : Set projectiveThreeSpaceLift.{u}.Carrier),
          ∀ x, (j x).val = f ⟨ν x, (hνS x).le⟩) ∧
    (∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {B : Type uB} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
      [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
      (hd : finrank ℝ (E2 × F) = 2 + 1) (ν : T2 → TotalSpace F V),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν →
      ∀ (hνS : ∀ p, ‖(ν p).2‖ = 1), Injective ν →
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) →
      (∀ x y : AddCircle (1 : ℝ),
        ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) →
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj) →
      letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
      Nonempty (ManifoldOrientation (𝓡∂ 3) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} 3) ∧
      ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} ∞,
        (∀ z, ‖z.val.2‖ = 1 ↔ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction (Φ z).val = 0) ∧
        ∃ j : T2 ≃ₜ {y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} // DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction y.val = 0},
          ∀ p, (j p).val = Φ ⟨ν p, (hνS p).le⟩) ∧
    (∀ {B : Type uB} [TopologicalSpace B] [CompactSpace B] [ConnectedSpace B]
      {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]
      {N : Type uN} [MetricSpace N] [ProperSpace N],
      1 < finrank ℝ F → TotalSpace F V ≃ₜ N → ∀ K : Set N, IsCompact K →
      (∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∧
      ∀ a b : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b) ∧
    (∀ {B : Type uB} [TopologicalSpace B] [CompactSpace B]
      {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]
      {N : Type uN} [MetricSpace N] [ProperSpace N]
      {Sc : Type uS} [TopologicalSpace Sc] [ConnectedSpace Sc] (ν : Sc → TotalSpace F V),
      Continuous ν → (∀ p, ‖(ν p).2‖ = 1) → (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) →
      TotalSpace F V ≃ₜ N → ∀ K : Set N, IsCompact K →
      (∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∧
      ∀ a b : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b) ∧
    (∀ {B : Type uB} [TopologicalSpace B] [CompactSpace B]
      {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]
      {N : Type uN} [MetricSpace N] [ProperSpace N]
      {B₀ : Type uS} [TopologicalSpace B₀] [PreconnectedSpace B₀] [Nonempty B₀]
      (Ψ : (B₀ × E1) ≃ₜ TotalSpace F V), (∀ z, ‖(Ψ z).2‖ = ‖z.2‖) → TotalSpace F V ≃ₜ N →
      (∃ K : Set N, IsCompact K ∧ ∃ a b : N,
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) ∧
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) ∧
        connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) ∧
      ∀ K : Set N, IsCompact K → ∀ a b c : N,
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b ∨
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ c ∨
        connectedComponentIn Kᶜ b = connectedComponentIn Kᶜ c) :=
  ⟨fun hd ν hν hνS hνinj hνsurj hνneg hνloc =>
      exists_puncturedRP3_embedding_sphere_of_antipodal_unit_map.{u} hd ν hν hνS hνinj hνsurj hνneg
        hνloc,
    fun hd ν hν hνS hνinj hνsurj hνneg hνloc =>
      exists_mobiusBundleSet_diffeomorph_torus_of_klein_unit_map.{u} hd ν hν hνS hνinj hνsurj hνneg
        hνloc,
    fun hF e => exactly_one_end_of_one_lt_finrank hF e,
    fun ν hν hνS hνsurj e => exactly_one_end_of_connected_unit_cover ν hν hνS hνsurj e,
    fun Ψ hΨ e => exactly_two_ends_of_normPreserving_prod Ψ hΨ e⟩

end DifferentialGeometry.Geometry.Collapse.ZeroModel
