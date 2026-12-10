module

public import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModel
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreClosedCell
public import DifferentialGeometry.Topology.VectorBundle.CircleBase.OrthonormalFrameApplications
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelBalls
public import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.NonnegativeSectionalSurface
public import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.UnitSphereCoverOrientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Curvature.Surface.PositiveCurvatureSphere
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.UnitSphereCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.SphereInvolution
public import DifferentialGeometry.Geometry.Exponential.Flat.KleinInvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.LineSurfaceRows
public import DifferentialGeometry.Topology.VectorBundle.NormPreservingDisc
public import DifferentialGeometry.Topology.ProjectiveSpace.RankOneSurfaceBundle
public import DifferentialGeometry.Topology.VectorBundle.TrivialProdDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Module Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem exists_unitSphere_metric [CompactSpace B] [ConnectedSpace B] [T2Space B]
    (hp : IsLocalHomeomorph (fun z : {z : TotalSpace F V // ‖z.2‖ = 1} => z.val.proj))
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    letI := coveringChartedSpace (H := E2) hp
    letI : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
    ∃ g : SmoothRiemannianMetric (𝓡 2) {z : TotalSpace F V // ‖z.2‖ = 1},
      (∀ z (v w : TangentSpace (𝓡 2) z),
        g.inner (unitSphereNeg z) (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z v)
          (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z w) = g.inner z v w) ∧
      ((∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt g x v w z u = 0) ∨
        ∀ x, 0 < metricScalarAt g x) := by
  let _ := coveringChartedSpace (H := E2) hp
  let _ : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
  have hπ := isLocalDiffeomorph_unitSphere_proj (EB := E2) hp
  have hinv : ∀ (h : SmoothRiemannianMetric (𝓡 2) B) (z : {z : TotalSpace F V // ‖z.2‖ = 1})
      (v w : TangentSpace (𝓡 2) z),
      (localPullMetric h _ hπ).inner (unitSphereNeg z) (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z v)
        (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z w) = (localPullMetric h _ hπ).inner z v w := by
    intro h z v w
    rw [localPullMetric_inner, localPullMetric_inner, mfderiv_unitSphereNeg (EB := E2) hp,
      mfderiv_unitSphere_proj (EB := E2) hp, mfderiv_unitSphere_proj (EB := E2) hp]
    rfl
  rcases DimensionTwo.exists_smooth_flat_or_scalar_pos_of_finite_metric_dim_two (I := 𝓡 2)
      (by simp) hn k hK with ⟨h, hflat⟩ | ⟨h, hpos⟩
  · refine ⟨localPullMetric h _ hπ, hinv h, Or.inl fun x v w z u => ?_⟩
    rw [metricRm04StandardAt_localPullMetric]
    exact hflat _ _ _ _ _
  · refine ⟨localPullMetric h _ hπ, hinv h, Or.inr fun x => ?_⟩
    rw [metricScalarAt_localPull]
    exact hpos _

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem nonempty_unitSphere_diffeomorph_sphere_or_torus [CompactSpace B] [ConnectedSpace B]
    [T2Space B] (hd : finrank ℝ (E2 × F) = 2 + 1)
    (oN : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) 3)
    (hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1})
    (hp : IsLocalHomeomorph (fun z : {z : TotalSpace F V // ‖z.2‖ = 1} => z.val.proj))
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    letI := coveringChartedSpace (H := E2) hp
    letI : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
    Nonempty ({z : TotalSpace F V // ‖z.2‖ = 1} ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
      Nonempty ({z : TotalSpace F V // ‖z.2‖ = 1} ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  let _ := coveringChartedSpace (H := E2) hp
  let _ : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
  have h2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h1 : finrank ℝ F = 1 := by
    rw [Module.finrank_prod, h2] at hd
    omega
  have hcont : IsContinuousRiemannianBundle F V :=
    isContinuousRiemannianBundle_of_contMDiff (EB := E2)
  let _ : CompactSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_compactSpace
  let _ : ConnectedSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_connectedSpace h1 hS
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 2)
    (unitSphereSmoothOrientation hp h2 h1 oN)
  let O2 : ManifoldOrientation (𝓡 2) {z : TotalSpace F V // ‖z.2‖ = 1} 2 :=
    Eq.rec (motive := fun m _ => ManifoldOrientation (𝓡 2) {z : TotalSpace F V // ‖z.2‖ = 1} m)
      O h2
  obtain ⟨g, -, hflat | hpos⟩ := exists_unitSphere_metric hp hn k hK
  · exact Or.inr (Exponential.Flat.nonempty_diffeomorph_torus_of_flat O2 g hflat)
  · exact Or.inl (Perelman.Curvature.Surface.nonempty_diffeomorph_sphere_of_scalar_pos O2 g hpos)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel
end

set_option autoImplicit false

noncomputable section

open Bundle Module Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

variable [FiniteDimensional ℝ F]

theorem exists_antipodal_unit_map_or_flat_unitSphere [CompactSpace B] [ConnectedSpace B]
    [T2Space B] (hd : finrank ℝ (E2 × F) = 2 + 1)
    (oN : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) 3)
    (hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1})
    (hp : IsLocalHomeomorph (fun z : {z : TotalSpace F V // ‖z.2‖ = 1} => z.val.proj))
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ x, ‖(ν x).2‖ = 1) ∧ Function.Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
      (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) ∨
    (letI := coveringChartedSpace (H := E2) hp
     letI : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
     ∃ g : SmoothRiemannianMetric (𝓡 2) {z : TotalSpace F V // ‖z.2‖ = 1},
      (∀ z (v w : TangentSpace (𝓡 2) z),
        g.inner (unitSphereNeg z) (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z v)
          (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z w) = g.inner z v w) ∧
      ∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt g x v w z u = 0) := by
  let _ := coveringChartedSpace (H := E2) hp
  let _ : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
  have h2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h1 : finrank ℝ F = 1 := by
    rw [Module.finrank_prod, h2] at hd
    omega
  have hcont : IsContinuousRiemannianBundle F V :=
    isContinuousRiemannianBundle_of_contMDiff (EB := E2)
  let _ : CompactSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_compactSpace
  let _ : ConnectedSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_connectedSpace h1 hS
  obtain ⟨g, hgτ, hflat | hpos⟩ := exists_unitSphere_metric hp hn k hK
  · exact Or.inr ⟨g, hgτ, hflat⟩
  · left
    obtain ⟨Φ, hΦ⟩ := exists_antipodal_diffeomorph_of_scalar_pos_involution
      (unitSphereSmoothOrientation hp h2 h1 oN) g hpos unitSphereNeg
      (contMDiff_unitSphereNeg (EB := E2) hp) unitSphereNeg_unitSphereNeg unitSphereNeg_ne hgτ
    obtain ⟨hs, hu, hi, hsurj, hloc⟩ := unitMap_package_of_diffeomorph h1 hp Φ
    exact ⟨fun x => (Φ x).val, hs, hu, hi, hsurj,
      fun x => by change (Φ (-x)).val = _; rw [hΦ]; rfl, hloc⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.VectorBundle

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Geometry.Collapse.ZeroModel
open DifferentialGeometry.Geometry.Exponential.Flat

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem exists_antipodal_or_klein_unit_map [CompactSpace B] [ConnectedSpace B] [T2Space B]
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (oN : DifferentialGeometry.Topology.Manifold.SmoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V))
    (hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1})
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ x, ‖(ν x).2‖ = 1) ∧ Function.Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
      (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) ∨
    (∃ ν : T2 → TotalSpace F V, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ p, ‖(ν p).2‖ = 1) ∧ Function.Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) ∧
      (∀ x y : AddCircle (1 : ℝ),
        ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj)) := by
  have h2 : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h1 : Module.finrank ℝ F = 1 := by
    rw [Module.finrank_prod, h2] at hd
    omega
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) oN
  have h3 : Module.finrank ℝ (E2 × F) = 3 := hd
  let o3 : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) 3 :=
    Eq.rec (motive := fun m _ => ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) m) O h3
  have hcont : IsContinuousRiemannianBundle F V :=
    isContinuousRiemannianBundle_of_contMDiff (EB := E2)
  have hp := isLocalHomeomorph_unitSphere_proj h2 h1 o3
  rcases exists_antipodal_unit_map_or_flat_unitSphere hd o3 hS hp hn k hK with hsph | hflat
  · exact Or.inl hsph
  · right
    let _ := coveringChartedSpace (H := E2) hp
    let _ : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
    let _ : CompactSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_compactSpace
    let _ : ConnectedSpace {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_connectedSpace h1 hS
    obtain ⟨g, hgτ, hflat⟩ := hflat
    let oS := unitSphereSmoothOrientation hp h2 h1 o3
    have hneg := contMDiff_unitSphereNeg (EB := E2) (F := F) (V := V) hp
    have hbij : ∀ z, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z) := fun z => by
      rw [mfderiv_unitSphereNeg (EB := E2) hp z]
      exact Function.bijective_id
    have hrev : ∀ z, (pullbackSmoothOrientation (𝓡 2) (𝓡 2) unitSphereNeg hneg hbij oS).val z =
        -oS.val z := by
      intro z
      have he : (differentialEquivOfBijective (𝓡 2) (𝓡 2) unitSphereNeg hbij z).symm.toLinearEquiv =
          LinearEquiv.refl ℝ E2 := by
        apply LinearEquiv.ext
        intro v
        apply (differentialEquivOfBijective (𝓡 2) (𝓡 2) unitSphereNeg hbij z).injective
        change differentialEquivOfBijective (𝓡 2) (𝓡 2) unitSphereNeg hbij z
          ((differentialEquivOfBijective (𝓡 2) (𝓡 2) unitSphereNeg hbij z).symm v) =
          mfderiv (𝓡 2) (𝓡 2) unitSphereNeg z v
        rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_unitSphereNeg (EB := E2) hp z]
        rfl
      rw [pullbackSmoothOrientation_apply, he, tangentOrientationEquiv_refl,
        unitSphereSmoothOrientation_neg]
    obtain ⟨Φ, hΦ⟩ := exists_klein_diffeomorph_of_flat_involution oS g hflat unitSphereNeg hneg
      unitSphereNeg_unitSphereNeg unitSphereNeg_ne hgτ hbij hrev
    obtain ⟨hs, hu, hi, hsurj, hloc⟩ := unitMap_package_of_diffeomorph h1 hp Φ
    exact ⟨fun p => (Φ p).val, hs, hu, hi, hsurj,
      fun x y => by change (Φ _).val = _; rw [hΦ]; rfl, hloc⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.VectorBundle
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.ProjectiveSpace
open DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Topology.Manifold

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "RP2" =>
  _root_.DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient

section Product

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

end Product

section Package

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type*} [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]

end Package

section Surface

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem exists_surface_soul_bundle_type [CompactSpace B] [ConnectedSpace B] [T2Space B]
    (hd : finrank ℝ (E2 × F) = 2 + 1)
    (oN : SmoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V))
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    (¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} ∧
      ∃ Ψ : (S2 × E1) ≃ₘ⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod 𝓘(ℝ, F)⟯ TotalSpace F V,
        (∀ z, ‖(Ψ z).2‖ = ‖z.2‖) ∧
        letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := Trivial S2 E1)
          finrank_euclideanTwo_prod_one 1 one_pos
        letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
        ∃ Ψ' : Diffeomorph (morseModelWithCornersHalfSpace 2) (morseModelWithCornersHalfSpace 2)
            {z : TotalSpace E1 (Trivial S2 E1) // ‖z.2‖ ≤ 1} {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
          ∀ z, (Ψ' z).val = Ψ (z.val.proj, z.val.2)) ∨
    (¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} ∧
      (∀ (b : B) (v w : TangentSpace (𝓡 2) b), k.sectionalCurvature b v w = 0) ∧
      ∃ Ψ : (T2 × E1) ≃ₘ⟮(𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 1), (𝓡 2).prod 𝓘(ℝ, F)⟯ TotalSpace F V,
        (∀ z, ‖(Ψ z).2‖ = ‖z.2‖) ∧
        letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (V := Trivial T2 E1) finrank_real_prod_real_prod_one 1 one_pos
        letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
        ∃ Ψ' : Diffeomorph (morseModelWithCornersHalfSpace 2) (morseModelWithCornersHalfSpace 2)
            {z : TotalSpace E1 (Trivial T2 E1) // ‖z.2‖ ≤ 1} {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
          ∀ z, (Ψ' z).val = Ψ (z.val.proj, z.val.2)) ∨
    (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ x, ‖(ν x).2‖ = 1) ∧ Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
      (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj) ∧
      (∃ h : Diffeomorph (𝓡 2) (𝓡 2) B RP2 ∞, ∀ x, h (ν x).proj =
        DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj x) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ (rankOneParam ν) ∧
      Surjective (rankOneParam ν) ∧
      (∀ q q' : S2 × ℝ, rankOneParam ν q' = rankOneParam ν q ↔ q' = q ∨ q' = (-q.1, -q.2)) ∧
      ∀ q : S2 × ℝ, ‖(rankOneParam ν q).2‖ = |q.2|) ∨
    (∃ ν : T2 → TotalSpace F V, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ p, ‖(ν p).2‖ = 1) ∧ Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) ∧
      (∀ x y : AddCircle (1 : ℝ),
        ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj) ∧
      Surjective (fun p => (ν p).proj) ∧
      (∀ p p' : T2, (ν p').proj = (ν p).proj ↔
        p' = p ∨ p' = (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -p.2)) ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ (rankOneParam ν) ∧
      Surjective (rankOneParam ν) ∧
      (∀ q q' : T2 × ℝ, rankOneParam ν q' = rankOneParam ν q ↔
        q' = q ∨ q' = ((q.1.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -q.1.2), -q.2)) ∧
      ∀ q : T2 × ℝ, ‖(rankOneParam ν q).2‖ = |q.2|) := by
  have h2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h1 : finrank ℝ F = 1 := by
    rw [finrank_prod, h2] at hd
    omega
  by_cases hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1}
  · right; right
    rcases ZeroModel.VectorBundle.exists_antipodal_or_klein_unit_map hd oN hS hn k hK with
      ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩ | ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩
    · left
      obtain ⟨-, -, hs, hsurj, hiff, hnorm⟩ :=
        rankOneParam_package h1 ν hν hνS hνinj hνsurj (fun x => -x) hνneg
      exact ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc,
        exists_sphereAntipodalQuotient_diffeomorph_of_antipodal_unit_map h1 ν hνS hνinj hνsurj
          hνneg hνloc, hs, hsurj, hiff, hnorm⟩
    · right
      obtain ⟨hps, hfib, hs, hsurj, hiff, hnorm⟩ :=
        rankOneParam_package h1 ν hν hνS hνinj hνsurj
          (fun p => (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -p.2)) (fun p => hνneg p.1 p.2)
      exact ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc, hps, hfib, hs, hsurj, hiff, hnorm⟩
  · obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) oN
    have h3 : finrank ℝ (E2 × F) = 3 := hd
    let o3 : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) 3 :=
      Eq.rec (motive := fun m _ => ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) m)
        O h3
    obtain ⟨ob⟩ := nonempty_baseOrientation_of_not_isPreconnected h1 o3 hS
    rcases Perelman.Collapse.FiniteSurface.VectorBundle.exists_orientable_surface_line_rows ob hn k hK h1 hS with ⟨Ψ, hΨ⟩ | ⟨⟨Ψ, hΨ⟩, hflat⟩
    · left
      let Φ := (trivialProdDiffeomorph (𝓡 2) S2 E1).symm.trans Ψ
      obtain ⟨Ψ', hΨ', -⟩ := exists_normClosedDisc_diffeomorph_of_norm_eq
        finrank_euclideanTwo_prod_one hd Φ (fun z => hΨ _) 1 one_pos
      exact ⟨hS, Ψ, hΨ, Ψ', hΨ'⟩
    · right; left
      let Φ := (trivialProdDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) T2 E1).symm.trans Ψ
      obtain ⟨Ψ', hΨ', -⟩ := exists_normClosedDisc_diffeomorph_of_norm_eq
        finrank_real_prod_real_prod_one hd Φ (fun z => hΨ _) 1 one_pos
      exact ⟨hS, hflat, Ψ, hΨ, Ψ', hΨ'⟩

end Surface

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.ProjectiveSpace
open DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Topology.Manifold

universe u uEB uHB uB uF uV

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "RP2" =>
  DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient

local instance ballChartsApp : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothApp : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

theorem oriented_finite_soul_bundle_types :
    (∀ {EB : Type uEB} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
      {HB : Type uHB} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
      {B : Type uB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
      {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
      [IsContMDiffRiemannianBundle IB ∞ F V] [Subsingleton B] [Nonempty B]
      (hd : finrank ℝ (EB × F) = 2 + 1), finrank ℝ EB = 0 →
      (∃ Φ : Diffeomorph (IB.prod 𝓘(ℝ, F)) (𝓡 3) (TotalSpace F V) E3 ∞,
        ∀ z, ‖Φ z‖ = ‖z.2‖) ∧
      letI := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
      ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} (ClosedCell 3) ∞,
        (∀ z, ‖(Ψ z).val‖ = ‖z.val.2‖) ∧ ∀ z, ‖z.val.2‖ = 1 ↔ ‖(Ψ z).val‖ = 1) ∧
    (∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {V : AddCircle (1 : ℝ) → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V]
      (hF : finrank ℝ F = 2), SmoothOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (TotalSpace F V) →
      (∃ Φ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
          (AddCircle (1 : ℝ) × E2) (TotalSpace F V) ∞,
        (∀ p, (Φ p).proj = p.1) ∧ ∀ p, ‖(Φ p).2‖ = ‖p.2‖) ∧
      letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V)
        (finrank_real_prod_eq_three hF) 1 one_pos
      ∃ Ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model
          (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
        ∀ x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier,
          ThreeManifold.cliffordHeight (x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{u}).val = 0 ↔
            ‖(Ψ x).val.2‖ = 1) ∧
    (∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {B : Type uB} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
      {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
      [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
      [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V] [CompactSpace B] [ConnectedSpace B] [T2Space B]
      (hd : finrank ℝ (E2 × F) = 2 + 1),
      SmoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V) →
      ∀ {n : ℕ∞ω}, (2 : ℕ∞ω) ≤ n →
      ∀ (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _)),
      (∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) →
      (¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} ∧
        ∃ Ψ : (S2 × E1) ≃ₘ⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod 𝓘(ℝ, F)⟯ TotalSpace F V,
          (∀ z, ‖(Ψ z).2‖ = ‖z.2‖) ∧
          letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := Trivial S2 E1)
            finrank_euclideanTwo_prod_one 1 one_pos
          letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
          ∃ Ψ' : Diffeomorph (morseModelWithCornersHalfSpace 2) (morseModelWithCornersHalfSpace 2)
              {z : TotalSpace E1 (Trivial S2 E1) // ‖z.2‖ ≤ 1}
              {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
            ∀ z, (Ψ' z).val = Ψ (z.val.proj, z.val.2)) ∨
      (¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} ∧
        (∀ (b : B) (v w : TangentSpace (𝓡 2) b), k.sectionalCurvature b v w = 0) ∧
        ∃ Ψ : (T2 × E1) ≃ₘ⟮(𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 1), (𝓡 2).prod 𝓘(ℝ, F)⟯
            TotalSpace F V,
          (∀ z, ‖(Ψ z).2‖ = ‖z.2‖) ∧
          letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
            (V := Trivial T2 E1) finrank_real_prod_real_prod_one 1 one_pos
          letI := normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
          ∃ Ψ' : Diffeomorph (morseModelWithCornersHalfSpace 2) (morseModelWithCornersHalfSpace 2)
              {z : TotalSpace E1 (Trivial T2 E1) // ‖z.2‖ ≤ 1}
              {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
            ∀ z, (Ψ' z).val = Ψ (z.val.proj, z.val.2)) ∨
      (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
        (∀ x, ‖(ν x).2‖ = 1) ∧ Injective ν ∧
        (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
        (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj) ∧
        (∃ h : Diffeomorph (𝓡 2) (𝓡 2) B RP2 ∞, ∀ x, h (ν x).proj =
          DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj
            x) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ (rankOneParam ν) ∧
        Surjective (rankOneParam ν) ∧
        (∀ q q' : S2 × ℝ, rankOneParam ν q' = rankOneParam ν q ↔ q' = q ∨ q' = (-q.1, -q.2)) ∧
        ∀ q : S2 × ℝ, ‖(rankOneParam ν q).2‖ = |q.2|) ∨
      (∃ ν : T2 → TotalSpace F V,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
        (∀ p, ‖(ν p).2‖ = 1) ∧ Injective ν ∧
        (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) ∧
        (∀ x y : AddCircle (1 : ℝ),
          ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) ∧
        IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj) ∧
        Surjective (fun p => (ν p).proj) ∧
        (∀ p p' : T2, (ν p').proj = (ν p).proj ↔
          p' = p ∨ p' = (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -p.2)) ∧
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞
          (rankOneParam ν) ∧
        Surjective (rankOneParam ν) ∧
        (∀ q q' : T2 × ℝ, rankOneParam ν q' = rankOneParam ν q ↔
          q' = q ∨ q' = ((q.1.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -q.1.2), -q.2)) ∧
        ∀ q : T2 × ℝ, ‖(rankOneParam ν q).2‖ = |q.2|)) :=
  ⟨fun hd h0 => Collapse.ZeroModel.exists_point_soul_bundle_type hd h0,
    fun hF oV => Collapse.ZeroModel.exists_circle_soul_bundle_type.{u} hF oV,
    fun hd oN _ hn k hK => exists_surface_soul_bundle_type hd oN hn k hK⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel
