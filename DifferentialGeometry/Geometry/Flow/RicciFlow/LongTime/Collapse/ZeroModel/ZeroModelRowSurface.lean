module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.LineSurfaceRows
public import DifferentialGeometry.Topology.VectorBundle.NormPreservingDisc
public import DifferentialGeometry.Topology.ProjectiveSpace.RankOneSurfaceBundle
public import DifferentialGeometry.Topology.VectorBundle.TrivialProdDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.UnitMapClassification
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.ProjectiveSpace
open DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Topology.Manifold

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "RP2" =>
  DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient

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
        DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient.proj x) ∧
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
    rcases exists_antipodal_or_klein_unit_map hd oN hS hn k hK with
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
    rcases exists_orientable_surface_line_rows ob hn k hK h1 hS with ⟨Ψ, hΨ⟩ | ⟨⟨Ψ, hΨ⟩, hflat⟩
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

end DifferentialGeometry.Geometry.Collapse.ZeroModel
