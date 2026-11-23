module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionFromBundles
public import DifferentialGeometry.Geometry.Bundle.SmoothSubmersionTrivialization

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

namespace CircleBundle

variable (R : CircleBundle W) (V : TopologicalSpace.Opens R.Base) (b : V)

def stageNeighborhood : TopologicalSpace.Opens V :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (R.neighborhood b.val)

theorem mem_stageNeighborhood : b ∈ R.stageNeighborhood V b :=
  R.mem_neighborhood b.val

def stageTrivIn
    (x : TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b)) :
    TopologicalSpace.Opens.comap R.proj (R.neighborhood b.val) :=
  ⟨TopologicalSpace.Opens.inclusion ((SmoothSubmersion.ofCircleBundle R).restrictParent_le V) x.val,
    x.2⟩

def stageTrivFun
    (x : TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b)) : R.stageNeighborhood V b × Circle :=
  (⟨⟨((R.trivialization b.val (R.stageTrivIn V b x)).1).val, by
      rw [R.projection_trivialization b.val (R.stageTrivIn V b x)]
      exact ((SmoothSubmersion.ofCircleBundle R).exists_of_mem_restrictParent x.val.2).2⟩,
    ((R.trivialization b.val (R.stageTrivIn V b x)).1).2⟩,
    (R.trivialization b.val (R.stageTrivIn V b x)).2)

def stageTrivInv (y : R.stageNeighborhood V b × Circle) :
    TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b) :=
  let a := (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)
  have ha : R.proj a.val = y.1.val.val := by
    rw [← R.projection_trivialization b.val, Diffeomorph.apply_symm_apply]
  ⟨⟨a.val.val, (SmoothSubmersion.ofCircleBundle R).mem_restrictParent_of a.val.2 (by
      change R.proj a.val ∈ V
      rw [ha]
      exact y.1.val.2)⟩, by
    change R.proj a.val ∈ R.neighborhood b.val
    rw [ha]
    exact y.1.2⟩

theorem stageTrivInv_in (y : R.stageNeighborhood V b × Circle) :
    R.stageTrivIn V b (R.stageTrivInv V b y) =
      (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2) :=
  rfl

theorem stageTrivFun_in
    (x : TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b)) :
    (R.trivialization b.val).symm
        (⟨(R.stageTrivFun V b x).1.val.val, (R.stageTrivFun V b x).1.2⟩,
          (R.stageTrivFun V b x).2) = R.stageTrivIn V b x := by
  rw [show (⟨(R.stageTrivFun V b x).1.val.val, (R.stageTrivFun V b x).1.2⟩,
      (R.stageTrivFun V b x).2) = R.trivialization b.val (R.stageTrivIn V b x)
      from rfl,
    Diffeomorph.symm_apply_apply]

theorem contMDiff_stageTrivIn :
    ContMDiff W.model W.model ∞ (R.stageTrivIn V b) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff W.model W.model ∞
      (fun x : TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
          (R.stageNeighborhood V b) => (x.val.val : W.Carrier)) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  exact h

theorem contMDiff_stageTrivFun :
    ContMDiff W.model ((𝓡 2).prod (𝓡 1)) ∞ (R.stageTrivFun V b) := by
  have hT : ContMDiff W.model ((𝓡 2).prod (𝓡 1)) ∞
      (fun x => R.trivialization b.val (R.stageTrivIn V b x)) :=
    (R.trivialization b.val).contMDiff.comp (R.contMDiff_stageTrivIn V b)
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp hT)
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff W.model (𝓡 2) ∞
      (fun x => ((R.trivialization b.val (R.stageTrivIn V b x)).1 : R.Base)) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp hT)
  exact h

theorem contMDiff_stageTrivInv :
    ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞ (R.stageTrivInv V b) := by
  have hin : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun y : R.stageNeighborhood V b × Circle =>
        ((⟨y.1.val.val, y.1.2⟩ : R.neighborhood b.val), y.2)) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact (contMDiff_subtype_val.comp contMDiff_subtype_val).comp contMDiff_fst
  have hT : ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞
      (fun y : R.stageNeighborhood V b × Circle =>
        (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)) :=
    (R.trivialization b.val).symm.contMDiff.comp hin
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞
      (fun y : R.stageNeighborhood V b × Circle =>
        (((R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)).val.val : W.Carrier)) :=
    (contMDiff_subtype_val.comp contMDiff_subtype_val).comp hT
  exact h

def stageTrivialization :
    TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b)
      ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.stageNeighborhood V b × Circle) where
  toFun := R.stageTrivFun V b
  invFun := R.stageTrivInv V b
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun a : TopologicalSpace.Opens.comap R.proj (R.neighborhood b.val) =>
      a.val.val) (R.stageTrivFun_in V b x)
    exact h
  right_inv y := by
    have h := Diffeomorph.apply_symm_apply (R.trivialization b.val) (⟨y.1.val.val, y.1.2⟩, y.2)
    rw [← R.stageTrivInv_in V b y] at h
    rcases y with ⟨⟨⟨c, hcO⟩, hc⟩, θ⟩
    simp only [Prod.ext_iff] at h
    refine Prod.ext ?_ h.2
    apply Subtype.ext
    apply Subtype.ext
    have h3 := congrArg Subtype.val h.1
    exact h3
  contMDiff_toFun := R.contMDiff_stageTrivFun V b
  contMDiff_invFun := R.contMDiff_stageTrivInv V b

theorem stageProjection_trivialization
    (x : TopologicalSpace.Opens.comap ((SmoothSubmersion.ofCircleBundle R).restrictProj V)
      (R.stageNeighborhood V b)) :
    ((R.stageTrivialization V b x).1).val =
      (SmoothSubmersion.ofCircleBundle R).restrictProj V x.val := by
  apply Subtype.ext
  change ((R.trivialization b.val (R.stageTrivIn V b x)).1).val = _
  rw [R.projection_trivialization b.val]
  rfl

end CircleBundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exists_stageTrivialization_of_chart {W : CompactCarrier.{u}} (Q : SmoothSubmersion W 2)
    (σ' : ℝ² → Q.Base) (φ : ℝ² × Circle → W.Carrier) (hσinj : Injective σ')
    (hφ : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) W.model ∞ φ)
    (hmem : ∀ x z, φ (x, z) ∈ Q.parent)
    (hproj : ∀ x z (h : φ (x, z) ∈ Q.parent), Q.proj ⟨φ (x, z), h⟩ = σ' x)
    (hrange : ∀ (p : W.Carrier) (hp : p ∈ Q.parent), Q.proj ⟨p, hp⟩ ∈ range σ' →
      p ∈ range φ) :
    ∃ N : TopologicalSpace.Opens Q.Base, (N : Set Q.Base) = range σ' ∧
      ∃ T : (TopologicalSpace.Opens.comap Q.proj N)
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (N × Circle), ∀ x, ((T x).1).val = Q.proj x.val := by
  classical
  let φ' : ℝ² × Circle → Q.parent := fun p => ⟨φ p, hmem p.1 p.2⟩
  have hφ' : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) W.model ∞ φ' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen _ _ Q.parent φ' hφ
  have hproj' : ∀ x z, Q.proj (φ' (x, z)) = σ' x :=
    fun x z => hproj x z (hmem x z)
  have hrange' : Q.proj ⁻¹' (Set.range σ') = Set.range φ' := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := hrange p.val p.2 hp
      exact ⟨q, Subtype.ext hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, (hproj' q.1 q.2).symm⟩
  obtain ⟨N, hN, ⟨Ψ, hΨ⟩, T, hT⟩ :=
    DifferentialGeometry.exists_smoothTrivialization_of_prodChart
      (U := ℝ²) (F := Circle) (B := Q.Base) (E := Q.parent)
      (IU := 𝓡 2) (IF := 𝓡 1) (IB := W.model) (JB := 𝓡 2)
      Q.proj Q.proj_smooth Q.proj_submersion φ' hφ' σ' hσinj hproj' hrange' rfl (by simp)
  exact ⟨N, hN, T, hT⟩

theorem exists_circleCutTriv_of_charts {W : CompactCarrier.{u}} (Q : SmoothSubmersion W 2)
    (htriv : ∀ b : Q.Base, ∃ N : TopologicalSpace.Opens Q.Base, b ∈ N ∧
      ∃ T : (TopologicalSpace.Opens.comap Q.proj N)
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (N × Circle), ∀ x, ((T x).1).val = Q.proj x.val)
    (V : TopologicalSpace.Opens Q.Base) :
    ∃ nb : V → TopologicalSpace.Opens V, (∀ c, c ∈ nb c) ∧
      ∃ tr : ∀ c, (TopologicalSpace.Opens.comap (Q.restrictProj V) (nb c))
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (nb c × Circle),
        ∀ c x, ((tr c x).1).val = Q.restrictProj V x.val := by
  choose N hN T hT using htriv
  let R : CircleBundle W :=
    { Base := Q.Base
      domain := Q.parent
      domain_interior := Q.parent_interior
      proj := Q.proj
      proj_smooth := Q.proj_smooth
      proj_submersion := Q.proj_submersion
      neighborhood := N
      mem_neighborhood := hN
      trivialization := T
      projection_trivialization := hT
      cbase := ∅
      cbase_compact := isCompact_empty }
  exact ⟨R.stageNeighborhood V, R.mem_stageNeighborhood V,
    R.stageTrivialization V, R.stageProjection_trivialization V⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
