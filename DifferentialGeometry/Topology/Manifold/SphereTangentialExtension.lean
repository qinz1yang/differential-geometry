module

public import DifferentialGeometry.Topology.Manifold.SphereDiffeomorphDegree
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev SphereTangentialExtension.Cylinder := (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ

def sphereAxialSuspension
    (J : ℝ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hJ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => J q.1 q.2))
    (hJi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (J q.1).symm q.2))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) : SphereTangentialExtension.Cylinder ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ SphereTangentialExtension.Cylinder where
  toFun p := (J (χ p.2) p.1, p.2)
  invFun p := ((J (χ p.2)).symm p.1, p.2)
  left_inv p := Prod.ext ((J (χ p.2)).symm_apply_apply p.1) rfl
  right_inv p := Prod.ext ((J (χ p.2)).apply_symm_apply p.1) rfl
  contMDiff_toFun :=
    (hJ.comp ((hχ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun :=
    (hJi.comp ((hχ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

theorem exists_supported_diffeomorph_eq_sphere_map_on_strip
    (η : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hη : sphereDiffeomorphDegree η = 1)
    (a b l u : ℝ) (hla : l < a) (hbu : b < u) :
    ∃ F : SphereTangentialExtension.Cylinder ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ SphereTangentialExtension.Cylinder,
      (∀ (p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (s : ℝ), s ∈ Icc a b → F (p, s) = (η p, s)) ∧
      (∀ p : SphereTangentialExtension.Cylinder, (F p).2 = p.2) ∧
      ∃ S : Set SphereTangentialExtension.Cylinder, IsCompact S ∧ S ⊆ univ ×ˢ Ioo l u ∧
        EqOn F id Sᶜ ∧ EqOn F.symm id Sᶜ := by
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ := (sphereDiffeomorphDegree_eq_one_iff_isotopy η).mp hη
  obtain ⟨χ, hχ, hcχ, hχone, hχsupp, _⟩ := DifferentialGeometry.Analysis.exists_bump_compact
    isCompact_Icc isOpen_Ioo (show Icc a b ⊆ Ioo l u from fun s hs => ⟨hla.trans_le hs.1, hs.2.trans_lt hbu⟩)
  let A : ℝ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun t => J (1 - t)
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (1 - q.1, q.2)) := (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  let F := sphereAxialSuspension A (hJ.comp ht) (hJi.comp ht) χ hχ
  have hzero : A 0 = Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ := by simpa only [A, sub_zero] using hJ1
  refine ⟨F, ?_, fun _ => rfl, univ ×ˢ tsupport χ, isCompact_univ.prod hcχ,
    prod_mono subset_rfl hχsupp, ?_, ?_⟩
  · intro p s hs
    have hone : χ s = 1 := Filter.EventuallyEq.eq_of_nhds (hχone.filter_mono (nhds_le_nhdsSet hs))
    change (A (χ s) p, s) = _
    rw [hone]
    change (J (1 - 1) p, s) = _
    rw [sub_self, hJ0]
  · intro p hp
    have hnot : p.2 ∉ tsupport χ := fun hx => hp ⟨mem_univ _, hx⟩
    change (A (χ p.2) p.1, p.2) = _
    rw [image_eq_zero_of_notMem_tsupport hnot, hzero]
    rfl
  · intro p hp
    have hnot : p.2 ∉ tsupport χ := fun hx => hp ⟨mem_univ _, hx⟩
    change ((A (χ p.2)).symm p.1, p.2) = _
    rw [image_eq_zero_of_notMem_tsupport hnot, hzero]
    rfl

end DifferentialGeometry.Topology.Manifold
