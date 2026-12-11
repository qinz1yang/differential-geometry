module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

namespace CircleBundle

def annulusParam (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (γ : Icc (0 : ℝ) 1 → R.Base) : Circle × Icc (0 : ℝ) 1 → W.Carrier :=
  fun q => (e.symm (γ q.2, q.1)).val

theorem annulusParam_mem_domain (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (γ : Icc (0 : ℝ) 1 → R.Base) (q : Circle × Icc (0 : ℝ) 1) :
    annulusParam R e γ q ∈ R.domain :=
  (e.symm (γ q.2, q.1)).2

theorem continuous_annulusParam (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    {γ : Icc (0 : ℝ) 1 → R.Base} (hγ : Continuous γ) :
    Continuous (annulusParam R e γ) := by
  refine continuous_subtype_val.comp ?_
  exact e.symm.contMDiff.continuous.comp
    ((hγ.comp continuous_snd).prodMk continuous_fst)

theorem injective_annulusParam (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    {γ : Icc (0 : ℝ) 1 → R.Base} (hγ : Injective γ) :
    Injective (annulusParam R e γ) := by
  intro q q' h
  have h' := e.symm.injective (Subtype.ext h)
  have h1 : γ q.2 = γ q'.2 := congrArg Prod.fst h'
  have h2 : q.1 = q'.1 := congrArg Prod.snd h'
  exact Prod.ext h2 (hγ h1)

theorem image_annulusParam_fibre (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (he : ∀ x, (e x).1 = R.proj x)
    (γ : Icc (0 : ℝ) 1 → R.Base) (s : Icc (0 : ℝ) 1) :
    annulusParam R e γ '' {q | q.2 = s} = R.fibre (γ s) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨e.symm (γ q.2, q.1), ?_, rfl⟩
    change R.proj (e.symm (γ q.2, q.1)) = γ s
    rw [← he (e.symm (γ q.2, q.1)), e.apply_symm_apply, hq]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨((e y).2, s), rfl, ?_⟩
    have hm : e y = (γ s, (e y).2) := Prod.ext (by rw [he y, hy]) rfl
    change (e.symm (γ s, (e y).2)).val = y.val
    rw [← hm, e.symm_apply_apply]

theorem range_annulusParam (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (he : ∀ x, (e x).1 = R.proj x) (γ : Icc (0 : ℝ) 1 → R.Base) :
    range (annulusParam R e γ) = R.tube (range γ) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨e.symm (γ q.2, q.1), by
      change R.proj (e.symm (γ q.2, q.1)) ∈ range γ
      rw [← he (e.symm (γ q.2, q.1)), e.apply_symm_apply]
      exact mem_range_self _, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨s, hs⟩
    refine ⟨((e y).2, s), ?_⟩
    have hm : e y = (γ s, (e y).2) := Prod.ext (by rw [he y, hs]) rfl
    change (e.symm (γ s, (e y).2)).val = y.val
    rw [← hm, e.symm_apply_apply]

theorem proj_annulusParam (R : CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (he : ∀ x, (e x).1 = R.proj x)
    (γ : Icc (0 : ℝ) 1 → R.Base) (q : Circle × Icc (0 : ℝ) 1) :
    ∃ hx : annulusParam R e γ q ∈ R.domain,
      R.proj ⟨annulusParam R e γ q, hx⟩ = γ q.2 := by
  refine ⟨annulusParam_mem_domain R e γ q, ?_⟩
  change R.proj (e.symm (γ q.2, q.1)) = γ q.2
  rw [← he (e.symm (γ q.2, q.1)), e.apply_symm_apply]

end CircleBundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
