module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import DifferentialGeometry.Geometry.Normal.Projector

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
open DifferentialGeometry.Geometry.Normal

namespace DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

def normalChangeOperator (p x : Z) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - actualZeroSetNormalProjector k Z p +
    (actualZeroSetNormalProjector k Z x).comp (actualZeroSetNormalProjector k Z p)

def normalFrameSynthesis (p x : Z) : (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H :=
  (actualZeroSetNormalProjector k Z x).comp (actualZeroSetTangentSpace k Z p)ᗮ.subtypeL

def normalFrameCoordinates (p x : Z) : H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ :=
  (actualZeroSetTangentSpace k Z p)ᗮ.orthogonalProjectionOnto.comp
    (normalChangeOperator (k := k) p x).inverse

theorem normalChangeOperator_self (p : Z) :
    normalChangeOperator (k := k) p p = ContinuousLinearMap.id ℝ H := by
  ext n
  change n - (actualZeroSetTangentSpace k Z p)ᗮ.starProjection n +
    (actualZeroSetTangentSpace k Z p)ᗮ.starProjection
      ((actualZeroSetTangentSpace k Z p)ᗮ.starProjection n) = n
  rw [Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem _ n)]
  abel

theorem finrank_normal_orthogonal
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    Module.finrank ℝ (actualZeroSetTangentSpace k Z p)ᗮ = Module.finrank ℝ H - k := by
  have ht : Module.finrank ℝ (actualZeroSetTangentSpace k Z p) = k := by
    have hi := hemb.isImmersion.mfderiv_injective (by simp) p
    have hh := LinearMap.finrank_range_of_inj hi
    change Module.finrank ℝ (actualZeroSetTangentSpace k Z p) =
      Module.finrank ℝ (Fin k → ℝ) at hh
    simpa using hh
  have hs := (actualZeroSetTangentSpace k Z p).finrank_add_finrank_orthogonal
  omega

theorem normalChangeOperator_normal (p x : Z)
    (n : (actualZeroSetTangentSpace k Z p)ᗮ) :
    normalChangeOperator (k := k) p x (n : H) =
      normalFrameSynthesis (k := k) p x n := by
  change (n : H) - (actualZeroSetTangentSpace k Z p)ᗮ.starProjection (n : H) +
    actualZeroSetNormalProjector k Z x
      ((actualZeroSetTangentSpace k Z p)ᗮ.starProjection (n : H)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr n.property, sub_self, zero_add]
  rfl

theorem normalFrameSynthesis_range
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (normalChangeOperator (k := k) p x).IsInvertible) :
    LinearMap.range (normalFrameSynthesis (k := k) p x).toLinearMap =
      (actualZeroSetTangentSpace k Z x)ᗮ := by
  have hj : Function.Injective (normalFrameSynthesis (k := k) p x) := by
    intro n m hnm
    apply Subtype.ext
    apply hi.injective
    simpa only [normalChangeOperator_normal] using hnm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro n ⟨m, rfl⟩
    exact Submodule.starProjection_apply_mem _ _
  · rw [LinearMap.finrank_range_of_inj hj, finrank_normal_orthogonal hemb p,
      finrank_normal_orthogonal hemb x]

theorem normalFrameCoordinates_synthesis (p x : Z)
    (hi : (normalChangeOperator (k := k) p x).IsInvertible)
    (n : (actualZeroSetTangentSpace k Z p)ᗮ) :
    normalFrameCoordinates (k := k) p x (normalFrameSynthesis (k := k) p x n) = n := by
  apply Subtype.ext
  change (actualZeroSetTangentSpace k Z p)ᗮ.starProjection
    ((normalChangeOperator (k := k) p x).inverse
      (normalFrameSynthesis (k := k) p x n)) = (n : H)
  rw [← normalChangeOperator_normal, hi.inverse_apply_self]
  exact Submodule.starProjection_eq_self_iff.mpr n.property

theorem normalFrameSynthesis_coordinates
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (normalChangeOperator (k := k) p x).IsInvertible)
    (n : H) (hn : n ∈ (actualZeroSetTangentSpace k Z x)ᗮ) :
    normalFrameSynthesis (k := k) p x (normalFrameCoordinates (k := k) p x n) = n := by
  rw [← normalFrameSynthesis_range hemb p x hi] at hn
  obtain ⟨m, rfl⟩ := hn
  exact congrArg (normalFrameSynthesis (k := k) p x)
    (normalFrameCoordinates_synthesis p x hi m)

def normalFrameDomain (p : Z) : Set Z :=
  {x | (normalChangeOperator (k := k) p x).IsInvertible}

theorem mem_normalFrameDomain (p : Z) : p ∈ normalFrameDomain (k := k) p := by
  change (normalChangeOperator (k := k) p p).IsInvertible
  rw [normalChangeOperator_self]
  exact ⟨ContinuousLinearEquiv.refl ℝ H, rfl⟩

variable [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

theorem contMDiff_normalChangeOperator
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] H) ∞
      (normalChangeOperator (k := k) p) :=
  contMDiff_const.add
    (((contMDiff_normalProjector hemb).1).clm_comp contMDiff_const)

theorem contMDiff_normalFrameSynthesis
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H) ∞
      (normalFrameSynthesis (k := k) p) :=
  ((contMDiff_normalProjector hemb).1).clm_comp contMDiff_const

theorem contMDiffAt_normalFrameCoordinates
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (normalChangeOperator (k := k) p x).IsInvertible) :
    ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ) ∞
      (normalFrameCoordinates (k := k) p) x := by
  have hinv : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] H) ∞
      (fun y => (normalChangeOperator (k := k) p y).inverse) x :=
    hi.contDiffAt_map_inverse.contMDiffAt.comp x
      (contMDiff_normalChangeOperator hemb p x)
  exact contMDiffAt_const.clm_comp hinv

theorem exists_normalFrame_neighbourhood
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ∃ O : TopologicalSpace.Opens Z, p ∈ O ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H) ∞
        (normalFrameSynthesis (k := k) p) O ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ) ∞
        (normalFrameCoordinates (k := k) p) O ∧
      ∀ x ∈ O, (normalChangeOperator (k := k) p x).IsInvertible ∧
        LinearMap.range (normalFrameSynthesis (k := k) p x).toLinearMap =
          (actualZeroSetTangentSpace k Z x)ᗮ ∧
        (∀ n, normalFrameCoordinates (k := k) p x
          (normalFrameSynthesis (k := k) p x n) = n) ∧
        ∀ n ∈ (actualZeroSetTangentSpace k Z x)ᗮ,
          normalFrameSynthesis (k := k) p x
            (normalFrameCoordinates (k := k) p x n) = n := by
  let O : TopologicalSpace.Opens Z :=
    ⟨{x | (normalChangeOperator (k := k) p x).IsInvertible},
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (contMDiff_normalChangeOperator hemb p).continuous⟩
  have hp : p ∈ O := by
    change (normalChangeOperator (k := k) p p).IsInvertible
    rw [normalChangeOperator_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ H, rfl⟩
  refine ⟨O, hp, (contMDiff_normalFrameSynthesis hemb p).contMDiffOn, ?_, ?_⟩
  · intro x hx
    exact (contMDiffAt_normalFrameCoordinates hemb p x hx).contMDiffWithinAt
  · intro x hx
    exact ⟨hx, normalFrameSynthesis_range hemb p x hx,
      normalFrameCoordinates_synthesis p x hx,
      normalFrameSynthesis_coordinates hemb p x hx⟩

theorem isOpen_normalFrameDomain
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    IsOpen (normalFrameDomain (k := k) p) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (contMDiff_normalChangeOperator hemb p).continuous

def normalFrameHomeomorph
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    {yn : Z × H | yn.1 ∈ normalFrameDomain (k := k) p ∧
      yn.2 ∈ (actualZeroSetTangentSpace k Z yn.1)ᗮ} ≃ₜ
        normalFrameDomain (k := k) p × (actualZeroSetTangentSpace k Z p)ᗮ where
  toFun yn := (⟨yn.val.1, yn.property.1⟩,
    normalFrameCoordinates (k := k) p yn.val.1 yn.val.2)
  invFun xv := ⟨((xv.1 : Z), normalFrameSynthesis (k := k) p xv.1 xv.2),
    xv.1.property, Submodule.starProjection_apply_mem _ _⟩
  left_inv yn := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact normalFrameSynthesis_coordinates hemb p yn.val.1 yn.property.1
      yn.val.2 yn.property.2
  right_inv xv := by
    refine Prod.ext rfl ?_
    exact normalFrameCoordinates_synthesis p xv.1 xv.1.property xv.2
  continuous_toFun := by
    have hc : Continuous (fun x : normalFrameDomain (k := k) p =>
        normalFrameCoordinates (k := k) p x.val) :=
      continuousOn_iff_continuous_domRestrict.mp (fun x hx =>
        (contMDiffAt_normalFrameCoordinates hemb p x hx).continuousAt.continuousWithinAt)
    have hx : Continuous (fun yn : {yn : Z × H |
        yn.1 ∈ normalFrameDomain (k := k) p ∧
          yn.2 ∈ (actualZeroSetTangentSpace k Z yn.1)ᗮ} =>
        (⟨yn.val.1, yn.property.1⟩ : normalFrameDomain (k := k) p)) := by fun_prop
    exact hx.prodMk ((hc.comp hx).clm_apply (by fun_prop))
  continuous_invFun := by
    have hs := (contMDiff_normalFrameSynthesis hemb p).continuous
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((hs.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
        continuous_snd) |>.subtype_mk _

theorem contMDiffOn_normalFrame_transition
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p q : Z) :
    ContMDiffOn 𝓘(ℝ, Fin k → ℝ)
      𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] (actualZeroSetTangentSpace k Z q)ᗮ) ∞
      (fun x => (normalFrameCoordinates (k := k) q x).comp
        (normalFrameSynthesis (k := k) p x))
      (normalFrameDomain (k := k) p ∩ normalFrameDomain (k := k) q) := by
  intro x hx
  exact ((contMDiffAt_normalFrameCoordinates hemb q x hx.2).clm_comp
    (contMDiff_normalFrameSynthesis hemb p x)).contMDiffWithinAt

end DifferentialGeometry.Geometry
