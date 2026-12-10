module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderOrientation
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverCylinderQuotient
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverRoundThreeCylinder
public import DifferentialGeometry.Geometry.DifferentialForm.Diffeomorph
public import DifferentialGeometry.Topology.Covering.QuotientDiffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Subgroup.Actions
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners Real F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace Real G]
  [FiniteDimensional Real G] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners Real G H''} [K.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q]
  [IsManifold K ∞ Q] [SigmaCompactSpace Q] [T2Space Q]

private theorem solitonModelCovering_factorization_preserves_metric_potential
    {h : SmoothRiemannianMetric J N} {Fpot : C^∞⟮J, N; Real⟯}
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {k : SmoothRiemannianMetric K Q} {psi : C^∞⟮K, Q; Real⟯}
    {p : N → M} {q : N → Q}
    (hp : solitonModelCovering h Fpot g f p)
    (hq : solitonModelCovering h Fpot k psi q)
    (e : Q ≃ₘ⟮K, I⟯ M) (he : ∀ x, e (q x) = p x) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = k ∧ ∀ y, f (e y) = psi y := by
  constructor
  · exact pullbackMetricCross_eq_of_common_local_isometry
      (solitonModelCovering_isLocalDiffeomorph hp)
      (solitonModelCovering_isLocalDiffeomorph hq)
      (solitonModelCovering_metric_eq_localPull hp).symm
      (solitonModelCovering_metric_eq_localPull hq).symm
      (solitonModelCovering_surjective hq)
      he
  · intro y
    obtain ⟨x, rfl⟩ := solitonModelCovering_surjective hq y
    rw [he x, ← solitonModelCovering_potential hp, solitonModelCovering_potential hq]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real E G} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]

theorem solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x) := by
  have hquotient := solitonModelCovering_roundThreeCylinder_isQuotientCoveringMap hπ
  have hlocal := solitonModelCovering_isLocalDiffeomorph hπ
  rcases solitonModelCovering_roundThreeCylinder_deckGroup_eq_trichotomy hπ with
    htrivial | hantipodal | hdiagonal
  · left
    have hinjective : Function.Injective cover := by
      intro x y hxy
      obtain ⟨gamma, hgamma⟩ := hquotient.apply_eq_iff_mem_orbit.mp hxy
      have hmem : gamma.1 ∈ (⊥ : Subgroup
          (Equiv.Perm
            (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))) := by
        rw [← htrivial.1]
        exact gamma.property
      have hone : gamma.1 = 1 := by
        simpa only [Subgroup.mem_bot] using hmem
      change gamma.1 y = x at hgamma
      rw [hone] at hgamma
      exact hgamma.symm
    let e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
        (𝓡 2).prod 𝓘(Real, Real), J⟯ N :=
      hlocal.diffeomorphOfBijective
        ⟨hinjective, solitonModelCovering_surjective hπ⟩
    have he : ∀ x, e x = cover x := fun _ => rfl
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      (solitonModelCovering_refl normalizedGradientRicciSoliton_roundThreeCylinder) e he
    exact ⟨htrivial.1, e, he, hpres.1, fun x =>
      (hpres.2 x).trans (roundThreeCylinderShrinkerPotential_apply x)⟩
  · right
    left
    have hquotient' : IsQuotientCoveringMap cover DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup :=
      (IsQuotientCoveringMap.subgroup_congr
        cover (Equiv.Perm
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))
        (coveringDeckGroup cover) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup
        hantipodal.1).mp hquotient
    let e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N :=
      cylinderAntipodalQuotientDiffeomorph.symm.trans
        (hquotient'.orbitRelQuotientDiffeomorph hlocal)
    have he : ∀ x,
        e (realProjectivePlaneQuotientMap x.1, x.2) = cover x := by
      intro x
      change (hquotient'.orbitRelQuotientDiffeomorph hlocal)
        (cylinderAntipodalQuotientDiffeomorph.symm
          (realProjectivePlaneQuotientMap x.1, x.2)) = cover x
      rw [cylinderAntipodalQuotientDiffeomorph_symm_apply]
      exact hquotient'.orbitRelQuotientDiffeomorph_apply hlocal x
    let d := cylinderAntipodalQuotientDiffeomorph.trans e
    have hd : ∀ x, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap x) = cover x := he
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      solitonModelCovering_cylinderAntipodalQuotient d hd
    refine ⟨hantipodal.1, e, he, ?_, ?_⟩
    · have hleft : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e) cylinderAntipodalQuotientDiffeomorph =
            cylinderAntipodalQuotientMetric := by
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans]
        exact hpres.1
      exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hleft).symm.trans
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
          cylinderAntipodalQuotientDiffeomorph_pullbackMetric)
    · intro x
      have hf := hpres.2 (cylinderAntipodalQuotientDiffeomorph.symm x)
      change f (e (cylinderAntipodalQuotientDiffeomorph
        (cylinderAntipodalQuotientDiffeomorph.symm x))) = _ at hf
      rw [Diffeomorph.apply_symm_apply] at hf
      exact hf.trans (cylinderAntipodalQuotientDiffeomorph_potential x)
  · right
    right
    have hquotient' : IsQuotientCoveringMap cover DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup :=
      (IsQuotientCoveringMap.subgroup_congr
        cover (Equiv.Perm
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))
        (coveringDeckGroup cover) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup
        hdiagonal.1).mp hquotient
    let e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N :=
      cylinderDiagonalQuotientDiffeomorph.symm.trans
        (hquotient'.orbitRelQuotientDiffeomorph hlocal)
    have he : ∀ x, e (cylinderDiagonalQuotientDiffeomorph
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x := by
      intro x
      change (hquotient'.orbitRelQuotientDiffeomorph hlocal)
        (cylinderDiagonalQuotientDiffeomorph.symm
          (cylinderDiagonalQuotientDiffeomorph
            (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x))) = cover x
      rw [Diffeomorph.symm_apply_apply]
      exact hquotient'.orbitRelQuotientDiffeomorph_apply hlocal x
    let d := cylinderDiagonalQuotientDiffeomorph.trans e
    have hd : ∀ x, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) = cover x := he
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      solitonModelCovering_cylinderDiagonalQuotient d hd
    exact ⟨hdiagonal.1, e, he, hpres⟩

theorem solitonModelCovering_roundThreeCylinder_target_diffeomorph_trichotomy
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        ∀ x, e x = cover x) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        ∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        ∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) := by
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hπ with
    ⟨hgroup, e, he, _, _⟩ | ⟨hgroup, e, he, _, _⟩ | ⟨hgroup, e, he, _, _⟩
  · exact Or.inl ⟨hgroup, e, he⟩
  · exact Or.inr (Or.inl ⟨hgroup, e, he⟩)
  · exact Or.inr (Or.inr ⟨hgroup, e, he⟩)

theorem solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover)
    (hΩ : ∃ Ω : DifferentialForm J N 3, ∀ x, Ω x ≠ 0) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x) := by
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hπ with
    htrivial | hantipodal | hdiagonal
  · exact Or.inl htrivial
  · exfalso
    rcases hΩ with ⟨Ω, hΩ⟩
    have hpull : ∃ β : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real))
        (RealProjectivePlane × Real) 3, ∀ x, β x ≠ 0 := by
      refine ⟨DifferentialForm.pullback hantipodal.2.choose
        hantipodal.2.choose.contMDiff Ω, ?_⟩
      intro x
      exact DifferentialForm.pullback_ne_zero Ω hantipodal.2.choose
        hantipodal.2.choose.contMDiff x (hΩ _)
          (hantipodal.2.choose.mfderivToContinuousLinearEquiv (by simp) x).surjective
    exact not_exists_nonvanishing_realProjectivePlane_prod_real_top_form hpull
  · exact Or.inr hdiagonal

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

private theorem cylinder_exists_nonvanishing_top_form :
    ∃ Ω : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real))
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) 3, ∀ x, Ω x ≠ 0 := by
  obtain ⟨Ω, hΩ⟩ := exists_nonvanishing_cylinderDiagonalQuotient_top_form
  refine ⟨DifferentialForm.pullback DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff Ω, fun x => ?_⟩
  exact DifferentialForm.pullback_ne_zero Ω DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff x (hΩ _)
    (DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective

theorem solitonModelCovering_roundThreeCylinder_exists_nonvanishing_top_form_iff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) ↔
      coveringDeckGroup cover ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup := by
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hcover with
    ⟨hgroup, e, _, _, _⟩ | ⟨hgroup, e, _, _, _⟩ | ⟨hgroup, e, _, _, _⟩
  · have horient := (e.exists_nonvanishing_differentialForm_iff 3).mp
      cylinder_exists_nonvanishing_top_form
    exact iff_of_true horient (hgroup ▸ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_bot.symm)
  · have hnon : ¬ ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0 := by
      intro hΩ
      exact not_exists_nonvanishing_realProjectivePlane_prod_real_top_form
        ((e.exists_nonvanishing_differentialForm_iff 3).mpr hΩ)
    exact iff_of_false hnon (by rw [hgroup]; simp)
  · have horient := (e.exists_nonvanishing_differentialForm_iff 3).mp
      exists_nonvanishing_puncturedRealProjectiveThreeSpace_top_form
    exact iff_of_true horient (hgroup ▸ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_cylinderDiagonalGroup.symm)

end Orientation

end DifferentialGeometry.Geometry
