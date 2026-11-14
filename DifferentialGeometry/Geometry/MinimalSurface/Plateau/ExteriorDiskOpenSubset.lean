module

public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskAttainment
public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskPhase

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry Set
open DifferentialGeometry.Geometry.MinimalSurface
open scoped Manifold ContDiff

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T3Space X]

omit [IsManifold (𝓡 3) ∞ X] in
theorem isExteriorSpanningDisk_comp_of_open_target
    {W : Set X} {γ : freeLoop X} (U : TopologicalSpace.Opens X) {q : C(closedDisk, U)}
    {σ : C(loopCircle, loopCircle)}
    (htrace : diskTrace ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) = γ.comp σ)
    (hfront : range γ ⊆ frontier W)
    (hrange : range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ W)
    (hint : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z ∈ interior W)
    (hinj : Function.Injective q) {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) :
    isExteriorSpanningDisk W (γ.comp σ)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) := by
  refine ⟨htrace, ?_, ?_, hrange, hint, Subtype.val ∘ Q, ?_, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    exact hfront (mem_range_self (σ θ))
  · have hi : Function.Injective ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) :=
      Subtype.val_injective.comp hinj
    exact (((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q).continuous.isClosedEmbedding
      hi).isEmbedding
  · exact hQ.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val
  · intro z hz
    rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℂ)) (J := 𝓡 3) U Q z]
    exact hrank z hz

theorem exists_attaining_exteriorDisk_of_open_target
    (g : SmoothRiemannianMetric (𝓡 3) X) (U : TopologicalSpace.Opens X)
    (G : SmoothRiemannianMetric (𝓡 3) U) {W : Set X} (hWU : W ⊆ (U : Set X))
    (hmetric : ∀ x : U, (x : X) ∈ W → G.inner x = (g.restrictOpen U).inner x)
    {γ : freeLoop X} {γU : freeLoop U} {q : C(closedDisk, U)}
    (hγU : (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp γU = γ)
    (hsm : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (hfront : range γ ⊆ frontier W) (hMor : IsMorreyDisk G γU q)
    (hrange : range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ W)
    (hint : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z ∈ interior W)
    (hweak : DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q))
    (hinj : Function.Injective q) {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) :
    ∃ e : C(closedDisk, X), isExteriorSpanningDisk W γ e ∧
      riemannianDiskArea g e = leastExteriorDiskArea g W γ ∧
      0 < leastExteriorDiskArea g W γ := by
  obtain ⟨σ, hσ, htr⟩ := hweak
  have hu := isExteriorSpanningDisk_comp_of_open_target U htr hfront hrange hint hinj hQ hrank
  obtain ⟨_, _, φ, _, _, _, _, hexact, _, harea⟩ :=
    hu.exists_exact_trace_of_weakly_monotone_phase hγ hσ
  have huW : ∀ z : closedDisk, (q z : X) ∈ W := fun z => hrange (mem_range_self z)
  subst hγU
  exact ⟨_, hexact, isExteriorSpanningDisk.attains_positive_leastExteriorDiskArea_of_morrey_open
    g U G hWU hmetric hMor hsm huW hexact (harea g)⟩

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
