module

public import DifferentialGeometry.Geometry.Exponential.Flat.EuclideanDeck
public import DifferentialGeometry.Geometry.Exponential.Flat.InvariantAxisCoordinate
public import DifferentialGeometry.Geometry.Exponential.Flat.PlaneFibre
public import DifferentialGeometry.Geometry.Exponential.Flat.AffineTorusAction
public import DifferentialGeometry.Geometry.Exponential.Flat.CentralDeckLattice
public import DifferentialGeometry.Geometry.Exponential.Flat.CentralDeckAxis
public import DifferentialGeometry.Geometry.Exponential.Flat.OrderThreeLineHolonomy
public import DifferentialGeometry.Geometry.Exponential.Flat.OrderSixHolonomy
public import DifferentialGeometry.Geometry.Exponential.Flat.SixElementHolonomy
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import DifferentialGeometry.Geometry.Exponential.Flat.AffineTranslations
public import DifferentialGeometry.Geometry.Exponential.Flat.AffinePrimitiveCharacter
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleRaw
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusCoords
public import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Tactic
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Geometry.Exponential.Flat

public section

noncomputable section

open Set Module Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

local notation "E3" => EuclideanSpace ℝ (Fin 3)
open DifferentialGeometry.Geometry.Exponential.Flat
open DifferentialGeometry.Geometry.Exponential.Flat

theorem rawGraphPresentation_of_invariantAxisDeck (Q : ConnectedClosedOrientedManifold 3)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → Q.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) (hs : Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G,
      0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (q : E3) (hq : q ≠ 0) (hfix : ∀ γ : G, γ.val.linearIsometryEquiv q = q) :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
  obtain ⟨b, hb, hfinite⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  let instQuotient : Finite (G ⧸ affineTranslationKernel G) := hfinite
  let instLinear : Finite (affineLinearHom.comp G.subtype).range :=
    Finite.of_equiv (G ⧸ affineTranslationKernel G)
      (QuotientGroup.quotientKerEquivRange (affineLinearHom.comp G.subtype)).toEquiv
  obtain ⟨ell, hel, hlin, hint, hintL⟩ :=
    exists_invariantAxis_integerCovector G b hb q hq hfix
  obtain ⟨a, ha, honto, hker, hinc, hprimitive⟩ :=
    DifferentialGeometry.Geometry.Exponential.exists_primitive_affine_covector G ell hel hlin hint
      (affineTranslationModule_span_eq_top G hdisc hcov hfree)
  have hscaled (γ : G) (v : E3) :
      (a • ell) (γ.val.linearIsometryEquiv v) = (a • ell) v := by
    simp only [smul_apply, smul_eq_mul, hlin]
  have hzero (γ : G) (hz : (a • ell) (γ.val 0) = 0) (x : E3) :
      γ.val x = x + γ.val 0 := by
    by_cases he : γ = 1
    · simp [he]
    · exact affine_translation_of_zero_coordinate (by simp) (a • ell) honto γ.val
        (hscaled γ) hz (hdet γ) (hfree γ he) x
  have hcoords (i : Fin (finrank ℝ E3)) : ∃ m : ℤ, (a • ell) (b i) = m := by
    have hbi : b i ∈ affineTranslationModule G := hb ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hinc ⟨AffineIsometryEquiv.constVAdd ℝ E3 (b i), hbi⟩
    change (a • ell) (b i + 0) = m at hm
    exact ⟨m, by simpa only [add_zero] using hm⟩
  obtain ⟨c, hc⟩ := exists_integerHyperplane_basis (by simp) b (a • ell) honto hcoords
  have hplane : Submodule.span ℤ (range c) =
      ZLattice.comap ℝ (affineTranslationModule G) (a • ell).toLinearMap.ker.subtype := by
    rw [← hb]
    exact hc
  obtain ⟨F, f, hF, hdF, he, hr, hvalue⟩ :=
    exists_torusFibre_of_primitiveDeckCoordinate Q G p hp hs hrel (a • ell)
      honto hscaled hinc hprimitive hzero c hplane
  exact GraphManifold.exists_rawGraphPresentation_of_torusBundle (Geometrization.carrier Q)
    (GraphManifold.closedCarrier_boundary_eq_empty Q) F hF hdF f he hr

theorem rawGraphPresentation_of_centralDeck (Q : ConnectedClosedOrientedManifold 3)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → Q.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) (hs : Function.Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G,
      0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (g : G) (hg : g ≠ 1) (hc : g ∈ Subgroup.center G) :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
  obtain ⟨q, h⟩ := exists_centralDeck_fixedVector G hfree g hg hc
  exact rawGraphPresentation_of_invariantAxisDeck Q G p hp hs hrel hdisc hcov
    hfree hdet q h.1 h.2

theorem exists_torusFibre_of_cyclicDeck (Q : ConnectedClosedOrientedManifold 3)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → Q.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) (hs : Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G,
      0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hcyclic : IsCyclic (affineLinearHom.comp G.subtype).range) :
    ∃ (ell : E3 →L[ℝ] ℝ) (F : Q.Carrier → Circle) (f : Torus → Q.Carrier),
      Surjective ell ∧ (∀ m : ℤ, ∃ γ : G, ell (γ.val 0) = m) ∧
      ContMDiff (𝓡 3) (𝓡 1) ∞ F ∧ (∀ z, Surjective (mfderiv (𝓡 3) (𝓡 1) F z)) ∧
      IsSmoothEmbedding torusModel (𝓡 3) ∞ f ∧ range f = F ⁻¹' {1} ∧
      (∀ x, F (p x) = AddCircle.diffeomorphCircle (ell x : AddCircle (1 : ℝ))) ∧
      Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
  obtain ⟨ell, hel, hlin, hint, hk⟩ := exists_cyclicDeck_planeCoordinate
    (by simp) G hdisc hcov hfree hdet hcyclic
  obtain ⟨a, ha, hel', _hker, hint', hprim⟩ := DifferentialGeometry.Geometry.Exponential.exists_primitive_affine_covector G ell hel hlin
    hint (affineTranslationModule_span_eq_top G hdisc hcov hfree)
  let ell' := a • ell
  have hlin' (γ : G) (v : E3) : ell' (γ.val.linearIsometryEquiv v) = ell' v := by
    change a * ell (γ.val.linearIsometryEquiv v) = a * ell v
    rw [hlin]
  have hk' (γ : G) (hz : ell' (γ.val 0) = 0) (x : E3) :
      γ.val x = x + γ.val 0 := by
    have hz' : ell (γ.val 0) = 0 := by
      change a * ell (γ.val 0) = 0 at hz
      exact (mul_eq_zero.mp hz).resolve_left ha
    exact hk γ hz' x
  obtain ⟨b, hb, _hf⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  have hintb (i : Fin (finrank ℝ E3)) : ∃ m : ℤ, ell' (b i) = m := by
    have hbi : b i ∈ affineTranslationModule G := by
      rw [← hb]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hint' ⟨AffineIsometryEquiv.constVAdd ℝ E3 (b i), hbi⟩
    exact ⟨m, by simpa [ell'] using hm⟩
  obtain ⟨c, hc⟩ := exists_integerHyperplane_basis (by simp) b ell' hel' hintb
  rw [hb] at hc
  obtain ⟨F, f, hF, hdF, he, hr, hFp⟩ :=
    exists_torusFibre_of_primitiveDeckCoordinate Q G p hp hs hrel ell' hel' hlin' hint'
      hprim hk' c hc
  refine ⟨ell', F, f, hel', hprim, hF, hdF, he, hr, hFp, ?_⟩
  exact GraphManifold.exists_rawGraphPresentation_of_torusBundle (Geometrization.carrier Q)
    (GraphManifold.closedCarrier_boundary_eq_empty Q) F hF hdF f he hr

theorem rawGraphPresentation_of_cyclicAffineCover
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G,
      0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hcyclic : IsCyclic (affineLinearHom.comp G.subtype).range) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨Q, d, _hdo⟩ := exists_closedModel_of_boundary_eq_empty W hboundary
  have hp' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (d ∘ p) := by
    intro x
    exact (hp x).comp (𝓡 3) Q.Carrier (d.isLocalDiffeomorph (p x))
  have hs' : Surjective (d ∘ p) := d.surjective.comp hs
  have hr' (x y : E3) : (d ∘ p) x = (d ∘ p) y ↔ ∃ γ : G, γ.val x = y :=
    d.injective.eq_iff.trans (hrel x y)
  obtain ⟨_ell, _F, _f, _hel, _hprim, _hF, _hdF, _he, _hr, _hFp, hRaw⟩ :=
    exists_torusFibre_of_cyclicDeck Q G (d ∘ p) hp' hs' hr' hdisc hcov hfree hdet hcyclic
  obtain ⟨A⟩ := hRaw
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph A d.symm

theorem rawGraphPresentation_of_orderThreeNormalizerDeck
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Function.Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearMap)
    (g : G) (hg3 : g.val.linearIsometryEquiv ^ 3 = 1)
    (hgn : g.val.linearIsometryEquiv ≠ 1)
    (hc : ∀ γ : G, γ.val.linearIsometryEquiv * g.val.linearIsometryEquiv *
      γ.val.linearIsometryEquiv⁻¹ = g.val.linearIsometryEquiv ∨
      γ.val.linearIsometryEquiv * g.val.linearIsometryEquiv *
        γ.val.linearIsometryEquiv⁻¹ = g.val.linearIsometryEquiv⁻¹) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨b, hb, hf⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  let instQuotient : Finite (G ⧸ affineTranslationKernel G) := hf
  let instLinear : Finite (affineLinearHom.comp G.subtype).range :=
    Finite.of_equiv (G ⧸ affineTranslationKernel G)
      (QuotientGroup.quotientKerEquivRange (affineLinearHom.comp G.subtype)).toEquiv
  have hdim : finrank ℝ E3 = 3 := by simp
  let e : Fin (finrank ℝ E3) ≃ Fin 3 := Equiv.cast (congrArg Fin hdim)
  have hb' : Submodule.span ℤ (range (b.reindex e)) = affineTranslationModule G := by
    rw [b.range_reindex e]
    exact hb
  have hcyclic := affineFree_orderThree_normalizerHolonomy_isCyclic G (b.reindex e)
    hb' hfree hdet g hg3 hgn hc
  exact rawGraphPresentation_of_cyclicAffineCover W hboundary G p hp hs hrel
    hdisc hcov hfree hdet hcyclic

theorem rawGraphPresentation_of_orderSixNormalizerDeck
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Function.Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearMap)
    (g : G) (ho : orderOf g.val.linearIsometryEquiv = 6)
    (hc : ∀ γ : G, γ.val.linearIsometryEquiv * g.val.linearIsometryEquiv *
      γ.val.linearIsometryEquiv⁻¹ = g.val.linearIsometryEquiv ∨
      γ.val.linearIsometryEquiv * g.val.linearIsometryEquiv *
        γ.val.linearIsometryEquiv⁻¹ = g.val.linearIsometryEquiv⁻¹) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨h3, hn⟩ := orderSix_square_cube_nontrivial g.val.linearIsometryEquiv ho
  have hsq : (g ^ 2).val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ 2 :=
    map_pow (affineLinearHom.comp G.subtype) g 2
  have h3' : (g ^ 2).val.linearIsometryEquiv ^ 3 = 1 := by rw [hsq]; exact h3
  have hn' : (g ^ 2).val.linearIsometryEquiv ≠ 1 := by rw [hsq]; exact hn
  have hcs (γ : G) : γ.val.linearIsometryEquiv * (g ^ 2).val.linearIsometryEquiv *
      γ.val.linearIsometryEquiv⁻¹ = (g ^ 2).val.linearIsometryEquiv ∨
      γ.val.linearIsometryEquiv * (g ^ 2).val.linearIsometryEquiv *
        γ.val.linearIsometryEquiv⁻¹ = (g ^ 2).val.linearIsometryEquiv⁻¹ := by
    rw [hsq]
    exact inverseNormalizer_square γ.val.linearIsometryEquiv g.val.linearIsometryEquiv (hc γ)
  exact rawGraphPresentation_of_orderThreeNormalizerDeck W hboundary G p hp hs hrel
    hdisc hcov hfree hdet (g ^ 2) h3' hn' hcs

theorem rawGraphPresentation_of_sixElementDeck
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Function.Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearMap)
    (hc : Nat.card (affineLinearHom.comp G.subtype).range = 6) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨b, hb, hf⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  let instQuotient : Finite (G ⧸ affineTranslationKernel G) := hf
  let instLinear : Finite (affineLinearHom.comp G.subtype).range :=
    Finite.of_equiv (G ⧸ affineTranslationKernel G)
      (QuotientGroup.quotientKerEquivRange (affineLinearHom.comp G.subtype)).toEquiv
  have hdim : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let e : Fin (finrank ℝ E3) ≃ Fin 3 := finCongr hdim
  have hb' : Submodule.span ℤ (range (b.reindex e)) = affineTranslationModule G := by
    rw [b.range_reindex e]
    exact hb
  have hcyclic := affineFree_card_six_holonomy_isCyclic G (b.reindex e)
    hb' hfree hdet hc
  exact rawGraphPresentation_of_cyclicAffineCover W hboundary G p hp hs hrel
    hdisc hcov hfree hdet hcyclic

theorem nonempty_rawGraphPresentation_of_closedTorusCoordinates
    (Q : ConnectedClosedOrientedManifold.{u} 3)
    (e : Q.Carrier ≃ₘ⟮𝓡 3, torusModel.prod (𝓡 1)⟯ (Torus × Circle)) :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
  let p : Q.Carrier → Circle := fun x => (e x).2
  let i : Torus → Torus × Circle := fun t => (t, 1)
  let f : Torus → Q.Carrier := e.symm ∘ i
  have hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p := contMDiff_snd.comp e.contMDiff
  have hsub : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 1) p x) := by
    intro x
    obtain ⟨D, hD⟩ := e.isInvertible_mfderiv (by simp) (x := x)
    change Surjective (mfderiv (𝓡 3) (𝓡 1) (Prod.snd ∘ e) x)
    rw [mfderiv_comp x mdifferentiableAt_snd (e.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_snd, ← hD]
    intro v
    refine ⟨D.symm (0, v), ?_⟩
    change (D (D.symm (0, v))).2 = v
    exact congrArg Prod.snd (D.apply_symm_apply (0, v))
  have hi : ContMDiff torusModel (torusModel.prod (𝓡 1)) ∞ i :=
    contMDiff_id.prodMk contMDiff_const
  have himm : IsImmersion torusModel (torusModel.prod (𝓡 1)) ∞ i := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp) hi
    intro t v w hvw
    have hf : MDifferentiableAt torusModel torusModel (id : Torus → Torus) t :=
      mdifferentiableAt_id
    have hc : MDifferentiableAt torusModel (𝓡 1) (fun t : Torus => (1 : Circle)) t :=
      mdifferentiableAt_const
    change mfderiv torusModel (torusModel.prod (𝓡 1)) (fun t : Torus => (id t, 1)) t v =
      mfderiv torusModel (torusModel.prod (𝓡 1)) (fun t : Torus => (id t, 1)) t w at hvw
    rw [mfderiv_prodMk hf hc, mfderiv_id, mfderiv_const] at hvw
    exact congrArg Prod.fst hvw
  have hf : IsSmoothEmbedding torusModel (𝓡 3) ∞ f := by
    refine ⟨himm.isLocalDiffeomorphOn_comp_of_ne_zero ?_ (by simp), ?_⟩
    · exact fun y => e.symm.isLocalDiffeomorph y.val
    · exact e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : Circle))
  have hr : range f = p ⁻¹' {1} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change (e (e.symm (t, 1))).2 = 1
      rw [e.apply_symm_apply]
    · intro hx
      change (e x).2 = 1 at hx
      refine ⟨(e x).1, ?_⟩
      change e.symm ((e x).1, 1) = x
      rw [← hx, e.symm_apply_apply]
  exact GraphManifold.exists_rawGraphPresentation_of_torusBundle (Geometrization.carrier Q)
    (GraphManifold.closedCarrier_boundary_eq_empty Q) p hp hsub f hf hr

theorem nonempty_rawGraphPresentation_of_torusCoordinates
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (e : W.Carrier ≃ₘ⟮W.model, torusModel.prod (𝓡 1)⟯ (Torus × Circle)) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨Q, d, hd⟩ := exists_closedModel_of_boundary_eq_empty W hboundary
  obtain ⟨G⟩ := nonempty_rawGraphPresentation_of_closedTorusCoordinates Q (d.symm.trans e)
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph G d.symm

theorem rawGraphPresentation_of_periodicEuclideanCover
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3) → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ m : Fin 3 → ℤ, y - x = ∑ i, m i • b i) :
    Nonempty (GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨e, he⟩ := DifferentialGeometry.Geometry.Exponential.Flat.exists_diffeomorph_torus_of_periodicCover W b p hp hs hrel
  exact nonempty_rawGraphPresentation_of_torusCoordinates W hboundary e

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
