module

public import DifferentialGeometry.Topology.Circle.ContMDiff
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.FundamentalGroup.TorusDiffeomorphMatrix

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
universe u

def linearTorusMap (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus) : Torus :=
  (x.1 ^ A 0 0 * x.2 ^ A 0 1, x.1 ^ A 1 0 * x.2 ^ A 1 1)

theorem contMDiff_linearTorusMap (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContMDiff torusModel torusModel ∞ (linearTorusMap A) :=
  (((Circle.contMDiff_zpow _).comp contMDiff_fst).mul ((Circle.contMDiff_zpow _).comp
    contMDiff_snd)).prodMk (((Circle.contMDiff_zpow _).comp contMDiff_fst).mul
    ((Circle.contMDiff_zpow _).comp contMDiff_snd))

theorem linearTorusMap_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus) :
    linearTorusMap (A * B) x = linearTorusMap A (linearTorusMap B x) := by
  obtain ⟨u, v⟩ := x
  simp only [linearTorusMap, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul, zpow_add]
  refine Prod.ext ?_ ?_ <;>
    simp only [mul_comm (B _ _) (A _ _)] <;> exact mul_mul_mul_comm _ _ _ _

theorem linearTorusMap_one (x : Torus) : linearTorusMap 1 x = x := by
  simp [linearTorusMap]

def linearTorusDiffeomorph (A : GL (Fin 2) ℤ) : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus where
  toFun := linearTorusMap A
  invFun := linearTorusMap ↑A⁻¹
  left_inv x := by rw [← linearTorusMap_mul, Units.inv_mul, linearTorusMap_one]
  right_inv x := by rw [← linearTorusMap_mul, Units.mul_inv, linearTorusMap_one]
  contMDiff_toFun := contMDiff_linearTorusMap A
  contMDiff_invFun := contMDiff_linearTorusMap _

theorem linearTorusDiffeomorph_torusBase (A : GL (Fin 2) ℤ) :
    linearTorusDiffeomorph A DehnFilling.torusBase = DehnFilling.torusBase := by
  change linearTorusMap A DehnFilling.torusBase = DehnFilling.torusBase
  simp [linearTorusMap]

theorem linearTorusDiffeomorph_mul (A B : GL (Fin 2) ℤ) :
    linearTorusDiffeomorph (A * B) = (linearTorusDiffeomorph B).trans (linearTorusDiffeomorph A) :=
  Diffeomorph.ext fun x => linearTorusMap_mul A B x

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def IsotopicDiffeomorph (φ ψ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∃ F : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M => F q.1 q.2) ∧
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M => (F q.1).symm q.2) ∧ F 0 = φ ∧ F 1 = ψ

namespace IsotopicDiffeomorph

protected theorem refl (φ : M ≃ₘ⟮I, I⟯ M) : IsotopicDiffeomorph φ φ :=
  ⟨fun _ => φ, φ.contMDiff.comp contMDiff_snd, φ.symm.contMDiff.comp contMDiff_snd, rfl, rfl⟩

protected theorem symm {φ ψ : M ≃ₘ⟮I, I⟯ M} (h : IsotopicDiffeomorph φ ψ) : IsotopicDiffeomorph ψ φ := by
  obtain ⟨F, hF, hF', h0, h1⟩ := h
  have hr : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (fun q : ℝ × M => (1 - q.1, q.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  exact ⟨fun t => F (1 - t), hF.comp hr, hF'.comp hr, by simpa using h1, by simpa using h0⟩

protected theorem trans {φ ψ χ : M ≃ₘ⟮I, I⟯ M} (h : IsotopicDiffeomorph φ ψ)
    (h' : IsotopicDiffeomorph ψ χ) : IsotopicDiffeomorph φ χ := by
  obtain ⟨F, hF, hF', h0, h1⟩ := h
  obtain ⟨G, hG, hG', h0', h1'⟩ := h'
  refine ⟨fun t => (F t).trans (ψ.symm.trans (G t)),
    hG.comp (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp hF)),
    hF'.comp (contMDiff_fst.prodMk (ψ.contMDiff.comp hG')), ?_, ?_⟩ <;>
    ext x <;> simp [h0, h1, h0', h1']

end IsotopicDiffeomorph

end Isotopy

private theorem changeBasepoint_trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (γ : Path x y) (δ : Path y z) (g : FundamentalGroup X z) :
    fundamentalGroupChangeBasepoint (γ.trans δ) g =
      fundamentalGroupChangeBasepoint γ (fundamentalGroupChangeBasepoint δ g) := by
  have hq : ∀ {a b : X} (q : Path a b),
      (⟦q⟧ : Path.Homotopic.Quotient a b) = Path.Homotopic.Quotient.mk q := fun _ => rfl
  simp only [fundamentalGroupChangeBasepoint_apply, hq, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  apply CategoryTheory.End.ext
  dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, FundamentalGroup.toPath,
    FundamentalGroup.toArrow]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

theorem torusAut_eq_of_homotopy {f g : C(Torus, Torus)} (F : f.Homotopy g) :
    DehnFilling.torusAut f = DehnFilling.torusAut g := by
  refine MonoidHom.ext fun p => ?_
  rw [DehnFilling.torusAut_eq g ((PathConnectedSpace.somePath DehnFilling.torusBase (f DehnFilling.torusBase)).trans
    (F.evalAt DehnFilling.torusBase))]
  change fundamentalGroupChangeBasepoint _ (FundamentalGroup.map f DehnFilling.torusBase p) =
    fundamentalGroupChangeBasepoint _ (FundamentalGroup.map g DehnFilling.torusBase p)
  rw [changeBasepoint_trans, ← DifferentialGeometry.Topology.homotopy_track f g F DehnFilling.torusBase]
  rfl

theorem torusMatrix_eq_of_isotopic {φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus}
    (h : IsotopicDiffeomorph φ ψ) : DehnFilling.torusMatrix φ = DehnFilling.torusMatrix ψ := by
  obtain ⟨F, hF, -, h0, h1⟩ := h
  rw [DehnFilling.torusMatrix, DehnFilling.torusMatrix, DehnFilling.torusMapMatrix, DehnFilling.torusMapMatrix, torusAut_eq_of_homotopy
    (g := ⟨ψ, ψ.continuous⟩)
    { toFun := fun p : unitInterval × Torus => F p.1 p.2
      continuous_toFun := hF.continuous.comp (continuous_subtype_val.prodMap continuous_id)
      map_zero_left := fun x => by simp [h0]
      map_one_left := fun x => by simp [h1] }]

theorem torusUnit_eq_of_isotopic {φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus}
    (h : IsotopicDiffeomorph φ ψ) : torusUnit φ = torusUnit ψ :=
  Units.ext (torusMatrix_eq_of_isotopic h)

theorem delta_smul_of_isotopic {φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus}
    (h : IsotopicDiffeomorph φ ψ) (a b : DehnFilling.PrimitiveSlope) :
    DehnFilling.PrimitiveSlope.delta (torusUnit φ • a) (torusUnit ψ • b) = DehnFilling.PrimitiveSlope.delta a b := by
  rw [torusUnit_eq_of_isotopic h, DehnFilling.PrimitiveSlope.delta_smul]

def TorusMatrixLinear : Prop :=
  ∀ A : GL (Fin 2) ℤ, DehnFilling.torusMatrix (linearTorusDiffeomorph A) = A

def TorusMappingClassLinear : Prop :=
  ∀ φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus,
    IsotopicDiffeomorph φ (linearTorusDiffeomorph (torusUnit φ))

theorem torusUnit_surjective (h : TorusMatrixLinear) : Function.Surjective torusUnit :=
  fun A => ⟨linearTorusDiffeomorph A, Units.ext (h A)⟩

theorem isotopic_iff_torusMatrix_eq_of_torusMappingClassLinear (h : TorusMappingClassLinear)
    {φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus} :
    IsotopicDiffeomorph φ ψ ↔ DehnFilling.torusMatrix φ = DehnFilling.torusMatrix ψ := by
  refine ⟨torusMatrix_eq_of_isotopic, fun hm => ?_⟩
  have hu : torusUnit φ = torusUnit ψ := Units.ext hm
  exact (h φ).trans (hu ▸ (h ψ).symm)

def annulusModel : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

def pantsModel : Set ℂ := {z | ‖z‖ ≤ 4 ∧ 1 ≤ ‖z - 2‖ ∧ 1 ≤ ‖z + 2‖}

def mobiusPoint (z : Circle) (t : unitInterval) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + (2 * t - 1) * (z : ℂ).re) * ((z : ℂ) ^ 2).re,
    (2 + (2 * t - 1) * (z : ℂ).re) * ((z : ℂ) ^ 2).im, (2 * t - 1) * (z : ℂ).im]

def mobiusModel : Set (EuclideanSpace ℝ (Fin 3)) := Set.range (Function.uncurry mobiusPoint)

def mobiusDeck (p : (Circle × unitInterval) × Circle) : (Circle × unitInterval) × Circle :=
  ((-p.1.1, unitInterval.symm p.1.2), p.2⁻¹)

def IsModelEmbedding {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Geometrization.GraphPresentation.CompactSurface.{u})
    (e : B.Carrier → F) (S : Set F) : Prop :=
  ContMDiff (Geometrization.GraphPresentation.SurfaceModel.model B.kind) 𝓘(ℝ, F) ∞ e ∧ Function.Injective e ∧
    (∀ x, Function.Injective (mfderiv (Geometrization.GraphPresentation.SurfaceModel.model B.kind) 𝓘(ℝ, F) e x)) ∧
    Set.range e = S

def IsPlanarElementary (B : Geometrization.GraphPresentation.CompactSurface.{u}) : Prop :=
  ∃ e : B.Carrier → ℂ, IsModelEmbedding B e (Metric.closedBall (0 : ℂ) 1) ∨ IsModelEmbedding B e annulusModel ∨
    IsModelEmbedding B e pantsModel

def IsElementarySurface (B : Geometrization.GraphPresentation.CompactSurface.{u}) : Prop :=
  IsPlanarElementary B ∨
    ∃ e : B.Carrier → EuclideanSpace ℝ (Fin 3), IsModelEmbedding B e mobiusModel

def IsTwistedChart {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}
    (F : Geometrization.GraphPresentation.CircleFibration C U) (e : F.base.Carrier → EuclideanSpace ℝ (Fin 3))
    (Ψ : (Circle × unitInterval) × Circle → U) : Prop :=
  ContMDiff (((𝓡 1).prod (𝓡∂ 1)).prod (𝓡 1)) C.model ∞ Ψ ∧ Function.Surjective Ψ ∧
    (∀ p q, Ψ p = Ψ q ↔ q = p ∨ q = mobiusDeck p) ∧
    (∀ p, Function.Injective (mfderiv (((𝓡 1).prod (𝓡∂ 1)).prod (𝓡 1)) C.model Ψ p)) ∧
    ∀ p, e (F.projection (Ψ p)) = mobiusPoint p.1.1 p.1.2

def CircleBundlesOverElementarySurfacesStandard : Prop :=
  ∀ (C : CompactCarrier.{u}) (U : TopologicalSpace.Opens C.Carrier) (F : Geometrization.GraphPresentation.CircleFibration C U),
    (IsPlanarElementary F.base →
      ∃ Φ : U ≃ₘ⟮C.model, (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind).prod (𝓡 1)⟯ F.base.Carrier × Circle,
        ∀ x, (Φ x).1 = F.projection x) ∧
    ∀ e : F.base.Carrier → EuclideanSpace ℝ (Fin 3), IsModelEmbedding F.base e mobiusModel →
      ∃ Ψ : (Circle × unitInterval) × Circle → U, IsTwistedChart F e Ψ

structure ElementaryDecomposition (B : Geometrization.GraphPresentation.CompactSurface.{u}) where
  count : ℕ
  piece : Fin count → Geometrization.GraphPresentation.CompactSurface.{u}
  elementary : ∀ j, IsElementarySurface (piece j)
  inclusion : (j : Fin count) → (piece j).Carrier → B.Carrier
  smooth : ∀ j, ContMDiff (Geometrization.GraphPresentation.SurfaceModel.model (piece j).kind) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) ∞
    (inclusion j)
  immersion : ∀ j x, Function.Injective
    (mfderiv (Geometrization.GraphPresentation.SurfaceModel.model (piece j).kind) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) (inclusion j) x)
  injective : ∀ j, Function.Injective (inclusion j)
  covers : ∀ b, ∃ j x, inclusion j x = b
  glued : ∀ j k x y, j ≠ k → inclusion j x = inclusion k y →
    (Geometrization.GraphPresentation.SurfaceModel.model (piece j).kind).IsBoundaryPoint x ∧
      (Geometrization.GraphPresentation.SurfaceModel.model (piece k).kind).IsBoundaryPoint y ∧
      (Geometrization.GraphPresentation.SurfaceModel.model B.kind).IsInteriorPoint (inclusion j x)
  at_most_two : ∀ j k l x y z, inclusion j x = inclusion k y → inclusion k y = inclusion l z →
    j = k ∨ k = l ∨ j = l

def CollaredSurfaceDecomposition : Prop :=
  ∀ B : Geometrization.GraphPresentation.CompactSurface.{u}, Nonempty (ElementaryDecomposition B)

def IsEssentialCurve (B : Geometrization.GraphPresentation.CompactSurface.{u})
    (c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) (Circle × ℝ)
      B.Carrier ∞) : Prop :=
  c.source = {p | -1 < p.2 ∧ p.2 < 1} ∧ c.target ⊆ (Geometrization.GraphPresentation.SurfaceModel.model B.kind).interior B.Carrier ∧
    ∃ γ : C(Circle, B.Carrier), (∀ z, γ z = c (z, 0)) ∧
      Function.Injective (FundamentalGroup.map γ 1) ∧
      ∀ δ : C(Circle, B.Carrier), (∀ z, (Geometrization.GraphPresentation.SurfaceModel.model B.kind).IsBoundaryPoint (δ z)) →
        ¬ γ.Homotopic δ

def IsEssentialArc (B : Geometrization.GraphPresentation.CompactSurface.{u}) (a : unitInterval → B.Carrier) : Prop :=
  ContMDiff (𝓡∂ 1) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) ∞ a ∧ Function.Injective a ∧
    (∀ t, Function.Injective (mfderiv (𝓡∂ 1) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) a t)) ∧
    (∀ t, (Geometrization.GraphPresentation.SurfaceModel.model B.kind).IsBoundaryPoint (a t) ↔ t = 0 ∨ t = 1) ∧
    ∀ α δ : Path (a 0) (a 1), ⇑α = a →
      (∀ t, (Geometrization.GraphPresentation.SurfaceModel.model B.kind).IsBoundaryPoint (δ t)) → ¬ α.Homotopic δ

def ExistsEssentialCurveOrArc : Prop :=
  ∀ (B : Geometrization.GraphPresentation.CompactSurface.{u}) (b : B.Carrier),
    (∃ g : FundamentalGroup B.Carrier b, ¬ IsOfFinOrder g) →
      (∃ c, IsEssentialCurve B c) ∨ ∃ a, IsEssentialArc B a

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
