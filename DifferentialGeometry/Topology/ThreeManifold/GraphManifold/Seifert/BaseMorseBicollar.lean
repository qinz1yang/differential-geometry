module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BaseMorse
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.Morse.RegularLevel.Bicollar
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Metric Function Bundle
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem exists_flow_of_tsupport_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (Y : (x : M) → TangentSpace I x)
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (hYc : IsCompact (tsupport Y)) (hYint : ∀ x ∈ tsupport Y, I.IsInteriorPoint x) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ t (Φ s x) = Φ (s + t) x) ∧
      ∀ x, IsMIntegralCurve (fun t => Φ t x) Y := by
  classical
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞ (by simp) (M := M)
  have hzero (x : M) (hx : x ∉ U) : x ∉ tsupport Y := fun h => hx (hYint x h)
  rcases isEmpty_or_nonempty U with hU | hU
  · refine ⟨fun _ x => x, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun x => ?_⟩
    exact isMIntegralCurve_const
      (image_eq_zero_of_notMem_tsupport (hzero x fun h => hU.false ⟨x, h⟩))
  let _ : ChartedSpace E U := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  have _ : IsManifold 𝓘(ℝ, E) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold I ∞
  let ι : PartialDiffeomorph 𝓘(ℝ, E) I U M ∞ :=
    ((DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)).symm
      ).toPartialDiffeomorph.trans
      (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hU)
  have hιs (z : U) : z ∈ ι.source := ⟨mem_univ _, mem_univ _⟩
  have hιapply (z : U) : ι z = z.val := rfl
  let YU : (y : U) → TangentSpace 𝓘(ℝ, E) y := VectorField.mpullback 𝓘(ℝ, E) I ι Y
  have hYU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨y, YU y⟩ : TangentBundle 𝓘(ℝ, E) U)) := by
    have h := DifferentialGeometry.VectorField.contMDiffOn_mpullback_partialDiffeomorph ι
      (m := ∞) (by simp) (V := Y) hY.contMDiffOn
    intro y
    exact (h y (hιs y)).contMDiffAt (ι.open_source.mem_nhds (hιs y))
  have hrel (y : U) : mfderiv 𝓘(ℝ, E) I ι y (YU y) = Y y.val := by
    let e := (ι.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (hιs y)).mfderivToContinuousLinearEquiv
      (by simp)
    have he : (e : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace I (ι y)) =
        mfderiv 𝓘(ℝ, E) I ι y := rfl
    change mfderiv 𝓘(ℝ, E) I ι y ((mfderiv 𝓘(ℝ, E) I ι y).inverse (Y (ι y))) = Y y.val
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  have hYU0 (y : U) (hy : y.val ∉ tsupport Y) : YU y = 0 := by
    change (mfderiv 𝓘(ℝ, E) I ι y).inverse (Y (ι y)) = 0
    rw [hιapply, image_eq_zero_of_notMem_tsupport hy]
    exact ContinuousLinearMap.map_zero _
  have hcompact : IsCompact ((Subtype.val : U → M) ⁻¹' tsupport Y) := by
    refine Subtype.isCompact_iff.mpr ?_
    rw [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hYint x hx⟩, rfl⟩]
    exact hYc
  have hYUc : IsCompact (tsupport YU) := by
    refine hcompact.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun y hy => ?_)
      ((isClosed_tsupport Y).preimage continuous_subtype_val)
    by_contra h
    exact hy (hYU0 y h)
  let Fl := Diffeomorph.compactSupportFlow YU hYU hYUc
  let Φ : ℝ → M → M := fun t x => if hx : x ∈ U then (Fl t ⟨x, hx⟩).val else x
  have hΦU (t : ℝ) (y : U) : Φ t y.val = (Fl t y).val := by
    simp only [Φ, y.2, ↓reduceDIte]
  have hΦn (t : ℝ) (x : M) (hx : x ∉ U) : Φ t x = x := by
    simp only [Φ, hx, ↓reduceDIte]
  refine ⟨Φ, ?_, fun x => ?_, fun s t x => ?_, fun x => ?_⟩
  · rintro ⟨t₀, x₀⟩
    by_cases hx₀ : x₀ ∈ U
    · let σ : M → U := fun x => if hx : x ∈ U then ⟨x, hx⟩ else ⟨x₀, hx₀⟩
      have hσ : ContMDiffAt I 𝓘(ℝ, E) ∞ σ x₀ := by
        have hid : ContMDiff I 𝓘(ℝ, E) ∞ (id : U → U) :=
          DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas I ∞ (M := U)
        have heq : (fun y : U => σ y) = id := funext fun y => by simp [σ, y.2]
        have h : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : U => σ y) ⟨x₀, hx₀⟩ := by
          rw [heq]
          exact hid _
        exact (contMDiffAt_subtype_iff (f := σ)).mp h
      have hval : ContMDiff 𝓘(ℝ, E) I ∞ (Subtype.val : U → M) :=
        DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val I ∞ (by simp)
      have hFl := Diffeomorph.contMDiff_compactSupportFlow YU hYU hYUc
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × M => (p.1, σ p.2)) (t₀, x₀) :=
        contMDiffAt_fst.prodMk
          (ContMDiffAt.comp (x := (t₀, x₀)) (g := σ) (f := Prod.snd) hσ contMDiffAt_snd)
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
          (fun p : ℝ × M => Fl p.1 (σ p.2)) (t₀, x₀) :=
        (hFl (t₀, σ x₀)).comp (t₀, x₀) h1
      have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
          (fun p : ℝ × M => (Fl p.1 (σ p.2)).val) (t₀, x₀) :=
        (hval (Fl t₀ (σ x₀))).comp (t₀, x₀) h2
      refine hcomp.congr_of_eventuallyEq ?_
      have hUo : (U : Set M) ∈ 𝓝 x₀ := U.isOpen.mem_nhds hx₀
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hUo] with p hp
      have hp' : p.2 ∈ U := hp
      have : σ p.2 = ⟨p.2, hp'⟩ := by simp only [σ, hp', ↓reduceDIte]
      rw [this, ← hΦU]
    · have hN : (tsupport Y)ᶜ ∈ 𝓝 x₀ := (isClosed_tsupport Y).isOpen_compl.mem_nhds (hzero x₀ hx₀)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with p hp
      by_cases hpU : p.2 ∈ U
      · rw [show p.2 = (⟨p.2, hpU⟩ : U).val from rfl, hΦU]
        exact congrArg Subtype.val (Diffeomorph.compactSupportFlow_apply_eq_self_of_eq_zero
          YU hYU hYUc (hYU0 ⟨p.2, hpU⟩ hp) p.1)
      · exact hΦn _ _ hpU
  · by_cases hx : x ∈ U
    · rw [show x = (⟨x, hx⟩ : U).val from rfl, hΦU,
        show Fl 0 = Diffeomorph.refl 𝓘(ℝ, E) U ∞ from
          Diffeomorph.compactSupportFlow_zero YU hYU hYUc]
      rfl
    · exact hΦn _ _ hx
  · by_cases hx : x ∈ U
    · rw [show x = (⟨x, hx⟩ : U).val from rfl, hΦU, hΦU, hΦU,
        show Fl (s + t) = (Fl s).trans (Fl t) from
          Diffeomorph.compactSupportFlow_add YU hYU hYUc s t]
      rfl
    · rw [hΦn _ _ hx, hΦn _ _ hx, hΦn _ _ hx]
  · by_cases hx : x ∈ U
    · have hcurve := Diffeomorph.isMIntegralCurve_compactSupportFlow YU hYU hYUc ⟨x, hx⟩
      intro t
      have hd := (hιs (Fl t ⟨x, hx⟩))
      have hι : HasMFDerivAt 𝓘(ℝ, E) I ι (Fl t ⟨x, hx⟩)
          (mfderiv 𝓘(ℝ, E) I ι (Fl t ⟨x, hx⟩)) :=
        (ι.mdifferentiableAt (by simp) hd).hasMFDerivAt
      have h := hι.comp t (hcurve t)
      have hfun : (fun t => Φ t x) = ι ∘ fun t => Fl t ⟨x, hx⟩ := by
        funext s
        exact hΦU s ⟨x, hx⟩
      have hder : (mfderiv 𝓘(ℝ, E) I ι (Fl t ⟨x, hx⟩)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (YU (Fl t ⟨x, hx⟩))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (Y (Fl t ⟨x, hx⟩).val) := by
        ext
        change mfderiv 𝓘(ℝ, E) I ι (Fl t ⟨x, hx⟩) ((1 : ℝ) • YU (Fl t ⟨x, hx⟩)) =
          (1 : ℝ) • Y (Fl t ⟨x, hx⟩).val
        rw [map_smul, hrel]
        rfl
      rw [hfun]
      exact h.congr_mfderiv hder
    · have hc : (fun t => Φ t x) = fun _ => x := funext fun t => hΦn t x hx
      rw [hc]
      exact isMIntegralCurve_const (image_eq_zero_of_notMem_tsupport (hzero x hx))

private theorem eq_affine_of_hasDerivAt {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ)
    {ℓ r κ : ℝ} (hκ : 0 < κ) (hφ1 : ∀ y, |y - ℓ| < r → φ y = κ) {h : ℝ → ℝ}
    (hh : ∀ s, HasDerivAt h (φ (h s)) s) (h0 : |h 0 - ℓ| < r) {s : ℝ}
    (hs : |h 0 + κ * s - ℓ| < r) : h s = h 0 + κ * s :=
  DifferentialGeometry.Analysis.ODE.eq_affine_of_hasDerivAt_of_eventually_eq
    (φ := φ) (h := h) (K := K) (l := ℓ) (r := r) (κ := κ)
    hφ hκ hφ1 hh h0 hs

namespace BaseMorseData

variable {B : CompactSurface.{u}}

theorem mfderiv_ne_zero_of_near_level (D : BaseMorseData B) (i : Fin (D.m + 1)) {x : B.Carrier}
    (hx : |D.f x - D.level i| < 2 * D.κ) :
    mfderiv (SurfaceModel.model B.kind) 𝓘(ℝ, ℝ) D.f x ≠ 0 := by
  intro hz
  have hu := D.field_unit i x hx
  rw [hz] at hu
  have h01 : (0 : ℝ) = 1 := hu
  norm_num at h01

theorem isInteriorPoint_of_near_level (D : BaseMorseData B) (i : Fin (D.m + 1)) {x : B.Carrier}
    (hx : |D.f x - D.level i| < 2 * D.κ) : (SurfaceModel.model B.kind).IsInteriorPoint x := by
  have h0 : D.level 0 ≤ D.level i := D.level_strictMono.monotone (Fin.zero_le i)
  exact D.isInteriorPoint_of_pos (by linarith [(abs_lt.mp hx).1, D.two_κ_lt_level])

theorem exists_levelBicollar (D : BaseMorseData B) (i : Fin (D.m + 1)) {x₀ : B.Carrier}
    (hx₀ : D.f x₀ = D.level i) :
    ∃ c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (SurfaceModel.model B.kind) (Circle × ℝ)
        B.Carrier ∞,
      c.source = {p | -1 < p.2 ∧ p.2 < 1} ∧
      range (fun t => c (t, 0)) = connectedComponentIn (D.f ⁻¹' {D.level i}) x₀ ∧
      (∀ t s, -1 < s → s < 1 → D.f (c (t, s)) = D.level i + D.κ * s) ∧
      ∀ t, IsMIntegralCurveOn (fun s => c (t, s)) (fun x => D.κ • D.field x) (Ioo (-1) 1) := by
  classical
  have hcompact : IsCompact (D.f ⁻¹' {D.level i}) :=
    (isClosed_singleton.preimage D.smooth.continuous).isCompact
  have hint : ∀ x, |D.f x - D.level i| ≤ 2 * D.κ →
      (SurfaceModel.model B.kind).IsInteriorPoint x := by
    intro x hx
    apply D.isInteriorPoint_of_pos
    have hx1 := (abs_le.mp hx).1
    have h2κ : 2 * D.κ < D.level 0 := D.two_κ_lt_level
    have hlev : D.level 0 ≤ D.level i := D.level_strictMono.monotone (Fin.zero_le i)
    linarith
  exact DifferentialGeometry.Topology.Morse.exists_level_bicollar
    (f := D.f) (l := D.level i) (κ := D.κ) (x₀ := x₀) (X := D.field)
    D.smooth D.κ_pos hcompact hint
    (fun x hx => D.mfderiv_ne_zero_of_near_level i (by
      rw [hx, sub_self, abs_zero]
      linarith [D.κ_pos]))
    hx₀ D.field_smooth (fun x hx => D.field_unit i x hx)

end BaseMorseData

end DifferentialGeometry.Topology.ThreeManifold.Seifert
