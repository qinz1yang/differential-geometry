module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

def continuousLinearChart (W : Set H) (κ : H →L[ℝ] E) (φ : E → H) (O : Set H) (r : ℝ)
    (hO : IsOpen O) (hφc : ContinuousOn φ (ball 0 r))
    (hφ : ∀ b ∈ ball (0 : E) r, φ b ∈ W ∩ O ∧ κ (φ b) = b)
    (hκ : ∀ y ∈ W ∩ O, κ y ∈ ball (0 : E) r ∧ φ (κ y) = y) (y₀ : W) :
    OpenPartialHomeomorph W E := by
  classical
  let inv : E → W := fun b => if hb : b ∈ ball (0 : E) r then ⟨φ b, (hφ b hb).1.1⟩ else y₀
  refine
    { toFun := fun y => κ y.1
      invFun := inv
      source := Subtype.val ⁻¹' O
      target := ball (0 : E) r
      map_source' := fun y hy => (hκ y.1 ⟨y.2, hy⟩).1
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hO.preimage continuous_subtype_val
      open_target := isOpen_ball
      continuousOn_toFun := (κ.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := ?_ }
  · intro b hb
    change (inv b).1 ∈ O
    simp only [inv, dite_eq_left hb]
    exact (hφ b hb).1.2
  · intro y hy
    have h := hκ y.1 ⟨y.2, hy⟩
    apply Subtype.ext
    simp only [inv, dite_eq_left h.1]
    exact h.2
  · intro b hb
    simp only [inv, dite_eq_left hb]
    exact (hφ b hb).2
  · rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    have hc : Continuous (fun z : ball (0 : E) r => φ z.1) := by
      apply continuousOn_univ.mp
      exact hφc.comp continuous_subtype_val.continuousOn (fun z _ => z.2)
    apply hc.congr
    intro z
    have hv : inv z.1 = ⟨φ z.1, (hφ z.1 z.2).1.1⟩ := dite_eq_left z.2
    exact (congrArg Subtype.val hv).symm

section Chart

variable (W : Set H) (κ : H →L[ℝ] E) (φ : E → H) (O : Set H) (r : ℝ) (hO : IsOpen O)
  (hφc : ContinuousOn φ (ball 0 r)) (hφ : ∀ b ∈ ball (0 : E) r, φ b ∈ W ∩ O ∧ κ (φ b) = b)
  (hκ : ∀ y ∈ W ∩ O, κ y ∈ ball (0 : E) r ∧ φ (κ y) = y) (y₀ : W)

theorem continuousLinearChart_apply (y : W) :
    continuousLinearChart W κ φ O r hO hφc hφ hκ y₀ y = κ y.1 :=
  rfl

theorem continuousLinearChart_symm_val {b : E} (hb : b ∈ ball (0 : E) r) :
    ((continuousLinearChart W κ φ O r hO hφc hφ hκ y₀).symm b : H) = φ b := by
  classical
  change ((if hb : b ∈ ball (0 : E) r then (⟨φ b, (hφ b hb).1.1⟩ : W) else y₀) : W).1 = φ b
  rw [dite_eq_left hb]

end Chart

variable {ι : Type*}

def continuousLinearChartIndex (W : Set H) (O : ι → Set H) (hcov : W ⊆ ⋃ i, O i) (y : W) : ι :=
  Classical.choose (mem_iUnion.mp (hcov y.2))

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem mem_continuousLinearChartIndex (W : Set H) (O : ι → Set H) (hcov : W ⊆ ⋃ i, O i) (y : W) :
    y.1 ∈ O (continuousLinearChartIndex W O hcov y) :=
  Classical.choose_spec (mem_iUnion.mp (hcov y.2))

def continuousLinearChartAt (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (y : W) : OpenPartialHomeomorph W E :=
  continuousLinearChart W (κ (continuousLinearChartIndex W O hcov y)) (φ (continuousLinearChartIndex W O hcov y))
    (O (continuousLinearChartIndex W O hcov y)) r (hO _) (hφs _).continuousOn (hφ _) (hκ _) y

theorem continuousLinearChartAt_symm_val (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H)
    (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (y : W) {b : E} (hb : b ∈ ball (0 : E) r) :
    ((continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov y).symm b : H) =
      φ (continuousLinearChartIndex W O hcov y) b :=
  continuousLinearChart_symm_val _ _ _ _ _ _ _ _ _ _ hb

@[reducible]
def continuousLinearChartedSpace (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) : ChartedSpace E W where
  atlas := range (continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov)
  chartAt := continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov
  mem_chart_source y := mem_continuousLinearChartIndex W O hcov y
  chart_mem_atlas y := ⟨y, rfl⟩

theorem continuousLinearIsManifold (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    IsManifold 𝓘(ℝ, E) ∞ W := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  refine { toHasGroupoid := ?_ }
  apply hasGroupoid_of_pregroupoid (contDiffPregroupoid ∞ 𝓘(ℝ, E))
  rintro c c' ⟨x, rfl⟩ ⟨y, rfl⟩
  change ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ _ ∘ (𝓘(ℝ, E)).symm) _
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine ((κ (continuousLinearChartIndex W O hcov y)).contDiff.comp_contDiffOn
    ((hφs (continuousLinearChartIndex W O hcov x)).mono fun b hb => hb.1)).congr fun b hb => ?_
  exact congrArg (κ (continuousLinearChartIndex W O hcov y))
    (continuousLinearChartAt_symm_val W κ φ O r hO hφs hφ hκ hcov x hb.1)

theorem contMDiff_subtypeVal_of_continuousLinearChart (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H)
    (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (Subtype.val : W → H) := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, H) ∞
    (Subtype.val ∘ (continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov x).symm)
    ((continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov x) x)
  have hc : ContDiffOn ℝ ∞
      (Subtype.val ∘ (continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov x).symm) (ball 0 r) :=
    (hφs (continuousLinearChartIndex W O hcov x)).congr fun b hb =>
      continuousLinearChartAt_symm_val W κ φ O r hO hφs hφ hκ hcov x hb
  exact hc.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
    ((continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov x).map_source (mem_chart_source E x)))

theorem mfderiv_subtypeVal_injective_of_continuousLinearChart (W : Set H) (κ : ι → H →L[ℝ] E)
    (φ : ι → E → H) (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i))
    (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (x : W) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) x) := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  let _ : IsManifold 𝓘(ℝ, E) ∞ W := continuousLinearIsManifold W κ φ O r hO hφs hφ hκ hcov
  let c := chartAt E x
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
  have hci := hcd.mfderiv_injective (mem_chart_source E x)
  let gk : H → E := κ (continuousLinearChartIndex W O hcov x)
  have hgd : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, E) gk (x : H) :=
    (κ (continuousLinearChartIndex W O hcov x)).differentiableAt.mdifferentiableAt
  have hid := ((contMDiff_subtypeVal_of_continuousLinearChart W κ φ O r hO hφs hφ hκ hcov) x).mdifferentiableAt
    (by simp)
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x =
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) gk (x : H)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) x) :=
    mfderiv_comp x hgd hid
  intro u v huv
  apply hci
  rw [hd]
  exact congrArg (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) gk (x : H)) huv

end DifferentialGeometry.Topology.Manifold
