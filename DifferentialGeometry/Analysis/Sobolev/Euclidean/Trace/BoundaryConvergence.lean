module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace.Coordinates

@[expose] public section

noncomputable section

open Filter ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace

open DifferentialGeometry.Topology

theorem tendstoUniformly_diskExtension_boundary_of_tendsto_diskTrace
    {ι A F : Type*} [UniformSpace F] {l : Filter ι}
    {u : ι → C(closedDisk, F)} {η : C(loopCircle, F)}
    (h : Tendsto (fun n => diskTrace (u n)) l (𝓝 η)) (c : A → Circle) :
    TendstoUniformly (fun n x => DifferentialGeometry.Geometry.diskExtension (u n) (c x : ℂ))
      (fun x => η ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (c x))) l := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp h
  let θ : A → loopCircle := fun x =>
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (c x)
  have hb (x : A) : (diskBoundary (θ x) : ℂ) = (c x : ℂ) := by
    change (AddCircle.toCircle (θ x) : ℂ) = (c x : ℂ)
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg (fun z : Circle => (z : ℂ))
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply (c x))
  have hfun : (fun n x => DifferentialGeometry.Geometry.diskExtension (u n) (c x : ℂ)) =
      fun n x => diskTrace (u n) (θ x) := by
    funext n x
    rw [← hb x, DifferentialGeometry.Geometry.diskExtension_coe]
    rfl
  rw [hfun]
  exact hu.comp θ

end DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace

end

noncomputable section

open Filter ContinuousMap Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace

open DifferentialGeometry.Topology

def semicirclePoint (upper : Bool) (x : Icc (-1 : ℝ) 1) : Circle :=
  ⟨⟨x, if upper then Real.sqrt (1 - (x : ℝ) ^ 2) else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
      else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)‖ = 1
    have hsq : 0 ≤ 1 - (x : ℝ) ^ 2 := by nlinarith [x.property.1, x.property.2]
    have he : (‖(⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
        else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)‖) ^ 2 = 1 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul_neg] <;>
        nlinarith [Real.sq_sqrt hsq]
    nlinarith [norm_nonneg (⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
      else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)]⟩

def semicirclePointExtension (upper : Bool) (x : ℝ) : Circle :=
  semicirclePoint upper (projIcc (-1) 1 (by norm_num) x)

def semicircleBoundaryParameter (upper : Bool) (x : ℝ) : loopCircle :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
    (semicirclePointExtension upper x)

theorem tendstoUniformlyOn_diskExtension_semicircle_of_tendsto_diskTrace
    {ι F : Type*} [UniformSpace F] {l : Filter ι}
    {u : ι → C(closedDisk, F)} {η : C(loopCircle, F)}
    (h : Tendsto (fun n => diskTrace (u n)) l (𝓝 η)) (upper : Bool) :
    TendstoUniformlyOn
      (fun n x => DifferentialGeometry.Geometry.diskExtension (u n)
        (⟨x, if upper then Real.sqrt (1 - x ^ 2) else -Real.sqrt (1 - x ^ 2)⟩ : ℂ))
      (fun x => η (semicircleBoundaryParameter upper x)) l (Icc (-1 : ℝ) 1) := by
  have ht := (tendstoUniformly_diskExtension_boundary_of_tendsto_diskTrace h
    (semicirclePointExtension upper)).tendstoUniformlyOn (s := Icc (-1 : ℝ) 1)
  apply ht.congr
  apply Eventually.of_forall
  intro n x hx
  have he : (semicirclePointExtension upper x : ℂ) =
      (⟨x, if upper then Real.sqrt (1 - x ^ 2) else -Real.sqrt (1 - x ^ 2)⟩ : ℂ) := by
    dsimp only [semicirclePointExtension]
    rw [projIcc_of_mem _ hx]
    rfl
  exact congrArg (DifferentialGeometry.Geometry.diskExtension (u n)) he

end DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace

end

section DiskBoundaryBody

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "μV" => volume.restrict (Metric.ball (0 : V) 1)

theorem integral_weakGrad_snd_mul_add_eq_of_tendsto_diskTrace
    (u : ℕ → C(closedDisk, ℝ)) {η : C(loopCircle, ℝ)}
    (htrace : Tendsto (fun n => diskTrace (u n)) atTop (𝓝 η))
    {K : ℕ → ℝ≥0}
    (hLip : ∀ n, LipschitzWith (K n)
      (fun x : V => Geometry.diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
    (hf : ∀ n, DeGiorgi.MemW1pWitness 2
      (fun x : V => Geometry.diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x))
      (Metric.ball (0 : V) 1))
    {v : V → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v (Metric.ball (0 : V) 1))
    (hrep : ∀ n, (fun x => (hf n).weakGrad x 1) =ᵐ[μV]
      (fun x => fderiv ℝ (fun y : V => Geometry.diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) x (EuclideanSpace.single 1 1)))
    (hlim : Tendsto (fun n => eLpNorm (fun x : V => Geometry.diskExtension (u n)
      (Complex.orthonormalBasisOneI.repr.symm x) - v x) 2 μV) atTop (𝓝 0))
    (hweak : ∀ z : Lp V 2 μV,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hf n)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hv) z)))
    {L : ℝ≥0} {g : ℝ × ℝ → ℝ} (hg : LipschitzWith L g) :
    (∫ x in Metric.ball (0 : V) 1,
      hv.weakGrad x 1 * g (euclideanPlaneProdEquiv x) +
        v x * fderiv ℝ g (euclideanPlaneProdEquiv x) (0, 1)) =
      ∫ x in Ioo (-1 : ℝ) 1,
        η (Sobolev.Euclidean.Trace.semicircleBoundaryParameter true x) * g (x, Real.sqrt (1 - x ^ 2)) -
        η (Sobolev.Euclidean.Trace.semicircleBoundaryParameter false x) * g (x, -Real.sqrt (1 - x ^ 2)) := by
  have he (p : ℝ × ℝ) :
      Complex.orthonormalBasisOneI.repr.symm (euclideanPlaneProdEquiv.symm p) =
        (⟨p.1, p.2⟩ : ℂ) := by
    apply Complex.equivRealProdCLM.injective
    change euclideanPlaneProdEquiv (euclideanPlaneProdEquiv.symm p) = p
    exact euclideanPlaneProdEquiv.apply_symm_apply p
  refine integral_weakGrad_snd_mul_add_eq_boundary_of_tendsto_disk hLip hf hv hrep hlim hweak
    ?_ ?_ hg
  · simpa only [he, Bool.false_eq_true, ↓reduceIte] using
      Sobolev.Euclidean.Trace.tendstoUniformlyOn_diskExtension_semicircle_of_tendsto_diskTrace htrace false
  · simpa only [he, ↓reduceIte] using
      Sobolev.Euclidean.Trace.tendstoUniformlyOn_diskExtension_semicircle_of_tendsto_diskTrace htrace true

end DifferentialGeometry.Analysis

end

noncomputable section

open MeasureTheory Set Filter ContinuousMap
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "μV" => volume.restrict (Metric.ball (0 : V) 1)

theorem integral_weakGrad_snd_mul_add_eq_of_tendsto_scalar_diskTrace
    {W : Type*} [TopologicalSpace W]
    (P : C(W, ℝ)) (u : ℕ → C(closedDisk, W))
    {η : C(loopCircle, W)} (htrace : Tendsto (fun n => diskTrace (u n)) atTop (𝓝 η))
    {K : ℕ → ℝ≥0}
    (hLip : ∀ n, LipschitzWith (K n) (fun x : V =>
      Geometry.diskExtension (P.comp (u n)) (Complex.orthonormalBasisOneI.repr.symm x)))
    (hf : ∀ n, DeGiorgi.MemW1pWitness 2
      (fun x : V => Geometry.diskExtension (P.comp (u n))
        (Complex.orthonormalBasisOneI.repr.symm x)) (Metric.ball (0 : V) 1))
    {v : V → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v (Metric.ball (0 : V) 1))
    (hrep : ∀ n, (fun x => (hf n).weakGrad x 1) =ᵐ[μV]
      (fun x => fderiv ℝ (fun y : V => Geometry.diskExtension (P.comp (u n))
        (Complex.orthonormalBasisOneI.repr.symm y)) x (EuclideanSpace.single 1 1)))
    (hlim : Tendsto (fun n => eLpNorm (fun x : V =>
      Geometry.diskExtension (P.comp (u n)) (Complex.orthonormalBasisOneI.repr.symm x) - v x) 2 μV)
      atTop (𝓝 0))
    (hweak : ∀ z : Lp V 2 μV,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hf n)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hv) z)))
    {L : ℝ≥0} {g : ℝ × ℝ → ℝ} (hg : LipschitzWith L g) :
    (∫ x in Metric.ball (0 : V) 1,
      hv.weakGrad x 1 * g (euclideanPlaneProdEquiv x) +
        v x * fderiv ℝ g (euclideanPlaneProdEquiv x) (0, 1)) =
      ∫ x in Ioo (-1 : ℝ) 1,
        P (η (Sobolev.Euclidean.Trace.semicircleBoundaryParameter true x)) * g (x, Real.sqrt (1 - x ^ 2)) -
        P (η (Sobolev.Euclidean.Trace.semicircleBoundaryParameter false x)) * g (x, -Real.sqrt (1 - x ^ 2)) := by
  have htrace' : Tendsto (fun n => diskTrace (P.comp (u n))) atTop (𝓝 (P.comp η)) :=
    ((continuous_postcomp P).tendsto η).comp htrace
  exact integral_weakGrad_snd_mul_add_eq_of_tendsto_diskTrace
    (fun n => P.comp (u n)) htrace' hLip hf hv hrep hlim hweak hg

end DifferentialGeometry.Analysis

end
end DiskBoundaryBody
