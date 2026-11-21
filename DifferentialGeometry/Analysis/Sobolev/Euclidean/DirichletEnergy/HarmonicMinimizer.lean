module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.IsLUB
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.RayleighBasics
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.RayleighEulerLagrange
public import DifferentialGeometry.Analysis.InnerProductSpace.Variation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.WeakLowerSemicontinuity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Affine
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.WeakGradient
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare

@[expose] public section

section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

omit [NeZero d] in
private def affineWitness {u b : E → ℝ}
    (hb : DeGiorgi.MemW1pWitness 2 b Ω)
    (hd : DeGiorgi.MemW1pWitness 2 (fun x => u x - b x) Ω) :
    DeGiorgi.MemW1pWitness 2 u Ω where
  memLp := by
    convert hd.memLp.add hb.memLp using 1
    funext x
    exact (sub_add_cancel (u x) (b x)).symm
  weakGrad := (hd.add hb).weakGrad
  weakGrad_component_memLp := (hd.add hb).weakGrad_component_memLp
  isWeakGrad := by simpa only [sub_add_cancel] using (hd.add hb).isWeakGrad

omit [NeZero d] in
private theorem gradLpOfWitness_eq (hΩ : IsOpen Ω)
    {u : E → ℝ} (h₁ h₂ : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.gradLpOfWitness h₁ = DeGiorgi.gradLpOfWitness h₂ := by
  have hcoord (i : Fin d) : (fun x => h₁.weakGrad x i) =ᵐ[volume.restrict Ω]
      (fun x => h₂.weakGrad x i) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (h₁.isWeakGrad i) (h₂.isWeakGrad i)
      ((h₁.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((h₂.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, h₁.weakGrad_memLp.coeFn_toLp,
    h₂.weakGrad_memLp.coeFn_toLp] with x hx h₁x h₂x
  change h₁.weakGrad_memLp.toLp h₁.weakGrad x = h₂.weakGrad_memLp.toLp h₂.weakGrad x
  rw [h₁x, h₂x]
  exact PiLp.ext hx

private theorem affine_energy_compactness
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    (u : ℕ → E → EuclideanSpace ℝ ι)
    (hu : ∀ i n, DeGiorgi.MemW01p 2 (fun x => u n x i - b x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (huK : ∀ n, ∀ᵐ x ∂volume.restrict Ω, u n x ∈ K)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ∑ i, ‖DeGiorgi.gradLpOfWitness
      (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : E → EuclideanSpace ℝ ι)
      (hv : ∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω),
      StrictMono φ ∧ (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) ∧
      ∀ i (z : Y), Tendsto (fun n => inner ℝ
        (DeGiorgi.gradLpOfWitness (Classical.choose (hu i (φ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (Classical.choose (hv i).2)) z)) := by
  classical
  let R (i : ι) := C + 1 + ‖DeGiorgi.gradLpOfWitness (hb i)‖
  have hgrad (i : ι) (n : ℕ) :
      ‖DeGiorgi.gradLpOfWitness (Classical.choose (hu i n).2)‖ ≤ R i := by
    have hsq : ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ^ 2 ≤ C :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb j) (Classical.choose (hu j n).2))‖)
        (Finset.mem_univ i)).trans (hbound n)
    have hnorm : ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ≤ C + 1 := by
      nlinarith [norm_nonneg (DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2)))]
    have heq := gradLpOfWitness_eq_add_of_sub hΩ
      (affineWitness (hb i) (Classical.choose (hu i n).2)) (hb i)
      (Classical.choose (hu i n).2)
    have hsub : DeGiorgi.gradLpOfWitness (Classical.choose (hu i n).2) =
        DeGiorgi.gradLpOfWitness (affineWitness (hb i) (Classical.choose (hu i n).2)) -
          DeGiorgi.gradLpOfWitness (hb i) := by rw [heq, add_sub_cancel_right]
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add hnorm le_rfl)
  let S (i : ι) := P * R i + (d : ℝ) * R i
  have hR (i : ι) : 0 ≤ R i := by dsimp only [R]; positivity
  have hfun (i : ι) (n : ℕ) : eLpNorm (fun x => u n x i - b x i) 2
      (volume.restrict Ω) ≤ ENNReal.ofReal (S i) := by
    have hp := (hpoinc _ (hu i n)).trans (mul_le_mul_of_nonneg_left (hgrad i n) hP)
    rw [Lp.norm_toLp] at hp
    calc
      _ = ENNReal.ofReal (eLpNorm (fun x => u n x i - b x i) 2
          (volume.restrict Ω)).toReal :=
        (ENNReal.ofReal_toReal (hu i n).1.1.eLpNorm_lt_top.ne).symm
      _ ≤ ENNReal.ofReal (P * R i) := ENNReal.ofReal_le_ofReal hp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hR i)))
  have hsum (i : ι) (n : ℕ) : (∑ j : Fin d, eLpNorm
      (fun x => (Classical.choose (hu i n).2).weakGrad x j) 2 (volume.restrict Ω)) ≤
      ENNReal.ofReal (S i) :=
    (gradient_coordinate_sum_le _).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hgrad i n) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hP (hR i)))))
  obtain ⟨φ, v, hφ, hvLp, hv, hlim, _, hvK⟩ :=
    Analysis.Sobolev.rellich_kondrachov_of_sub_memW01p
      hΩ hΩb u b (MemLp.of_eval_piLp fun i => (hb i).memLp) hu S hfun hsum hK huK
  have hcoord (i : ι) : Tendsto (fun n => eLpNorm
      (fun x => (u (φ n) x i - b x i) - (v x i - b x i)) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le)
    intro n
    apply eLpNorm_mono_ae
      (((hu i (φ n)).1.1.sub (hv i).1.1).aestronglyMeasurable)
    filter_upwards with x
    change ‖(u (φ n) x i - b x i) - (v x i - b x i)‖ ≤ ‖u (φ n) x - v x‖
    have heq : (u (φ n) x i - b x i) - (v x i - b x i) = (u (φ n) x - v x) i := by
      simp only [PiLp.sub_apply]
      ring
    rw [heq]
    exact PiLp.norm_apply_le _ i
  obtain ⟨σ, hσ, hweak⟩ := exists_subseq_tendsto_inner_gradients hΩ
    (fun i n x => u (φ n) x i - b x i) (fun i x => v x i - b x i)
    (fun i n => hu i (φ n)) (fun i => Classical.choose (hv i).2) R
    (fun i n => hgrad i (φ n)) hcoord
  exact ⟨φ ∘ σ, v, hv, hφ.comp hσ, hvK, hweak⟩

theorem exists_dirichlet_energy_minimizer_of_poincare
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ‖DeGiorgi.gradLpOfWitness (hu i)‖ ^ 2) ≤
              ∑ i, ‖DeGiorgi.gradLpOfWitness (hv i)‖ ^ 2 := by
  classical
  let A := {u : E → EuclideanSpace ℝ ι |
    (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K}
  let energy (u : A) : ℝ := ∑ i, ‖DeGiorgi.gradLpOfWitness
    (affineWitness (hb i) (Classical.choose (u.property.1 i).2))‖ ^ 2
  have hA : Nonempty A := by
    obtain ⟨u, hu, huK⟩ := hne
    exact ⟨u, hu, huK⟩
  have hEnonneg (u : A) : 0 ≤ energy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEne : (range energy).Nonempty := Set.range_nonempty energy
  have hEbelow : BddBelow (range energy) := ⟨0, by rintro _ ⟨u, rfl⟩; exact hEnonneg u⟩
  obtain ⟨e, heanti, helim, hemem⟩ := exists_seq_tendsto_sInf hEne hEbelow
  choose u hue using hemem
  let maps (n : ℕ) : E → EuclideanSpace ℝ ι := u n
  let hu (i : ι) (n : ℕ) := (u n).property.1 i
  have hbound (n : ℕ) : energy (u n) ≤ e 0 := by rw [hue]; exact heanti (Nat.zero_le n)
  have he0 : 0 ≤ e 0 := (hue 0) ▸ hEnonneg (u 0)
  obtain ⟨φ, v, hv, hφ, hvK, hweak⟩ := affine_energy_compactness hΩ hΩb hb hP hpoinc
    maps hu hK (fun n => (u n).property.2) he0 hbound
  let hvm (i : ι) := affineWitness (hb i) (Classical.choose (hv i).2)
  have hlsc := sum_norm_gradLpOfWitness_sq_le_liminf_of_weak_sub hΩ
    (fun i n => affineWitness (hb i) (Classical.choose (hu i (φ n)).2))
    hvm hb (fun i n => Classical.choose (hu i (φ n)).2)
    (fun i => Classical.choose (hv i).2) (fun n => hbound (φ n)) hweak
  have henergy : Tendsto (fun n => energy (u (φ n))) atTop (𝓝 (sInf (range energy))) := by
    have heq : (fun n => energy (u (φ n))) = (fun n => e (φ n)) := by
      funext n
      exact hue (φ n)
    rw [heq]
    exact helim.comp hφ.tendsto_atTop
  have hmin : (∑ i, ‖DeGiorgi.gradLpOfWitness (hvm i)‖ ^ 2) ≤ sInf (range energy) := by
    exact hlsc.trans_eq henergy.liminf_eq
  refine ⟨v, hv, hvK, hvm, ?_⟩
  intro w hw hwK hwm
  let wa : A := ⟨w, hw, hwK⟩
  have hwa : sInf (range energy) ≤ energy wa := csInf_le hEbelow (mem_range_self wa)
  have heq : energy wa = ∑ i, ‖DeGiorgi.gradLpOfWitness (hwm i)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [gradLpOfWitness_eq hΩ
      (affineWitness (hb i) (Classical.choose (wa.property.1 i).2)) (hwm i)]
  exact hmin.trans (hwa.trans_eq heq)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_dirichlet_integral_minimizer_of_poincare
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
  obtain ⟨u, hu0, huK, hu, hmin⟩ := exists_dirichlet_energy_minimizer_of_poincare
    hΩ hΩb (fun i => (hb i).someWitness) hP hpoinc hK hne
  refine ⟨u, hu0, huK, hu, ?_⟩
  intro v hv0 hvK hv
  simpa only [norm_gradLpOfWitness_sq_eq_integral] using hmin v hv0 hvK hv

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_dirichlet_integral_minimizer
    {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨P, hP, hpc⟩ := exists_poincare_constant hd hΩ hΩb
  have hpc' : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖ := by
    intro f hf
    exact hpc hf (Classical.choose hf.2)
  exact exists_dirichlet_integral_minimizer_of_poincare hΩ hΩb
    (hb := hb) hP hpc' hK hne

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

theorem integral_inner_weakGrad_smoothGrad_eq_zero_of_minimizer
    (hΩ : IsOpen Ω) {u b : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hu0 : DeGiorgi.MemW01p 2 (fun x => u x - b x) Ω)
    (hmin : ∀ (v : E → ℝ), DeGiorgi.MemW01p 2 (fun x => v x - b x) Ω →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        (∫ x in Ω, ‖hu.weakGrad x‖ ^ 2) ≤ ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  let hφw := DeGiorgi.smoothTestWitness hΩ hφ
  have hvariation (t : ℝ) : DeGiorgi.MemW01p 2
      (fun x => (u x + t * φ x) - b x) Ω := by
    have hv := hu0.add ((DeGiorgi.smoothTest_memH01 hΩ hφ).smul t)
    have heq : (fun x => (u x - b x) + t * φ x) =
        (fun x => (u x + t * φ x) - b x) := by funext x; ring
    exact heq ▸ hv
  have hnorm (t : ℝ) : ‖DeGiorgi.gradLpOfWitness hu‖ ^ 2 ≤
      ‖DeGiorgi.gradLpOfWitness hu + t • DeGiorgi.gradLpOfWitness hφw‖ ^ 2 := by
    rw [← gradLp_add_smul, norm_gradLpOfWitness_sq_eq_integral,
      norm_gradLpOfWitness_sq_eq_integral]
    exact hmin _ (hvariation t) (hu.add (hφw.smul t))
  have hz := DifferentialGeometry.Analysis.InnerProductSpace.inner_eq_zero_of_forall_norm_sq_le_norm_add_smul _ _ hnorm
  have heq : inner ℝ (DeGiorgi.gradLpOfWitness hu) (DeGiorgi.gradLpOfWitness hφw) =
      ∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x) := by
    change (∫ x in Ω, inner ℝ (DeGiorgi.gradLpOfWitness hu x)
      (DeGiorgi.gradLpOfWitness hφw x)) = _
    apply integral_congr_ae
    filter_upwards [hu.weakGrad_memLp.coeFn_toLp, hφw.weakGrad_memLp.coeFn_toLp]
      with x hx hφx
    change inner ℝ (hu.weakGrad_memLp.toLp _ x) (hφw.weakGrad_memLp.toLp _ x) = _
    rw [hx, hφx]
    rfl
  exact heq.symm.trans hz

theorem integral_inner_weakGrad_smoothGrad_eq_zero_of_dirichlet_minimizer
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω)
    {u b : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    (hu0 : ∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω)
    (hmin : ∀ (v : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
      ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
        (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
          ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2)
    (i : ι) {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, inner ℝ ((hu i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  classical
  apply integral_inner_weakGrad_smoothGrad_eq_zero_of_minimizer hΩ (hu i) (hu0 i) _ hφ
  intro v hv0 hv
  let w : E → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (Function.update (WithLp.ofLp (u x)) i (v x))
  have hw0 (j : ι) : DeGiorgi.MemW01p 2 (fun x => w x j - b x j) Ω := by
    by_cases hji : j = i
    · subst j
      simpa only [w, PiLp.toLp_apply, Function.update_self] using hv0
    · simpa only [w, PiLp.toLp_apply, Function.update_of_ne hji] using hu0 j
  let hw (j : ι) : DeGiorgi.MemW1pWitness 2 (fun x => w x j) Ω :=
    { memLp := by
        by_cases hji : j = i
        · subst j
          simpa only [w, PiLp.toLp_apply, Function.update_self] using hv.memLp
        · simpa only [w, PiLp.toLp_apply, Function.update_of_ne hji] using (hu j).memLp
      weakGrad := if j = i then hv.weakGrad else (hu j).weakGrad
      weakGrad_component_memLp := by
        intro k
        split
        · exact hv.weakGrad_component_memLp k
        · exact (hu j).weakGrad_component_memLp k
      isWeakGrad := by
        by_cases hji : j = i
        · subst j
          simpa only [ite_eq_left rfl, ite_true, w, PiLp.toLp_apply, Function.update_self]
            using hv.isWeakGrad
        · simpa only [ite_eq_right hji, w, PiLp.toLp_apply, Function.update_of_ne hji]
            using (hu j).isWeakGrad }
  have hm := hmin w hw0 hw
  have heq (j : ι) : (∫ x in Ω, ‖(hw j).weakGrad x‖ ^ 2) =
      if j = i then ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2
      else ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2 := by
    by_cases hji : j = i <;> simp only [hw, hji, ite_true, ite_false]
  simp_rw [heq] at hm
  have hsum : (∑ j, if j = i then ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2
      else ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2) =
      (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) +
        ∑ j ∈ Finset.univ.erase i, ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · exact ite_eq_left rfl
    · apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hsum] at hm
  have hsumU := Finset.add_sum_erase Finset.univ
    (fun j => ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2) (Finset.mem_univ i)
  rw [← hsumU] at hm
  exact (add_le_add_iff_right _).mp hm

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_weakly_harmonic_dirichlet_minimizer
    {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        (∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2) ∧
        ∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
          (∫ x in Ω, inner ℝ ((hu i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  let _ : NeZero d := ⟨by omega⟩
  have hb0 (i : ι) : DeGiorgi.MemW01p 2 (fun x => b x i - b x i) Ω := by
    simpa only [sub_self] using
      DeGiorgi.smoothTest_memH01 hΩ (DeGiorgi.IsSmoothTestOn.zero (Ω := Ω))
  obtain ⟨u, hu0, _, hu, hmin⟩ := exists_dirichlet_integral_minimizer hd hΩ hΩb hb
    (K := Set.univ) isClosed_univ ⟨b, hb0, Filter.Eventually.of_forall fun _ => mem_univ _⟩
  have hmin' : ∀ (v : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
      ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
        (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
          ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
    intro v hv0 hv
    exact hmin v hv0 (Filter.Eventually.of_forall fun _ => mem_univ _) hv
  exact ⟨u, hu0, hu, hmin', fun i φ hφ =>
    integral_inner_weakGrad_smoothGrad_eq_zero_of_dirichlet_minimizer hΩ hu hu0 hmin' i hφ⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
