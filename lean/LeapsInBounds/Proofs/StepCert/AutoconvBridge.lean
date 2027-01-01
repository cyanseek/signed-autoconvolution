module

public import LeapsInBounds.Statements.Autocorrelation
public import LeapsInBounds.Proofs.StepCert.Kronecker
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Analytic Bridge from Discrete Autoconvolution to `LeapsInBounds.AutoconvolutionSupremum`

Proves `LeapsInBounds.AutoconvolutionSupremum.RadicalUpperBound [(p, 1)] q`
from any discrete nonnegative step-function vector `a : ℕ → ℕ` on `N` steps.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.StepCert

open MeasureTheory Set Finset LeapsInBounds.Autocorrelation

/-- The `k`-th step cell `(-1/4 + k * h, -1/4 + (k + 1) * h]`. -/
noncomputable def acCell (h : ℝ) (k : ℕ) : Set ℝ := Ioc (-1 / 4 + k * h) (-1 / 4 + (k + 1) * h)

/-- Unnormalized step function with heights `a i` on `acCell h i` (`i < N`). -/
noncomputable def acStepF (N : ℕ) (a : ℕ → ℕ) (h : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range N, (acCell h i).indicator (fun _ => (a i : ℝ)) x

lemma acCell_meas (h : ℝ) (k : ℕ) : MeasurableSet (acCell h k) := measurableSet_Ioc

lemma vol_acCell (h : ℝ) (k : ℕ) : volume (acCell h k) = ENNReal.ofReal h := by
  rw [acCell, Real.volume_Ioc]; congr 1; ring

lemma acCell_disj {h : ℝ} (hh : 0 < h) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (acCell h k) (acCell h l) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [acCell, Set.mem_Ioc] at hx hx'
  have h1 : (k : ℝ) * h < (l + 1) * h := by linarith
  have h2 : (l : ℝ) * h < (k + 1) * h := by linarith
  have h1' : (k : ℝ) < l + 1 := lt_of_mul_lt_mul_right h1 hh.le
  have h2' : (l : ℝ) < k + 1 := lt_of_mul_lt_mul_right h2 hh.le
  have : k < l + 1 := by exact_mod_cast h1'
  have : l < k + 1 := by exact_mod_cast h2'
  omega

lemma acCell_subset_Icc {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    acCell (1 / (2 * (N : ℝ))) i ⊆ Icc (-1 / 4 : ℝ) (1 / 4) := by
  set h : ℝ := 1 / (2 * (N : ℝ)) with hdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by positivity
  have hNh : (N : ℝ) * h = 1 / 2 := by rw [hdef]; field_simp
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  intro x hx
  simp only [acCell, Set.mem_Ioc, Set.mem_Icc] at hx ⊢
  constructor
  · have : 0 ≤ (i : ℝ) * h := by positivity
    linarith
  · have : ((i : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hi' hh.le
    linarith

lemma acStepF_nonneg (N : ℕ) (a : ℕ → ℕ) (h : ℝ) (x : ℝ) : 0 ≤ acStepF N a h x := by
  apply Finset.sum_nonneg
  intro i _
  apply Set.indicator_nonneg
  intro _ _; positivity

lemma acStepF_meas (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : Measurable (acStepF N a h) := by
  unfold acStepF
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (acCell_meas h i)

lemma acStepF_memLp (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : MemLp (acStepF N a h) 2 := by
  unfold acStepF
  apply memLp_finsetSum
  intro i _
  apply memLp_indicator_const 2 (acCell_meas h i).nullMeasurableSet
  right; rw [vol_acCell]; exact ENNReal.ofReal_ne_top

lemma acStepF_zero_outside {N : ℕ} (hN : 0 < N) (a : ℕ → ℕ) {x : ℝ}
    (hx : x ∉ Icc (-1 / 4 : ℝ) (1 / 4)) :
    acStepF N a (1 / (2 * (N : ℝ))) x = 0 := by
  unfold acStepF
  apply Finset.sum_eq_zero
  intro i hi
  rw [Set.indicator_of_notMem]
  intro hmem
  exact hx (acCell_subset_Icc hN (Finset.mem_range.mp hi) hmem)

lemma acStepF_integral (N : ℕ) (a : ℕ → ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ x, acStepF N a h x = h * (∑ i ∈ range N, (a i : ℝ)) := by
  unfold acStepF
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_const _ (acCell_meas h i), Measure.real, vol_acCell,
        ENNReal.toReal_ofReal hh, smul_eq_mul]
  · intro i _
    rw [integrable_indicator_iff (acCell_meas h i)]
    exact integrableOn_const (by rw [vol_acCell]; exact ENNReal.ofReal_ne_top)

/-- Pairwise overlap set for autoconvolution: `x ∈ acCell h i` and `t - x ∈ acCell h j`. -/
noncomputable def acPairSet (h t : ℝ) (i j : ℕ) : Set ℝ := acCell h i ∩ {x | t - x ∈ acCell h j}

lemma acPairSet_meas (h t : ℝ) (i j : ℕ) : MeasurableSet (acPairSet h t i j) :=
  (acCell_meas h i).inter ((acCell_meas h j).preimage (measurable_const.sub measurable_id))

lemma acPairSet_shift (h t : ℝ) (i j : ℕ) :
    acPairSet h t i j = (fun x => x + (-(i * h))) ⁻¹' acPairSet h t 0 (i + j) := by
  ext x
  simp only [acPairSet, acCell, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma vol_acPairSet (h t : ℝ) (i j : ℕ) :
    volume (acPairSet h t i j) = volume (acPairSet h t 0 (i + j)) := by
  rw [acPairSet_shift, measure_preimage_add_right]

lemma sum_vol_acPairSet {h : ℝ} (hh : 0 < h) (t : ℝ) (K : ℕ) :
    ∑ k ∈ range K, volume (acPairSet h t 0 k) ≤ ENNReal.ofReal h := by
  rw [← measure_biUnion_finset]
  · calc volume (⋃ k ∈ range K, acPairSet h t 0 k) ≤ volume (acCell h 0) := by
          apply measure_mono
          intro x hx
          simp only [mem_iUnion] at hx
          obtain ⟨k, _, hk⟩ := hx
          exact hk.1
      _ = ENNReal.ofReal h := vol_acCell h 0
  · intro k _ l _ hkl
    exact Disjoint.mono (fun _ hx => hx.2) (fun _ hx => hx.2)
      (Disjoint.preimage _ (acCell_disj hh hkl))
  · intro k _; exact acPairSet_meas h t 0 k

lemma acIntegrand_eq (N : ℕ) (a : ℕ → ℕ) (h t x : ℝ) :
    ENNReal.ofReal (acStepF N a h (t - x) * acStepF N a h x)
      = ∑ i ∈ range N, ∑ j ∈ range N,
          ((a i * a j : ℕ) : ENNReal) * (acPairSet h t i j).indicator 1 x := by
  unfold acStepF
  rw [mul_comm, Finset.sum_mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ acCell h i <;> by_cases hy : t - x ∈ acCell h j <;>
        simp [Set.indicator, acPairSet, hx, hy, ENNReal.ofReal_mul]
    · intro j _
      apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity

lemma acStepF_autoconv_le (N : ℕ) (a : ℕ → ℕ) {h : ℝ} (hh : 0 < h) (M : ℕ)
    (hM : ∀ m < 2 * N, conv N a m ≤ M) (t : ℝ) :
    autoconv (acStepF N a h) t ≤ h * M := by
  unfold autoconv
  have hmeas : Measurable fun x => acStepF N a h (t - x) * acStepF N a h x :=
    ((acStepF_meas N a h).comp (measurable_const.sub measurable_id)).mul (acStepF_meas N a h)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg (acStepF_nonneg N a h _) (acStepF_nonneg N a h _))
    hmeas.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simp_rw [acIntegrand_eq]
  rw [lintegral_finsetSum (range N)
    (fun i _ => Finset.measurable_sum _ (fun j _ =>
      (measurable_one.indicator (acPairSet_meas h t i j)).const_mul _))]
  have hL : ∀ i ∈ range N, ∫⁻ x, ∑ j ∈ range N,
        ((a i * a j : ℕ) : ENNReal) * (acPairSet h t i j).indicator 1 x
      = ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * volume (acPairSet h t 0 (i + j)) := by
    intro i _
    rw [lintegral_finsetSum (range N)
      (fun j _ => (measurable_one.indicator (acPairSet_meas h t i j)).const_mul _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_const_mul _ (measurable_one.indicator (acPairSet_meas h t i j)),
      lintegral_indicator_one (acPairSet_meas h t i j), vol_acPairSet]
  rw [Finset.sum_congr rfl hL]
  set L : ℕ → ENNReal := fun k => volume (acPairSet h t 0 k)
  have hre : ∑ i ∈ range N, ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
      = ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k := by
    have h1 : ∀ i ∈ range N, ∀ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
        = ∑ k ∈ range (2 * N), if i + j = k then ((a i * a j : ℕ) : ENNReal) * L k else 0 := by
      intro i hi j hj
      rw [Finset.sum_ite_eq, ite_eq_left (by simp at hi hj ⊢; omega)]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [conv, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hre]
  calc ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k
      ≤ ∑ k ∈ range (2 * N), (M : ENNReal) * L k := by
        apply Finset.sum_le_sum
        intro k hk
        gcongr
        exact_mod_cast hM k (Finset.mem_range.mp hk)
    _ = (M : ENNReal) * ∑ k ∈ range (2 * N), L k := by rw [Finset.mul_sum]
    _ ≤ (M : ENNReal) * ENNReal.ofReal h := by
        gcongr; exact sum_vol_acPairSet hh t _
    _ = ENNReal.ofReal (h * M) := by
        rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_natCast, mul_comm]

lemma radical_rat_eq (p q : ℕ) : LeapsInBounds.radical [(↑p, 1)] q = (p : ℝ) / (q : ℝ) := by
  simp [LeapsInBounds.radical]

/-- **Bridge Theorem for `AutoconvolutionSupremum` (`C1a`)**:
Proves `LeapsInBounds.AutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q`
from a discrete step-function witness `a` with sum `S` and max autoconvolution `≤ M`. -/
theorem autoconvolution_radicalUpperBound_of_steps
    {N M S p q : ℕ} (a : ℕ → ℕ)
    (hN : 0 < N) (hS : 0 < S) (hq : 0 < q)
    (hsum : ∑ i ∈ range N, a i = S)
    (hconv : ∀ m < 2 * N, conv N a m ≤ M)
    (hratio : 2 * N * M * q ≤ p * S ^ 2) :
    LeapsInBounds.AutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q := by
  rw [LeapsInBounds.AutoconvolutionSupremum.RadicalUpperBound, radical_rat_eq]
  set h : ℝ := 1 / (2 * (N : ℝ)) with hdef
  set c : ℝ := (2 * (N : ℝ)) / (S : ℝ) with cdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : 0 < h := by positivity
  have hc : 0 ≤ c := by positivity
  refine ⟨fun x => c * acStepF N a h x, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (acStepF_memLp N a h).const_mul c
  · intro x; exact mul_nonneg hc (acStepF_nonneg N a h x)
  · intro x hx; dsimp only; rw [hdef, acStepF_zero_outside hN a hx, mul_zero]
  · rw [integral_const_mul, acStepF_integral N a hh.le]
    have hsumR : (∑ i ∈ range N, (a i : ℝ)) = (S : ℝ) := by exact_mod_cast hsum
    rw [hsumR, cdef, hdef]
    field_simp
  · intro t
    have haut : autoconv (fun x => c * acStepF N a h x) t
        = c ^ 2 * autoconv (acStepF N a h) t := by
      unfold autoconv
      rw [← integral_const_mul]
      congr 1; ext x; ring
    rw [haut]
    have h1 : autoconv (acStepF N a h) t ≤ h * M := acStepF_autoconv_le N a hh M hconv t
    have h2 : c ^ 2 * autoconv (acStepF N a h) t ≤ c ^ 2 * (h * M) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    have h3 : c ^ 2 * (h * M) = (2 * (N : ℝ) * (M : ℝ)) / (S : ℝ) ^ 2 := by
      rw [cdef, hdef]; field_simp
    have h4 : (2 * (N : ℝ) * (M : ℝ)) / (S : ℝ) ^ 2 ≤ (p : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hqr]
      have : ((2 * N * M * q : ℕ) : ℝ) ≤ ((p * S ^ 2 : ℕ) : ℝ) := by exact_mod_cast hratio
      push_cast at this
      linarith
    exact h2.trans (h3.le.trans h4)

end LeapsInBounds.Proofs.StepCert
