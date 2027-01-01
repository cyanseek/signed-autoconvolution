import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# One-frequency replacement in signed autoconvolution

This file proves the local analytic estimates for the transfer in README.md.
In particular, single_atom is a theorem for arbitrary locally finite positive
measures on a cell. It includes preservation of the selected exponential and
the integrated error bound for all other frequencies. The density assumptions
enter separately in cell_variance and abs_first_moment.

This is a partial formalization. The primary projection tests, the covering
of the tiles, Tomar's external certificate and the global tree argument are
outside this file. There is no theorem here asserting the final C1d bound.

Prepared with OpenAI Codex (GPT-6.3 Astra).
-/

open MeasureTheory Set
open scoped Real ComplexConjugate
noncomputable section
namespace SignedTransfer

set_option maxHeartbeats 1200000

/-- A point on the oriented segment from c to t. -/
def seg (c t s : ℝ) := c + s*(t-c)

def weight (A B c t s : ℝ) : ℝ :=
  (t-c) * Real.exp (A * (t-seg c t s)) * Real.sin (B * (t-seg c t s)) / B

/-- The interpolant at t, based at c. -/
def interp (A B c t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z*c) * (Real.exp (A*(t-c)) : ℂ) *
    ((Real.cos (B*(t-c)) : ℂ) + (z-A)*(Real.sin (B*(t-c)) : ℂ)/B)

def residual (A B c t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z*t) - interp A B c t z

def charPoly (A B : ℝ) (z : ℂ) : ℂ := (z-A)^2+(B:ℂ)^2

private theorem primitive (A B c t : ℝ) (hb : 0 < B) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun u => interp A B (seg c t u) t z)
      (charPoly A B z * ((weight A B c t s:ℂ) * Complex.exp (z*(seg c t s)))) s := by
  have hx : HasDerivAt (seg c t) (t-c) s := by
    simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (t-c)).const_add c)
  have hz := (hx.ofReal_comp.const_mul z).cexp
  have he := (((hx.const_sub t).const_mul A).exp).ofReal_comp
  have h := (hx.const_sub t).const_mul B
  have d := (hz.fun_mul he).fun_mul
    (h.cos.ofReal_comp.add ((h.sin.ofReal_comp.const_mul (z-A)).div_const (B:ℂ)))
  unfold interp charPoly weight
  convert d using 1
  simp only [Pi.add_apply]
  push_cast
  have hn : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

/-- Exact complex remainder, with the orientation incorporated in a real weight. -/
theorem remainder (A B c t : ℝ) (hb : 0 < B) (z : ℂ) :
    residual A B c t z = charPoly A B z *
      ∫ s in (0:ℝ)..1, (weight A B c t s : ℂ)*Complex.exp (z*(seg c t s)) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => primitive A B c t hb z s)
    (Continuous.intervalIntegrable (by unfold weight seg; fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at he
  have ht : interp A B t t z = Complex.exp (z*t) := by simp [interp]
  rw [he]
  simp only [seg,one_mul,add_sub_cancel,zero_mul,add_zero,ht,residual]

private lemma small_sine (B d v : ℝ) (hb : 0 < B) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hs : B*(v*d) ≤ 1) :
    5/6 * v * d^2 ≤ d * Real.sin (B*(v*d)) / B := by
  have h0 : 0 ≤ B*(v*d) := by positivity
  have h1 : 5/6*(B*(v*d)) ≤ Real.sin (B*(v*d)) := by
    have h := pow_le_of_le_one h0 hs (show 3 ≠ 0 by decide)
    linarith only [h,Real.sin_ge_sub_cube h0]
  apply (le_div_iff₀ hb).mpr
  linarith only [mul_le_mul_of_nonneg_left h1 hd]

private lemma both_sine (B d v : ℝ) (hb : 0 < B)
    (hv : 0 ≤ v) (hs : |B*(v*d)| ≤ 1) :
    5/6 * v * d^2 ≤ d * Real.sin (B*(v*d)) / B := by
  rcases le_total 0 d with hd|hd
  · exact small_sine B d v hb hd hv (abs_le.mp hs).2
  · have k := small_sine B (-d) v hb (neg_nonneg.mpr hd) hv
      (by rw [mul_neg,mul_neg];linarith [(abs_le.mp hs).1])
    simpa only [neg_sq, mul_neg, Real.sin_neg, neg_mul, neg_neg] using k

theorem weight_lower {A B c t s : ℝ} (hb : 0 < B)
    (ha : |A*(t-c)| ≤ 1/6) (hw : |B*(t-c)| ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) :
    25/36 * (1-s) * (t-c)^2 ≤ weight A B c t s := by
  have hv := sub_nonneg.mpr hs.2
  have hv1 : |1-s| ≤ 1 := by rw [abs_of_nonneg hv];linarith [hs.1]
  have hu (X : ℝ) : |X*((1-s)*(t-c))| ≤ |X*(t-c)| := by
    rw [mul_left_comm X (1-s),abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hv1
  have hsine := both_sine B (t-c) (1-s) hb hv ((hu _).trans hw)
  have hexp : 5/6 ≤ Real.exp (A*((1-s)*(t-c))) := by
    linarith only [(abs_le.mp ((hu _).trans ha)).1,
      Real.add_one_le_exp (A*((1-s)*(t-c)))]
  unfold weight seg
  rw [show t-(c+s*(t-c)) = (1-s)*(t-c) by ring]
  simp only [div_eq_mul_inv] at hsine ⊢
  linarith only [mul_le_mul hexp hsine
    (by have := sq_nonneg (t-c); positivity) (Real.exp_pos _).le]

private theorem weight_cont (A B c t : ℝ) : Continuous (weight A B c t) := by
  unfold weight seg
  fun_prop

/-- The mass residual dominates a quadratic on either side of the atom. -/
theorem bound_zero {A B c t : ℝ} (hb : 0 < B)
    (ha : |A*(t-c)| ≤ 1/6) (hw : |B*(t-c)| ≤ 1) :
    25/72 * (A^2+B^2) * (t-c)^2 ≤ (residual A B c t 0).re := by
  have h : (∫ s in (0:ℝ)..1, 25/36*(1-s)*(t-c)^2) ≤
      ∫ s in (0:ℝ)..1, weight A B c t s := by
    exact intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((weight_cont _ _ _ _).intervalIntegrable _ _) (fun _ h => weight_lower hb ha hw h)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub,intervalIntegral.integral_const,integral_id] at h
  · rw [remainder _ _ _ _ hb]
    simp only [zero_mul,Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal]
    have he : charPoly A B 0 = ((A^2+B^2:ℝ):ℂ) := by unfold charPoly; push_cast;ring
    rw [he,←Complex.ofReal_mul,Complex.ofReal_re]
    norm_num at h
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ A^2+B^2 by positivity)]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The same positive weight controls every other exponential. -/
theorem bound_residual {A B c t L : ℝ} (hb : 0 < B)
    (ha : |A*(t-c)| ≤ 1/6) (hw : |B*(t-c)| ≤ 1) (z : ℂ)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ‖Complex.exp (z*seg c t s)‖ ≤ L) :
    ‖residual A B c t z‖ * (A^2+B^2) ≤
      ‖charPoly A B z‖ * L * (residual A B c t 0).re := by
  have h : ‖∫ s in (0:ℝ)..1, (weight A B c t s:ℂ) * Complex.exp (z*seg c t s)‖ ≤
      ∫ s in (0:ℝ)..1, L*weight A B c t s := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    · filter_upwards with s hs
      have hu : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
      have h0 : 0 ≤ weight A B c t s := by
        have hv := sub_nonneg.mpr hs.2
        exact le_trans (by positivity) (weight_lower hb ha hw hu)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,mul_comm]
      exact mul_le_mul_of_nonneg_right (hl s hu) h0
    · exact ((weight_cont _ _ _ _).const_mul L).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at h
  rw [remainder _ _ _ _ hb, remainder _ _ _ _ hb,norm_mul]
  simp only [zero_mul,Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal]
  have he : charPoly A B 0 = ((A^2+B^2:ℝ):ℂ) := by unfold charPoly;push_cast;ring
  rw [he,←Complex.ofReal_mul,Complex.ofReal_re]
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ ‖charPoly A B z‖ * (A^2+B^2) by positivity)]

def sinePart (A B c t : ℝ) : ℝ :=
  Real.exp (A*(t-c)) * Real.sin (B*(t-c))

def cosinePart (A B c t : ℝ) : ℝ :=
  Real.exp (A*(t-c)) * Real.cos (B*(t-c))

variable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]

private lemma cell_size {l r c t : ℝ} (hc : c ∈ Icc l r) (ht : t ∈ Icc l r) :
    |t-c| ≤ r-l := by
  exact abs_le.mpr ⟨by linarith [ht.1,hc.2],by linarith [ht.2,hc.1]⟩

private lemma angle {B l r c t : ℝ} (hb : 0 < B) (hw : B*(r-l) ≤ 1)
    (hc : c ∈ Icc l r) (ht : t ∈ Icc l r) :
    |B*(t-c)| ≤ 1 := by
  rw [abs_mul,abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left (cell_size hc ht) hb.le).trans hw

/-- Existence of the location by the ordinary real intermediate value theorem. -/
theorem location (A : ℝ) {B l r : ℝ} (hb : 0 < B) (hl : l ≤ r) (hw : B*(r-l) ≤ 1) :
    ∃ c ∈ Icc l r, (∫ t in Icc l r, sinePart A B c t ∂μ) = 0 ∧
      0 ≤ ∫ t in Icc l r, cosinePart A B c t ∂μ := by
  have hC : Continuous (fun c => ∫ t in Icc l r, sinePart A B c t ∂μ) :=
    continuous_parametric_integral_of_continuous
      (f := sinePart A B) (by unfold Function.uncurry sinePart;fun_prop) isCompact_Icc
  have hp : 0 ≤ ∫ t in Icc l r, sinePart A B l t ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold sinePart
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hb.le (sub_nonneg.mpr ht.1))
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hb.le,Real.pi_gt_three]))
  have hn : (∫ t in Icc l r, sinePart A B r t ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(B*(t-r)))
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hb.le])
      (by linarith [mul_le_mul_of_nonneg_left ht.1 hb.le,Real.pi_gt_three])
    rw [Real.sin_neg] at h
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonneg.mp h)
  obtain ⟨c,hc,hzero⟩ := intermediate_value_Icc' hl hC.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp⟩)
  refine ⟨c,hc,hzero,integral_nonneg_of_ae ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h := angle hb hw hc ht
  apply mul_nonneg (Real.exp_pos _).le
  exact (Real.cos_pos_of_mem_Ioo (by
    obtain ⟨h1,h2⟩ := abs_le.mp h
    constructor <;> linarith [Real.pi_gt_three])).le

private theorem residual_integral (A B l r c : ℝ) (z : ℂ)
    (h0 : (∫ t in Icc l r, sinePart A B c t ∂μ) = 0) :
    (∫ t in Icc l r, residual A B c t z ∂μ) =
      (∫ t in Icc l r, Complex.exp (z*t) ∂μ) -
        Complex.exp (z*c) * ((∫ t in Icc l r, cosinePart A B c t ∂μ : ℝ):ℂ) := by
  have eq : (fun t => interp A B c t z) = fun t => Complex.exp (z*c) *
      ((cosinePart A B c t:ℂ) + (z-A)/B * (sinePart A B c t:ℂ)) := by
    funext t
    unfold interp cosinePart sinePart
    simp only [Complex.ofReal_mul]
    ring
  unfold residual
  rw [integral_sub (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by unfold interp; fun_prop))]
  congr 1
  rw [eq,integral_const_mul,integral_add,integral_const_mul,
    integral_complex_ofReal,integral_complex_ofReal,h0]
  · simp
  all_goals exact Continuous.integrableOn_Icc (by simp only [cosinePart,sinePart]; fun_prop)

def amount (l r : ℝ) := ∫ _t in Icc l r, (1:ℝ) ∂μ

private theorem zero_integral (A B l r c : ℝ)
    (h0 : (∫ t in Icc l r, sinePart A B c t ∂μ) = 0) :
    (∫ t in Icc l r, (residual A B c t 0).re ∂μ) =
      amount μ l r - ∫ t in Icc l r, cosinePart A B c t ∂μ := by
  have hint : IntegrableOn (fun t => residual A B c t 0) (Icc l r) μ :=
    Continuous.integrableOn_Icc (by unfold residual interp;fun_prop)
  have h : (∫ t in Icc l r, (residual A B c t 0).re ∂μ) =
      (∫ t in Icc l r, residual A B c t 0 ∂μ).re := integral_re (𝕜 := ℂ) hint
  rw [h,residual_integral μ A B l r c 0 h0]
  simp only [zero_mul,Complex.exp_zero,one_mul,Complex.sub_re, Complex.ofReal_re]
  have hc : (∫ _t in Icc l r, (1:ℂ) ∂μ) = (amount μ l r : ℂ) := by
    unfold amount
    rw [←integral_complex_ofReal]
    simp
  rw [hc,Complex.ofReal_re]

private theorem interpolated_moment (A : ℝ) {B : ℝ} (hb : 0 < B) (l r c : ℝ)
    (h0 : (∫ t in Icc l r, sinePart A B c t ∂μ) = 0) :
    (∫ t in Icc l r, Complex.exp (((A:ℂ)-B*Complex.I)*t) ∂μ) =
      Complex.exp (((A:ℂ)-B*Complex.I)*c) *
        ((∫ t in Icc l r, cosinePart A B c t ∂μ : ℝ):ℂ) := by
  rw [←sub_eq_zero,←residual_integral μ A B l r c _ h0]
  have hz : charPoly A B ((A:ℂ)-B*Complex.I) = 0 := by
    unfold charPoly
    linear_combination (B:ℂ)^2 * Complex.I_sq
  have hr (t : ℝ) : residual A B c t ((A:ℂ)-B*Complex.I) = 0 := by
    rw [remainder A B c t hb,hz,zero_mul]
  simp only [hr,integral_zero]

theorem single_atom {A B l r : ℝ} (hb : 0 < B) (hl : l ≤ r)
    (ha : |A| * (r-l) ≤ 1/6) (hw : B*(r-l) ≤ 1) :
    ∃ c ∈ Icc l r, ∃ m' : ℝ, 0 ≤ m' ∧
      (∫ t in Icc l r, Complex.exp (((A:ℂ)-B*Complex.I)*t) ∂μ) =
        Complex.exp (((A:ℂ)-B*Complex.I)*c) * m' ∧
      25/72 * (A^2+B^2) * (∫ t in Icc l r, (t-c)^2 ∂μ) ≤
        amount μ l r - m' ∧
      ∀ z : ℂ, ∀ L : ℝ, (∀ t ∈ Icc l r, ‖Complex.exp (z*t)‖ ≤ L) →
        ‖(∫ t in Icc l r, Complex.exp (z*t) ∂μ) - Complex.exp (z*c) * m'‖ *
          (A^2+B^2) ≤ ‖charPoly A B z‖ * L * (amount μ l r - m') := by
  obtain ⟨c,hc,h0,hcos⟩ := location μ A hb hl hw
  refine ⟨c,hc,_,hcos,interpolated_moment μ A hb l r c h0,?_⟩
  have ah (t : ℝ) (ht : t ∈ Icc l r) : |A*(t-c)| ≤ 1/6 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (cell_size hc ht) (abs_nonneg A)).trans ha
  have hcont (z : ℂ) : Continuous (fun t => residual A B c t z) := by
    unfold residual interp
    fun_prop
  rw [←zero_integral μ A B l r c h0]
  constructor
  · rw [←integral_const_mul]
    apply integral_mono_ae (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact bound_zero hb (ah t ht) (angle hb hw hc ht)
  · intro z L hL
    rw [←residual_integral μ A B l r c z h0,←integral_const_mul]
    have he : ‖((A^2+B^2:ℝ):ℂ)‖ = A^2+B^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    conv_lhs => rhs; rw [←he]
    rw [←norm_mul,←integral_mul_const]
    apply norm_integral_le_of_norm_le (Continuous.integrableOn_Icc (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,he]
    apply bound_residual hb (ah t ht) (angle hb hw hc ht) z
    intro s hs
    apply hL
    have hv := sub_nonneg.mpr hs.2
    unfold seg
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ht.1 hs.1, mul_le_mul_of_nonneg_left hc.1 hv]
    · linarith only [mul_le_mul_of_nonneg_left ht.2 hs.1, mul_le_mul_of_nonneg_left hc.2 hv]

open scoped ENNReal

omit [IsLocallyFiniteMeasure μ] in
private theorem cap_integral {l r : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hp : ∀ t, 0 ≤ f t) (hμ : μ ≤ (2:ℝ≥0∞) • volume) :
    (∫ t in Icc l r, f t ∂μ) ≤ 2 * ∫ t in Icc l r, f t := by
  have h := integral_mono_measure
    (μ := μ.restrict (Icc l r)) (ν := ((2:ℝ≥0∞) • volume).restrict (Icc l r))
    (Measure.restrict_mono (Subset.rfl) hμ) (f := f)
    (Filter.Eventually.of_forall hp)
    (by rw [Measure.restrict_smul]
        exact (hc.integrableOn_Icc (μ := volume)).smul_measure (by simp))
  rw [Measure.restrict_smul,integral_smul_measure] at h
  simpa using h

private def parabola (c d t : ℝ) := max 0 (d^2-(t-c)^2)

private theorem parabola_int {c d : ℝ} (hd : 0 ≤ d) :
    (∫ t, parabola c d t) = 4/3*d^3 := by
  have hz : ∀ t ∉ Icc (c-d) (c+d), parabola c d t = 0 := by
    intro t ht
    unfold parabola
    apply max_eq_left
    simp only [mem_Icc,not_and_or,not_le] at ht
    rcases ht with h|h
    · nlinarith [sq_nonneg (t-c+d)]
    · nlinarith [sq_nonneg (t-c-d)]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : c-d ≤ c+d)]
  have he : (∫ t in c-d..c+d, parabola c d t) = ∫ t in c-d..c+d, d^2-(t-c)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : c-d ≤ c+d)] at ht
    unfold parabola
    exact max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)])
  rw [he,intervalIntegral.integral_sub,intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2) c,integral_pow]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Sharp variance bound for a measure of density at most two. -/
theorem cell_variance (l r c : ℝ) (hμ : μ ≤ (2:ℝ≥0∞) • volume) :
    amount μ l r ^ 3 / 48 ≤ ∫ t in Icc l r, (t-c)^2 ∂μ := by
  let d := amount μ l r / 4
  have hd : 0 ≤ d := by
    have hm : 0 ≤ amount μ l r := integral_nonneg (fun _ => by norm_num)
    unfold d
    positivity
  have hc : Continuous (parabola c d) := by unfold parabola;fun_prop
  have hle : (∫ t in Icc l r, d^2-(t-c)^2 ∂μ) ≤ ∫ t in Icc l r, parabola c d t ∂μ :=
    setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) hc.integrableOn_Icc
      measurableSet_Icc (fun _ _ => le_max_right _ _)
  have hn : ∀ t, 0 ≤ parabola c d t := fun _ => le_max_left _ _
  have hcap := cap_integral μ (l := l) (r := r) hc hn hμ
  have hi : Integrable (parabola c d) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      (hc.integrableOn_Icc (a := c-d) (b := c+d))
    intro t ht
    unfold parabola
    apply max_eq_left
    simp only [mem_Icc,not_and_or,not_le] at ht
    rcases ht with h|h
    · nlinarith [sq_nonneg (t-c+d)]
    · nlinarith [sq_nonneg (t-c-d)]
  have hfull := integral_mono_measure (Measure.restrict_le_self (s := Icc l r))
    (Filter.Eventually.of_forall hn) hi
  rw [parabola_int hd] at hfull
  rw [integral_sub (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop)),setIntegral_const,smul_eq_mul] at hle
  have he : (μ.real (Icc l r)) = amount μ l r := by unfold amount; simp
  rw [he] at hle
  unfold d at *
  linarith only [hle,hcap,hfull]

private def edge (a t : ℝ) := max 0 (t-a)

private theorem edge_int {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (∫ t in (-1/2:ℝ)..1/2, edge a t) = (1/2-a)^2/2 := by
  have hc : Continuous (edge a) := by unfold edge; fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1/2) a) (hc.intervalIntegrable a (1/2))]
  have hz : (∫ t in (-1/2:ℝ)..a, edge a t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : (-1/2:ℝ) ≤ a)]
    exact setIntegral_eq_zero_of_forall_eq_zero
      (fun t ht => max_eq_left (sub_nonpos.mpr ht.2))
  have h1 : (∫ t in a..1/2, edge a t) = ∫ t in a..1/2, t-a := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha'] at ht
    exact max_eq_right (sub_nonneg.mpr ht.1)
  rw [hz,h1,intervalIntegral.integral_sub,integral_id,intervalIntegral.integral_const]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def unitInterval := Icc (-1/2:ℝ) (1/2)

theorem abs_first_moment {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hm : amount μ (-1/2) (1/2) = b) (hμ : μ ≤ (2:ℝ≥0∞) • volume) :
    (∫ t in unitInterval, |t| ∂μ) ≤ b/2-b^2/8 := by
  let a := 1/2-b/4
  have ha : 0 ≤ a := by unfold a;linarith
  have ha' : a ≤ 1/2 := by unfold a;linarith
  let g := fun t : ℝ => edge a t + edge a (-t)
  have hc : Continuous g := by unfold g edge;fun_prop
  have hp : ∀ t, 0 ≤ g t :=
    fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
  have he : (∫ t in unitInterval, g t) = (1/2-a)^2 := by
    unfold unitInterval g
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le
      (by norm_num : (-1/2:ℝ) ≤ 1/2),intervalIntegral.integral_add,
      intervalIntegral.integral_comp_neg (edge a)]
    · rw [show -((1:ℝ)/2) = -1/2 by ring,show -((-1:ℝ)/2) = 1/2 by ring,edge_int ha ha']
      ring
    all_goals exact Continuous.intervalIntegrable (by unfold edge;fun_prop) _ _
  have hcap : (∫ t in unitInterval, g t ∂μ) ≤ 2 * ∫ t in unitInterval, g t :=
    cap_integral μ hc hp hμ
  rw [he] at hcap
  have hle : (∫ t in unitInterval, |t| ∂μ) ≤ ∫ t in unitInterval, a + g t ∂μ := by
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc ?_
    intro t _
    have h1 : t-a ≤ edge a t := le_max_right _ _
    have h2 : -t-a ≤ edge a (-t) := le_max_right _ _
    have h3 : 0 ≤ edge a t := le_max_left _ _
    have h4 : 0 ≤ edge a (-t) := le_max_left _ _
    unfold g
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold unitInterval at hle
  rw [integral_add (Continuous.integrableOn_Icc (by fun_prop)) hc.integrableOn_Icc,
    setIntegral_const,smul_eq_mul] at hle
  have hs : μ.real (Icc (-1/2) (1/2)) = b := by
    simpa [amount] using hm
  rw [hs] at hle
  unfold unitInterval at hcap ⊢
  unfold a at *
  linarith only [hle,hcap]

def target : ℝ := 180000000/134999999
def beta : ℝ := 1/4+1/180000000
def tol : ℝ := 1/1000000

/-- Radius slack in the first arc condition. The inputs express, respectively,
the replacement error, kernel variation, first crossing and sinc variation. -/
theorem localization {U V W S T : ℂ} {σ d e L : ℝ}
    (hσ : 0 ≤ σ) (hd : 1/4000 ≤ d) (he : 1 ≤ e)
    (hnear : ‖U-V‖ ≤ tol)
    (hmove : ‖V-W‖ ≤ d * Real.pi * e * (beta - beta^2/4))
    (hcross : W = (σ:ℂ) * S)
    (hsinc : ‖S-T‖ ≤ d*L) :
    ‖U-(σ:ℂ)*T‖ < d * (Real.pi * e * (1/4) + σ*L) := by
  have hm : 3/4000 ≤ d*Real.pi*e := by
    have d0 : 0 < d := by linarith
    have h := mul_le_mul hd Real.pi_gt_three.le (by norm_num) d0.le
    nlinarith only [h,mul_le_mul_of_nonneg_left he (mul_pos d0 Real.pi_pos).le]
  have hstrict : tol + d * Real.pi * e * (beta - beta^2/4) <
      d * Real.pi * e * (1/4) := by
    unfold beta tol
    linarith only [hm]
  have h1 := dist_triangle U V ((σ:ℂ)*T)
  have h2 := dist_triangle V W ((σ:ℂ)*T)
  simp only [dist_eq_norm] at h1 h2
  have h3 : ‖W-(σ:ℂ)*T‖ ≤ σ*(d*L) := by
    rw [hcross,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left hsinc hσ
  linarith only [h1,h2,h3,hnear,hmove,hstrict]

/-- The cubic saving is uniform under arbitrary distribution of the cell masses. -/
theorem saving_sum {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i)
    (x : ℝ) (hx : 0 ≤ x) (hx' : n*x ≤ ∑ i, m i) :
    n*x^3 ≤ ∑ i, (m i)^3 := by
  have h : ∑ i, (3*x^2*m i-2*x^3) ≤ ∑ i, (m i)^3 := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_nonneg (sq_nonneg (m i-x)) (show 0 ≤ m i+2*x by linarith [hm i])]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left hx' (sq_nonneg x)]

theorem first_saving :
    (25/72:ℝ)*(27/10)^2*(1/4)^3/(48*50^2) = 27/81920000 ∧
    (1:ℝ)/180000000 < 27/81920000 := by norm_num

theorem second_saving :
    (25/72:ℝ)*11^2*(1/50)^3/(48*32^2) = 121/17694720000 ∧
    (1:ℝ)/180000000 < 121/17694720000 := by norm_num

theorem numerical_target :
    1-1/target = beta ∧
    target = 4/3+4/404999997 ∧
    10^12/749999999769 < target ∧ 180*(1/180000000) = tol := by
  norm_num [target,beta,tol]

def exponent (p : ℂ) := -(2:ℂ) * Real.pi * Complex.I * p

theorem exponent_parts (p : ℂ) :
    exponent p = (2*Real.pi*p.im:ℝ) - (2*Real.pi*p.re:ℝ) * Complex.I := by
  unfold exponent
  apply Complex.ext <;> simp

theorem ratio (w p : ℂ) :
    ‖charPoly (2*Real.pi*p.im) (2*Real.pi*p.re) (exponent w)‖ =
      (2*Real.pi)^2 * ‖w-p‖ * ‖w+conj p‖ := by
  have h : charPoly (2*Real.pi*p.im) (2*Real.pi*p.re) (exponent w) =
      exponent (w-p) * exponent (w+conj p) := by
    rw [exponent_parts,exponent_parts,exponent_parts]
    unfold charPoly
    simp only [Complex.sub_im,Complex.sub_re,Complex.add_im,Complex.add_re,
      Complex.conj_im,Complex.conj_re]
    push_cast
    linear_combination ((2:ℂ)*Real.pi*p.re)^2 * Complex.I_sq
  rw [h]
  unfold exponent
  simp only [norm_mul,norm_neg,Complex.norm_I,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

def hat (ν : Measure ℝ) (p : ℂ) :=
  ∫ t in unitInterval, Complex.exp (exponent p*t) ∂ν

private theorem kernel_move {z c : ℂ} {Y d t : ℝ}
    (ht : t ∈ unitInterval) (hc : |c.im| ≤ Y) (hz : |z.im| ≤ Y)
    (hzc : ‖c-z‖ ≤ d) :
    ‖Complex.exp (exponent c*t) - Complex.exp (exponent z*t)‖ ≤
      d * (2*Real.pi) * Real.exp (Real.pi*Y) * |t| := by
  let r := (-2:ℂ) * Real.pi * Complex.I
  have hg (w : ℂ) (hw : w ∈ segment ℝ z c) :
      ‖Complex.exp (exponent w*t)‖ ≤ Real.exp (Real.pi*Y) := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
    rw [Complex.norm_exp,exponent_parts,Real.exp_le_exp]
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.mul_re,
      Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,sub_zero]
    have hu : |a*z.im+b*c.im| ≤ Y := by
      obtain ⟨ha',ha''⟩ := abs_le.mp hz
      obtain ⟨hb',hb''⟩ := abs_le.mp hc
      apply abs_le.mpr
      constructor
      · linarith only [mul_le_mul_of_nonneg_left ha' ha,
          mul_le_mul_of_nonneg_left hb' hb,congrArg (fun x => x*Y) hab]
      · linarith only [mul_le_mul_of_nonneg_left ha'' ha,
          mul_le_mul_of_nonneg_left hb'' hb,congrArg (fun x => x*Y) hab]
    have ht' : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have h := mul_le_mul hu ht' (abs_nonneg t) ((abs_nonneg _).trans hu)
    rw [←abs_mul] at h
    linarith only [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) Real.pi_pos.le]
  have h' (w : ℂ) (_ : w ∈ segment ℝ z c) :
      HasDerivWithinAt (fun u => Complex.exp (exponent u*t))
        (Complex.exp (exponent w*t) * (r*t)) (segment ℝ z c) w := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one, exponent] using!
      (((hasDerivAt_id' w).const_mul r).mul_const (t:ℂ)).cexp
  have hh : ∀ w ∈ segment ℝ z c, ‖Complex.exp (exponent w*t)*(r*t)‖ ≤
      Real.exp (Real.pi*Y) * (2*Real.pi* |t|) := by
    intro w hw
    unfold r
    rw [norm_mul]
    apply mul_le_mul (hg w hw) _ (norm_nonneg _) (Real.exp_pos _).le
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,abs_of_pos Real.pi_pos,mul_one,le_refl]
  have h := (convex_segment (𝕜 := ℝ) z c).norm_image_sub_le_of_norm_hasDerivWithin_le
    h' hh (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  linarith only [h,mul_le_mul_of_nonneg_left hzc
    (show 0 ≤ Real.exp (Real.pi*Y)*(2*Real.pi* |t|) by positivity)]

theorem fourier_move (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {z c : ℂ} {Y d : ℝ} (hc : |c.im| ≤ Y) (hz : |z.im| ≤ Y) (hzc : ‖c-z‖ ≤ d)
    (hν : ν ≤ (2:ℝ≥0∞) • volume) (hm : amount ν (-1/2) (1/2) = beta) :
    ‖hat ν c-hat ν z‖ ≤ d*Real.pi*Real.exp (Real.pi*Y)*(beta-beta^2/4) := by
  have hmov : ‖hat ν c-hat ν z‖ ≤
      ∫ t in unitInterval, d * (2*Real.pi) * Real.exp (Real.pi*Y) * |t| ∂ν := by
    unfold hat unitInterval
    rw [←integral_sub (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop))]
    apply norm_integral_le_of_norm_le (Continuous.integrableOn_Icc (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact kernel_move ht hc hz hzc
  rw [integral_const_mul] at hmov
  have hmom := abs_first_moment ν (b := beta) (by norm_num [beta]) (by norm_num [beta]) hm hν
  have hd := (norm_nonneg _).trans hzc
  linarith only [hmov,mul_le_mul_of_nonneg_left hmom
    (show 0 ≤ d * (2*Real.pi) * Real.exp (Real.pi*Y) by positivity)]

/-- The first-arc estimate for a replacement near the original transform at c.
S and T stand for the two sinc values. -/
theorem localization_on_arc (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {z c S T U : ℂ} {σ d Y L : ℝ} (hc : |c.im| ≤ Y) (hz : |z.im| ≤ Y)
    (hzc : ‖c-z‖ ≤ d) (hν : ν ≤ (2:ℝ≥0∞) • volume)
    (hm : amount ν (-1/2) (1/2) = beta) (hσ : 0 ≤ σ) (hd : 1/4000 ≤ d)
    (hnear : ‖U-hat ν c‖ ≤ tol) (hcross : hat ν z = (σ:ℂ)*S)
    (hsinc : ‖S-T‖ ≤ d*L) :
    ‖U-(σ:ℂ)*T‖ < d * (Real.pi * Real.exp (Real.pi*Y) * (1/4) + σ*L) := by
  have hy := le_trans (abs_nonneg _) hc
  exact localization hσ hd (Real.one_le_exp (by positivity)) hnear
    (fourier_move ν hc hz hzc hν hm) hcross hsinc

end SignedTransfer

#print axioms SignedTransfer.single_atom
#print axioms SignedTransfer.cell_variance
#print axioms SignedTransfer.abs_first_moment
#print axioms SignedTransfer.localization
#print axioms SignedTransfer.saving_sum
#print axioms SignedTransfer.ratio
#print axioms SignedTransfer.numerical_target
#print axioms SignedTransfer.fourier_move
#print axioms SignedTransfer.localization_on_arc
