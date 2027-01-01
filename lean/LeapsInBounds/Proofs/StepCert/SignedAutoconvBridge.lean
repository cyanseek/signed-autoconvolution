module

public import LeapsInBounds.Statements.Autocorrelation
public import LeapsInBounds.Proofs.StepCert.AutoconvBridge
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Signed Autoconvolution (`C1d`) O(1) Guard-Bit Certificate & Analytic Bridge

Proves `LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q`
from a signed step-function witness `a i = u i - v i` on `N` equal steps of `[-1/4, 1/4]`,
with an O(1) guard-bit + mod-(B-1) Kronecker certificate for offset witnesses `v i = off`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.StepCert

open MeasureTheory Set Finset LeapsInBounds.Autocorrelation

/-! ### Pure `ℕ` O(1) Guard-Bit Difference Certificate -/

/-- **O(1) Guard-Bit Difference Bound**:
If `P_sum = ∑ k < L, p k * B^k` and `Q_sum = ∑ k < L, q k * B^k` with `p k < 2^(b-1)`
and `q k + M < 2^(b-1)`, and `D := Q_sum + M * R - P_sum` satisfies `P_sum + D = Q_sum + M * R`
and `D &&& (R <<< (b - 1)) = 0`, then `p k ≤ q k + M` for all `k < L`. -/
theorem guard_cert_le_diff {b fuel L M P_sum Q_sum : ℕ}
    (hb : 2 ≤ b) (hfuel : L < 2 ^ fuel)
    (p q : ℕ → ℕ)
    (hp_lt : ∀ k < L, p k < 2 ^ (b - 1))
    (hqM_lt : ∀ k < L, q k + M < 2 ^ (b - 1))
    (hP : P_sum = ∑ k ∈ range L, p k * (2 ^ b) ^ k)
    (hQ : Q_sum = ∑ k ∈ range L, q k * (2 ^ b) ^ k)
    (hadd : P_sum + (Q_sum + M * repOnes b fuel L - P_sum) = Q_sum + M * repOnes b fuel L)
    (hguard : (Q_sum + M * repOnes b fuel L - P_sum) &&& (repOnes b fuel L <<< (b - 1)) = 0) :
    ∀ k < L, p k ≤ q k + M := by
  set B := 2 ^ b
  set H := 2 ^ (b - 1)
  set R := repOnes b fuel L
  set D := Q_sum + M * R - P_sum
  have hB_eq : B = H + H := by
    have : b = (b - 1) + 1 := by omega
    show 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1)
    conv_lhs => rw [this, pow_succ]
    ring
  have hR : R = ∑ k ∈ range L, B ^ k := repOnes_eq_sum b fuel L hfuel
  have hQM_sum : Q_sum + M * R = ∑ k ∈ range L, (q k + M) * B ^ k := by
    rw [hQ, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hQM_lt : Q_sum + M * R < B ^ L := by
    rw [hQM_sum]
    exact sum_lt_pow L (fun k => q k + M) (fun k hk => by have := hqM_lt k hk; omega)
  have hD_lt : D < B ^ L := lt_of_le_of_lt (by omega : D ≤ Q_sum + M * R) hQM_lt
  have hD_sum : ∑ k ∈ range L, digit B D k * B ^ k = D := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hD_lt]
  have hd_lt_H : ∀ k < L, digit B D k < H :=
    digit_lt_half_of_guard hb hfuel hguard
  have hpd_lt_B : ∀ k < L, p k + digit B D k < B := by
    intro k hk
    have h1 := hp_lt k hk
    have h2 := hd_lt_H k hk
    omega
  have hsum_eq : ∑ k ∈ range L, (p k + digit B D k) * B ^ k
      = ∑ k ∈ range L, (q k + M) * B ^ k := by
    calc ∑ k ∈ range L, (p k + digit B D k) * B ^ k
        = (∑ k ∈ range L, p k * B ^ k) + (∑ k ∈ range L, digit B D k * B ^ k) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = P_sum + D := by rw [← hP, hD_sum]
      _ = Q_sum + M * R := hadd
      _ = ∑ k ∈ range L, (q k + M) * B ^ k := hQM_sum
  intro k hk
  have hdig1 := digit_of_sum B L (fun j => p j + digit B D j) hpd_lt_B k hk
  have hdig2 := digit_of_sum B L (fun j => q j + M) (fun j hj => by have := hqM_lt j hj; omega) k hk
  rw [hsum_eq] at hdig1
  have heq : p k + digit B D k = q k + M := hdig1.symm.trans hdig2
  omega

/-- **Master O(1) Signed Autoconvolution Offset Certificate (`C1d`)**:
Represents `a i = digit (2^b) X i - off` using ONE packed integer `X` and constant offset `off`.
Verifies `∑ i < N, u i = SX` and both `posConv k ≤ negConv k + M` and `negConv k ≤ posConv k + M`
for all `k < 2 * N` in O(1) GMP kernel operations! -/
theorem signed_autoconv_offset_cert {b N fuelN fuel2N xmax off M SX X : ℕ}
    (hb : 2 ≤ b)
    (hfuelN : N < 2 ^ fuelN) (hfuel2N : 2 * N < 2 ^ fuel2N)
    (hxmax_lt : xmax < 2 ^ (b - 1))
    (hN_xmax_lt : N * xmax < 2 ^ b - 1)
    (hpos_bound : N * (xmax ^ 2 + off ^ 2) + M < 2 ^ (b - 1))
    (hneg_bound : 2 * N * (xmax * off) + M < 2 ^ (b - 1))
    (hX_guard : X &&& (repOnes b fuelN N <<< (b - 1)) = 0)
    (hX_add : X + (xmax * repOnes b fuelN N - X) = xmax * repOnes b fuelN N)
    (hDX_guard : (xmax * repOnes b fuelN N - X) &&& (repOnes b fuelN N <<< (b - 1)) = 0)
    (hSX_mod : X % (2 ^ b - 1) = SX)
    (hHi_add :
      (X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N)) +
        ((2 * (X * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N)) -
          (X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N))) =
      2 * (X * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N))
    (hHi_guard :
      ((2 * (X * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N)) -
        (X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N))) &&&
        (repOnes b fuel2N (2 * N) <<< (b - 1)) = 0)
    (hLo_add :
      (2 * (X * (off * repOnes b fuelN N))) +
        (((X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N)) -
          (2 * (X * (off * repOnes b fuelN N)))) =
      (X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N))
    (hLo_guard :
      (((X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N)) + M * repOnes b fuel2N (2 * N)) -
        (2 * (X * (off * repOnes b fuelN N)))) &&&
        (repOnes b fuel2N (2 * N) <<< (b - 1)) = 0) :
    (∑ i ∈ range N, digit (2 ^ b) X i = SX) ∧
    (∀ k < 2 * N,
      conv N (digit (2 ^ b) X) k + conv N (fun _ => off) k ≤
        2 * crossConv N (digit (2 ^ b) X) (fun _ => off) k + M) ∧
    (∀ k < 2 * N,
      2 * crossConv N (digit (2 ^ b) X) (fun _ => off) k ≤
        conv N (digit (2 ^ b) X) k + conv N (fun _ => off) k + M) := by
  set B := 2 ^ b
  set u := digit B X
  set v : ℕ → ℕ := fun _ => off
  have hB2 : 2 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  have hRN : repOnes b fuelN N = ∑ i ∈ range N, B ^ i := repOnes_eq_sum b fuelN N hfuelN
  have hX_lt_BN : X < B ^ N := by
    have hMR_lt : xmax * repOnes b fuelN N < B ^ N := by
      rw [hRN, Finset.mul_sum]
      exact sum_lt_pow N (fun _ => xmax) (fun _ _ =>
        lt_trans hxmax_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
    omega
  have hX_sum : X = ∑ i ∈ range N, u i * B ^ i := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hX_lt_BN]
  have hu_lt_H : ∀ i < N, u i < 2 ^ (b - 1) :=
    digit_lt_half_of_guard hb hfuelN hX_guard
  have hu_le : ∀ i < N, u i ≤ xmax :=
    guard_cert_le hb hfuelN u hu_lt_H hX_sum hxmax_lt hX_add hDX_guard
  have hsum_le : ∑ i ∈ range N, u i ≤ N * xmax := by
    calc ∑ i ∈ range N, u i
        ≤ ∑ _i ∈ range N, xmax := Finset.sum_le_sum (fun i hi => hu_le i (Finset.mem_range.mp hi))
      _ = N * xmax := by simp
  have hsum_eq : ∑ i ∈ range N, u i = SX := by
    rw [sum_digit_eq_mod hB2 hX_lt_BN (lt_of_le_of_lt hsum_le hN_xmax_lt), hSX_mod]
  have hQ_sum : off * repOnes b fuelN N = ∑ i ∈ range N, v i * B ^ i := by
    rw [hRN, Finset.mul_sum]
  have hCpos : X * X + (off * repOnes b fuelN N) * (off * repOnes b fuelN N)
      = ∑ k ∈ range (2 * N), (conv N u k + conv N v k) * B ^ k := by
    have h1 : X * X = ∑ k ∈ range (2 * N), conv N u k * B ^ k := by
      conv_lhs => rw [hX_sum]
      exact sq_pack B N u
    have h2 : (off * repOnes b fuelN N) * (off * repOnes b fuelN N)
        = ∑ k ∈ range (2 * N), conv N v k * B ^ k := by
      conv_lhs => rw [hQ_sum]
      exact sq_pack B N v
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hCneg : 2 * (X * (off * repOnes b fuelN N))
      = ∑ k ∈ range (2 * N), (2 * crossConv N u v k) * B ^ k := by
    have h1 : X * (off * repOnes b fuelN N)
        = ∑ k ∈ range (2 * N), crossConv N u v k * B ^ k := by
      conv_lhs => rw [hX_sum, hQ_sum]
      exact mul_pack B N u v
    rw [h1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  have hpos_le : ∀ k, conv N u k + conv N v k ≤ N * (xmax ^ 2 + off ^ 2) := by
    intro k
    have h1 := conv_le N u xmax hu_le k
    have h2 := conv_le N v off (fun _ _ => le_rfl) k
    have h3 : N * xmax ^ 2 + N * off ^ 2 = N * (xmax ^ 2 + off ^ 2) := by ring
    omega
  have hneg_le : ∀ k, 2 * crossConv N u v k ≤ 2 * N * (xmax * off) := by
    intro k
    have h1 := crossConv_le N u v xmax off hu_le (fun _ _ => le_rfl) k
    have h2 : 2 * (N * (xmax * off)) = 2 * N * (xmax * off) := by ring
    omega
  have hHi := guard_cert_le_diff hb hfuel2N
    (fun k => conv N u k + conv N v k)
    (fun k => 2 * crossConv N u v k)
    (fun k _ => by have := hpos_le k; omega)
    (fun k _ => by have := hneg_le k; omega)
    hCpos hCneg hHi_add hHi_guard
  have hLo := guard_cert_le_diff hb hfuel2N
    (fun k => 2 * crossConv N u v k)
    (fun k => conv N u k + conv N v k)
    (fun k _ => by have := hneg_le k; omega)
    (fun k _ => by have := hpos_le k; omega)
    hCneg hCpos hLo_add hLo_guard
  exact ⟨hsum_eq, hHi, hLo⟩

/-! ### Signed Analytic Bridge -/

lemma crossConv_comm (N : ℕ) (a b : ℕ → ℕ) (m : ℕ) :
    crossConv N a b m = crossConv N b a m := by
  unfold crossConv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rw [add_comm i j, mul_comm (a i) (b j)]

lemma acStepF_integrable (N : ℕ) (a : ℕ → ℕ) (h : ℝ) :
    Integrable (acStepF N a h) := by
  unfold acStepF
  apply integrable_finsetSum
  intro i _
  rw [integrable_indicator_iff (acCell_meas h i)]
  exact integrableOn_const (by rw [vol_acCell]; exact ENNReal.ofReal_ne_top)

lemma acStepF_prod_eq_sum (N : ℕ) (a b : ℕ → ℕ) (h t x : ℝ) :
    acStepF N a h (t - x) * acStepF N b h x
      = ∑ i ∈ range N, ∑ j ∈ range N,
          ((b i * a j : ℕ) : ℝ) * (acPairSet h t i j).indicator (fun _ => (1 : ℝ)) x := by
  unfold acStepF
  rw [mul_comm, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hx : x ∈ acCell h i <;> by_cases hy : t - x ∈ acCell h j <;>
    simp [Set.indicator, acPairSet, hx, hy]

lemma acPairSet_vol_ne_top (h t : ℝ) (i j : ℕ) : volume (acPairSet h t i j) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by rw [vol_acCell]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left)

lemma acStepF_prod_integrable (N : ℕ) (a b : ℕ → ℕ) (h t : ℝ) :
    Integrable (fun x => acStepF N a h (t - x) * acStepF N b h x) := by
  have heq : (fun x => acStepF N a h (t - x) * acStepF N b h x)
      = (fun x => ∑ i ∈ range N, ∑ j ∈ range N,
          ((b i * a j : ℕ) : ℝ) * (acPairSet h t i j).indicator (fun _ => (1 : ℝ)) x) := by
    ext x; exact acStepF_prod_eq_sum N a b h t x
  rw [heq]
  apply integrable_finsetSum; intro i _
  apply integrable_finsetSum; intro j _
  have hint : Integrable ((acPairSet h t i j).indicator (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff (acPairSet_meas h t i j)]
    exact integrableOn_const (acPairSet_vol_ne_top h t i j)
  exact hint.const_mul _

lemma acStepF_cross_integral (N : ℕ) (a b : ℕ → ℕ) (h t : ℝ) :
    ∫ x, acStepF N a h (t - x) * acStepF N b h x
      = ∑ k ∈ range (2 * N), (crossConv N a b k : ℝ) * (volume (acPairSet h t 0 k)).toReal := by
  have heq : (fun x => acStepF N a h (t - x) * acStepF N b h x)
      = (fun x => ∑ i ∈ range N, ∑ j ∈ range N,
          ((b i * a j : ℕ) : ℝ) * (acPairSet h t i j).indicator (fun _ => (1 : ℝ)) x) := by
    ext x; exact acStepF_prod_eq_sum N a b h t x
  rw [heq, integral_finsetSum]
  · have hinner : ∀ i ∈ range N,
        ∫ x, ∑ j ∈ range N, ((b i * a j : ℕ) : ℝ) * (acPairSet h t i j).indicator (fun _ => (1 : ℝ)) x
          = ∑ j ∈ range N, ((b i * a j : ℕ) : ℝ) * (volume (acPairSet h t 0 (i + j))).toReal := by
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl; intro j _
        rw [integral_const_mul, integral_indicator_const _ (acPairSet_meas h t i j),
            Measure.real, vol_acPairSet, smul_eq_mul, mul_one]
      · intro j _
        have hint : Integrable ((acPairSet h t i j).indicator (fun _ => (1 : ℝ))) := by
          rw [integrable_indicator_iff (acPairSet_meas h t i j)]
          exact integrableOn_const (acPairSet_vol_ne_top h t i j)
        exact hint.const_mul _
    rw [Finset.sum_congr rfl hinner]
    set L : ℕ → ℝ := fun k => (volume (acPairSet h t 0 k)).toReal
    have h1 : ∀ i ∈ range N, ∀ j ∈ range N, ((b i * a j : ℕ) : ℝ) * L (i + j)
        = ∑ k ∈ range (2 * N), if i + j = k then ((b i * a j : ℕ) : ℝ) * L k else 0 := by
      intro i hi j hj
      rw [Finset.sum_ite_eq, ite_eq_left (by simp at hi hj ⊢; omega)]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [crossConv_comm N a b k, crossConv, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp [L]
  · intro i _
    apply integrable_finsetSum; intro j _
    have hint : Integrable ((acPairSet h t i j).indicator (fun _ => (1 : ℝ))) := by
      rw [integrable_indicator_iff (acPairSet_meas h t i j)]
      exact integrableOn_const (acPairSet_vol_ne_top h t i j)
    exact hint.const_mul _

lemma signed_stepF_autoconv_abs_le (N : ℕ) (u v : ℕ → ℕ) {h : ℝ} (hh : 0 < h) (M : ℕ)
    (hHi : ∀ k < 2 * N, conv N u k + conv N v k ≤ 2 * crossConv N u v k + M)
    (hLo : ∀ k < 2 * N, 2 * crossConv N u v k ≤ conv N u k + conv N v k + M)
    (t : ℝ) :
    |autoconv (fun x => acStepF N u h x - acStepF N v h x) t| ≤ h * M := by
  unfold autoconv
  have hexp : (fun x => (acStepF N u h (t - x) - acStepF N v h (t - x)) *
        (acStepF N u h x - acStepF N v h x))
      = (fun x =>
          (acStepF N u h (t - x) * acStepF N u h x + acStepF N v h (t - x) * acStepF N v h x) -
          (acStepF N u h (t - x) * acStepF N v h x + acStepF N v h (t - x) * acStepF N u h x)) := by
    ext x; ring
  rw [hexp]
  have huu := acStepF_prod_integrable N u u h t
  have hvv := acStepF_prod_integrable N v v h t
  have huv := acStepF_prod_integrable N u v h t
  have hvu := acStepF_prod_integrable N v u h t
  have hsum1 : Integrable (fun x => acStepF N u h (t - x) * acStepF N u h x + acStepF N v h (t - x) * acStepF N v h x) := huu.add hvv
  have hsum2 : Integrable (fun x => acStepF N u h (t - x) * acStepF N v h x + acStepF N v h (t - x) * acStepF N u h x) := huv.add hvu
  rw [integral_sub hsum1 hsum2, integral_add huu hvv, integral_add huv hvu,
      acStepF_cross_integral N u u h t, acStepF_cross_integral N v v h t,
      acStepF_cross_integral N u v h t, acStepF_cross_integral N v u h t]
  set L : ℕ → ℝ := fun k => (volume (acPairSet h t 0 k)).toReal
  have hcomb :
      (∑ k ∈ range (2 * N), (crossConv N u u k : ℝ) * L k +
        ∑ k ∈ range (2 * N), (crossConv N v v k : ℝ) * L k) -
      (∑ k ∈ range (2 * N), (crossConv N u v k : ℝ) * L k +
        ∑ k ∈ range (2 * N), (crossConv N v u k : ℝ) * L k)
      = ∑ k ∈ range (2 * N),
          (((conv N u k + conv N v k : ℕ) : ℝ) - ((2 * crossConv N u v k : ℕ) : ℝ)) * L k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hcu : crossConv N u u k = conv N u k := rfl
    have hcv : crossConv N v v k = conv N v k := rfl
    have hcm : crossConv N v u k = crossConv N u v k := crossConv_comm N v u k
    rw [hcu, hcv, hcm]
    push_cast; ring
  rw [hcomb]
  have hL_nonneg : ∀ k, 0 ≤ L k := fun _ => ENNReal.toReal_nonneg
  have hsumL_le : ∑ k ∈ range (2 * N), L k ≤ h := by
    have hfin : ∀ k ∈ range (2 * N), volume (acPairSet h t 0 k) ≠ ⊤ :=
      fun k _ => acPairSet_vol_ne_top h t 0 k
    calc ∑ k ∈ range (2 * N), (volume (acPairSet h t 0 k)).toReal
        = (∑ k ∈ range (2 * N), volume (acPairSet h t 0 k)).toReal :=
            (ENNReal.toReal_sum hfin).symm
      _ ≤ (ENNReal.ofReal h).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (sum_vol_acPairSet hh t (2 * N))
      _ = h := ENNReal.toReal_ofReal hh.le
  calc |∑ k ∈ range (2 * N),
          (((conv N u k + conv N v k : ℕ) : ℝ) - ((2 * crossConv N u v k : ℕ) : ℝ)) * L k|
      ≤ ∑ k ∈ range (2 * N),
          |(((conv N u k + conv N v k : ℕ) : ℝ) - ((2 * crossConv N u v k : ℕ) : ℝ)) * L k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (2 * N), (M : ℝ) * L k := by
          apply Finset.sum_le_sum; intro k hk
          rw [abs_mul, abs_of_nonneg (hL_nonneg k)]
          apply mul_le_mul_of_nonneg_right _ (hL_nonneg k)
          rw [abs_le]
          have h1 : ((conv N u k + conv N v k : ℕ) : ℝ) ≤ ((2 * crossConv N u v k + M : ℕ) : ℝ) := by
            exact_mod_cast hHi k (Finset.mem_range.mp hk)
          have h2 : ((2 * crossConv N u v k : ℕ) : ℝ) ≤ ((conv N u k + conv N v k + M : ℕ) : ℝ) := by
            exact_mod_cast hLo k (Finset.mem_range.mp hk)
          push_cast at h1 h2 ⊢
          constructor <;> linarith
    _ = (M : ℝ) * ∑ k ∈ range (2 * N), L k := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_left hsumL_le (by positivity)
    _ = h * (M : ℝ) := mul_comm _ _

/-- **Bridge Theorem for `SignedAutoconvolutionSupremum` (`C1d`)**:
Proves `LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q`
from a signed step-function witness `u - v` on `N` cells of `[-1/4, 1/4]`. -/
theorem signedAutoconvolution_radicalUpperBound_of_steps
    {N M Spos Sneg p q : ℕ} (u v : ℕ → ℕ)
    (hN : 0 < N) (hS : Sneg < Spos) (hq : 0 < q)
    (hsumU : ∑ i ∈ range N, u i = Spos)
    (hsumV : ∑ i ∈ range N, v i = Sneg)
    (hHi : ∀ k < 2 * N, conv N u k + conv N v k ≤ 2 * crossConv N u v k + M)
    (hLo : ∀ k < 2 * N, 2 * crossConv N u v k ≤ conv N u k + conv N v k + M)
    (hratio : 2 * N * M * q ≤ p * (Spos - Sneg) ^ 2) :
    LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q := by
  rw [LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound, radical_rat_eq]
  set h : ℝ := 1 / (2 * (N : ℝ)) with hdef
  set S : ℕ := Spos - Sneg with Sdef
  set c : ℝ := (2 * (N : ℝ)) / (S : ℝ) with cdef
  have hSpos : 0 < S := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hSr : (0 : ℝ) < S := by exact_mod_cast hSpos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : 0 < h := by positivity
  have hSR : (Spos : ℝ) - (Sneg : ℝ) = (S : ℝ) := by
    rw [Sdef, Nat.cast_sub (by omega)]
  refine ⟨fun x => c * (acStepF N u h x - acStepF N v h x), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((acStepF_memLp N u h).sub (acStepF_memLp N v h)).const_mul c
  · intro x hx
    dsimp only
    rw [hdef, acStepF_zero_outside hN u hx, acStepF_zero_outside hN v hx, sub_self, mul_zero]
  · rw [integral_const_mul, integral_sub (acStepF_integrable N u h) (acStepF_integrable N v h),
        acStepF_integral N u hh.le, acStepF_integral N v hh.le]
    have hU : (∑ i ∈ range N, (u i : ℝ)) = (Spos : ℝ) := by exact_mod_cast hsumU
    have hV : (∑ i ∈ range N, (v i : ℝ)) = (Sneg : ℝ) := by exact_mod_cast hsumV
    rw [hU, hV, ← mul_sub, hSR, cdef, hdef]
    field_simp
  · intro t
    have haut : autoconv (fun x => c * (acStepF N u h x - acStepF N v h x)) t
        = c ^ 2 * autoconv (fun x => acStepF N u h x - acStepF N v h x) t := by
      unfold autoconv
      rw [← integral_const_mul]
      congr 1; ext x; ring
    rw [haut, abs_mul, abs_of_nonneg (sq_nonneg c)]
    have h1 := signed_stepF_autoconv_abs_le N u v hh M hHi hLo t
    have h2 : c ^ 2 * |autoconv (fun x => acStepF N u h x - acStepF N v h x) t| ≤ c ^ 2 * (h * M) :=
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
