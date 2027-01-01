module

public import LeapsInBounds.Proofs.StepCert.SignedAutoconvBridge
import Mathlib.Tactic

/-!
# Block-Decomposed O(1) Guard-Bit Signed Autoconvolution Certificate

Splits an `N = K * L` step function into `K` blocks of length `L` so every intermediate
`Nat` stays below Lean 4's default `LEAN_NAT_MAX_SIZE` (`2^29` bits), enabling pure
kernel-checked (`decide +kernel`) formalization of `N = 13,107,200` (`C1d`)!
-/

@[expose] public section

namespace LeapsInBounds.Proofs.StepCert

open Finset

/-- Full step vector reconstructed from `K` blocks `X 0, ..., X (K - 1)` of `L` digits each. -/
def blockDigit (B L : ℕ) (X : ℕ → ℕ) (i : ℕ) : ℕ :=
  digit B (X (i / L)) (i % L)

/-- Per-block O(1) height and mod-(B-1) sum check. -/
def checkInBlock (b fuelL L xmax SXr Xr : ℕ) : Bool :=
  let R := repOnes b fuelL L
  let G := R <<< (b - 1)
  let xmaxR := xmax * R
  let D := xmaxR - Xr
  Nat.beq (Xr &&& G) 0 &&
  Nat.beq (Xr + D) xmaxR &&
  Nat.beq (D &&& G) 0 &&
  Nat.beq (Xr % ((1 <<< b) - 1)) SXr

/-- Symmetry-reduced low-half block sum `∑_{r1+r2=t} lo_L(X r1 * X r2)`. -/
def pairLo (b L : ℕ) (X : ℕ → ℕ) (K t : ℕ) : ℕ :=
  let maskL := (1 <<< (b * L)) - 1
  ∑ r ∈ range K,
    if r ≤ t ∧ t - r < K then
      if r < t - r then 2 * ((X r * X (t - r)) &&& maskL)
      else if r = t - r then (X r * X r) &&& maskL
      else 0
    else 0

/-- Symmetry-reduced high-half block sum `∑_{r1+r2+1=t} hi_L(X r1 * X r2)`. -/
def pairHi (b L : ℕ) (X : ℕ → ℕ) (K t : ℕ) : ℕ :=
  let sh := b * L
  ∑ r ∈ range K,
    if r + 1 ≤ t ∧ t - 1 - r < K then
      if r < t - 1 - r then 2 * ((X r * X (t - 1 - r)) >>> sh)
      else if r = t - 1 - r then (X r * X r) >>> sh
      else 0
    else 0

def cnt0 (K t : ℕ) : ℕ :=
  ∑ r ∈ range K, if r ≤ t ∧ t - r < K then 1 else 0

def cnt1 (K t : ℕ) : ℕ :=
  ∑ r ∈ range K, if r + 1 ≤ t ∧ t - 1 - r < K then 1 else 0

def sumX0 (K : ℕ) (X : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ r ∈ range K, if r ≤ t ∧ t - r < K then X r else 0

def sumX1 (K : ℕ) (X : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ r ∈ range K, if r + 1 ≤ t ∧ t - 1 - r < K then X r else 0

/-- Packed output block `t` of positive autoconvolution `conv u + conv v`. -/
def blkPos (b fuelL L K off : ℕ) (X : ℕ → ℕ) (t : ℕ) : ℕ :=
  let R := repOnes b fuelL L
  let Q0 := off * R
  let Q0sq := Q0 * Q0
  let maskL := (1 <<< (b * L)) - 1
  let sh := b * L
  pairLo b L X K t + pairHi b L X K t +
    cnt0 K t * (Q0sq &&& maskL) + cnt1 K t * (Q0sq >>> sh)

/-- Packed output block `t` of negative cross-convolution `2 * crossConv u v`. -/
def blkNeg (b fuelL L K off : ℕ) (X : ℕ → ℕ) (t : ℕ) : ℕ :=
  let R := repOnes b fuelL L
  let Q0 := off * R
  let maskL := (1 <<< (b * L)) - 1
  let sh := b * L
  2 * (((sumX0 K X t * Q0) &&& maskL) + ((sumX1 K X t * Q0) >>> sh))

/-- Single-call O(1) guard-bit check for output block `t < 2 * K`. -/
def checkOutBlock (b fuelL L K off M : ℕ) (X : ℕ → ℕ) (t : ℕ) : Bool :=
  let R := repOnes b fuelL L
  let G := R <<< (b - 1)
  let P := blkPos b fuelL L K off X t
  let Q := blkNeg b fuelL L K off X t
  let MR := M * R
  let Dhi := Q + MR - P
  let Dlo := P + MR - Q
  Nat.beq (P + Dhi) (Q + MR) &&
  Nat.beq (Dhi &&& G) 0 &&
  Nat.beq (Q + Dlo) (P + MR) &&
  Nat.beq (Dlo &&& G) 0

/-! ### Sum & range decomposition over `K * L` -/

lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (K L : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (K * L), f i = ∑ r ∈ range K, ∑ j ∈ range L, f (r * L + j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma crossConv_block_decomp (K L : ℕ) (hL : 0 < L) (a b : ℕ → ℕ) (t m : ℕ) (hm : m < L) :
    crossConv (K * L) a b (t * L + m)
      = (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
          if r₁ + r₂ = t then crossConv L (fun j => a (r₁ * L + j)) (fun j => b (r₂ * L + j)) m else 0) +
        (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
          if r₁ + r₂ + 1 = t then crossConv L (fun j => a (r₁ * L + j)) (fun j => b (r₂ * L + j)) (L + m) else 0) := by
  unfold crossConv
  rw [sum_range_mul_eq K L]
  simp_rw [sum_range_mul_eq K L]
  have hswap : ∀ r₁ ∈ range K,
      ∑ j₁ ∈ range L, ∑ r₂ ∈ range K, ∑ j₂ ∈ range L,
          (if r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m then a (r₁ * L + j₁) * b (r₂ * L + j₂) else 0)
        = ∑ r₂ ∈ range K, ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
          (if r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m then a (r₁ * L + j₁) * b (r₂ * L + j₂) else 0) := by
    intro r₁ _
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r₁ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r₂ _
  have hinner :
      ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
          (if r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m then a (r₁ * L + j₁) * b (r₂ * L + j₂) else 0)
        = (∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
            if r₁ + r₂ = t ∧ j₁ + j₂ = m then a (r₁ * L + j₁) * b (r₂ * L + j₂) else 0) +
          (∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
            if r₁ + r₂ + 1 = t ∧ j₁ + j₂ = L + m then a (r₁ * L + j₁) * b (r₂ * L + j₂) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j₁ hj₁
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j₂ hj₂
    have hj₁L : j₁ < L := Finset.mem_range.mp hj₁
    have hj₂L : j₂ < L := Finset.mem_range.mp hj₂
    have hkey : r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m ↔
        (r₁ + r₂ = t ∧ j₁ + j₂ = m) ∨ (r₁ + r₂ + 1 = t ∧ j₁ + j₂ = L + m) := by
      constructor
      · intro h
        have hlin : (r₁ + r₂) * L + (j₁ + j₂) = t * L + m := by linarith
        by_cases hlt : j₁ + j₂ < L
        · left
          have hq : r₁ + r₂ = t := by
            have := congrArg (· / L) hlin
            rw [mul_comm (r₁ + r₂) L, mul_comm t L, Nat.mul_add_div hL, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hm] at this
            omega
          exact ⟨hq, by nlinarith⟩
        · right
          have hsub : j₁ + j₂ - L < L := by omega
          have hlin2 : (r₁ + r₂ + 1) * L + (j₁ + j₂ - L) = t * L + m := by
            have : j₁ + j₂ = L + (j₁ + j₂ - L) := by omega
            linarith
          have hq : r₁ + r₂ + 1 = t := by
            have := congrArg (· / L) hlin2
            rw [mul_comm (r₁ + r₂ + 1) L, mul_comm t L, Nat.mul_add_div hL, Nat.mul_add_div hL, Nat.div_eq_of_lt hsub, Nat.div_eq_of_lt hm] at this
            omega
          exact ⟨hq, by nlinarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
    by_cases hA : r₁ + r₂ = t ∧ j₁ + j₂ = m
    · have hB : ¬(r₁ + r₂ + 1 = t ∧ j₁ + j₂ = L + m) := by omega
      have hC : r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m := hkey.mpr (Or.inl hA)
      rw [ite_eq_left hC, ite_eq_left hA, ite_eq_right hB, add_zero]
    · by_cases hB : r₁ + r₂ + 1 = t ∧ j₁ + j₂ = L + m
      · have hC : r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m := hkey.mpr (Or.inr hB)
        rw [ite_eq_left hC, ite_eq_right hA, ite_eq_left hB, zero_add]
      · have hC : ¬(r₁ * L + j₁ + (r₂ * L + j₂) = t * L + m) := fun h => by
          rcases hkey.mp h with h1 | h2
          · exact hA h1
          · exact hB h2
        rw [ite_eq_right hC, ite_eq_right hA, ite_eq_right hB, add_zero]
  rw [hinner]
  congr 1
  · split_ifs with ht
    · apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      simp [ht]
    · simp [ht]
  · split_ifs with ht
    · apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      simp [ht]
    · simp [ht]

/-! ### Low/high half extraction of Kronecker products -/

lemma pack_lo_hi {b L : ℕ} (c : ℕ → ℕ) (hc : ∀ k < 2 * L, c k < 2 ^ b) :
    ((∑ k ∈ range (2 * L), c k * (2 ^ b) ^ k) &&& ((1 <<< (b * L)) - 1)
      = ∑ m ∈ range L, c m * (2 ^ b) ^ m) ∧
    ((∑ k ∈ range (2 * L), c k * (2 ^ b) ^ k) >>> (b * L)
      = ∑ m ∈ range L, c (L + m) * (2 ^ b) ^ m) := by
  set B := 2 ^ b
  have hB_pos : 0 < B ^ L := pow_pos (Nat.two_pow_pos b) L
  have hsplit : ∑ k ∈ range (2 * L), c k * B ^ k
      = (∑ m ∈ range L, c m * B ^ m) + B ^ L * (∑ m ∈ range L, c (L + m) * B ^ m) := by
    rw [show 2 * L = L + L by omega, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro m _
    rw [pow_add]; ring
  have hlo_lt : ∑ m ∈ range L, c m * B ^ m < B ^ L :=
    sum_lt_pow L c (fun m hm => hc m (by omega))
  have hpow : 2 ^ (b * L) = B ^ L := by rw [pow_mul]
  constructor
  · have hmask : (1 <<< (b * L)) - 1 = 2 ^ (b * L) - 1 := by simp [Nat.shiftLeft_eq]
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, hpow, hsplit,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  · rw [Nat.shiftRight_eq_div_pow, hpow, hsplit,
        Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hlo_lt, zero_add]

/-! ### Symmetry reduction lemmas -/

lemma sym_pair_sum (K t : ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ r s, F r s = F s r) :
    (∑ r ∈ range K,
      if r ≤ t ∧ t - r < K then
        if r < t - r then 2 * F r (t - r)
        else if r = t - r then F r r
        else 0
      else 0)
    = ∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ = t then F r₁ r₂ else 0 := by
  have hinner : ∀ r₁ ∈ range K,
      (∑ r₂ ∈ range K, if r₁ + r₂ = t then F r₁ r₂ else 0)
        = if r₁ ≤ t ∧ t - r₁ < K then F r₁ (t - r₁) else 0 := by
    intro r₁ _
    by_cases h : r₁ ≤ t ∧ t - r₁ < K
    · rw [ite_eq_left h]
      rw [Finset.sum_eq_single (t - r₁)]
      · rw [ite_eq_left (by omega)]
      · intro r₂ _ hne; rw [ite_eq_right (by omega)]
      · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero; intro r₂ hr₂
      have hr₂K := Finset.mem_range.mp hr₂
      rw [ite_eq_right]; omega
  rw [Finset.sum_congr rfl hinner]
  set g : ℕ → ℕ := fun r => if r ≤ t ∧ t - r < K then F r (t - r) else 0
  have h1 : ∑ r ∈ range K, g r
      = (∑ r ∈ range K, if r < t - r then g r else 0) +
        (∑ r ∈ range K, if r = t - r then g r else 0) +
        (∑ r ∈ range K, if t - r < r then g r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rcases lt_trichotomy r (t - r) with hlt | heq | hgt
    · have h1 : ¬(r = t - r) := ne_of_lt hlt
      have h2 : ¬(t - r < r) := not_lt.mpr (le_of_lt hlt)
      rw [ite_eq_left hlt, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
    · have h1 : ¬(r < t - r) := by omega
      have h2 : ¬(t - r < r) := by omega
      rw [ite_eq_right h1, ite_eq_left heq, ite_eq_right h2, zero_add, add_zero]
    · have h1 : ¬(r < t - r) := not_lt.mpr (le_of_lt hgt)
      have h2 : ¬(r = t - r) := ne_of_gt hgt
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hgt, add_zero, zero_add]
  have hgt_eq : (∑ r ∈ range K, if t - r < r then g r else 0)
      = ∑ r ∈ range K, if r < t - r then g r else 0 := by
    refine Finset.sum_bij' (fun r _ => if r ≤ t ∧ t - r < K then t - r else r)
      (fun r _ => if r ≤ t ∧ t - r < K then t - r else r) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      split_ifs with h
      · exact Finset.mem_range.mpr h.2
      · exact hr
    · intro r hr
      split_ifs with h
      · exact Finset.mem_range.mpr h.2
      · exact hr
    · intro r hr
      have hrK := Finset.mem_range.mp hr
      split_ifs with h1 h2
      · omega
      · exfalso; apply h2; omega
      · rfl
    · intro r hr
      have hrK := Finset.mem_range.mp hr
      split_ifs with h1 h2
      · omega
      · exfalso; apply h2; omega
      · rfl
    · intro r hr
      have hrK := Finset.mem_range.mp hr
      by_cases h : r ≤ t ∧ t - r < K
      · simp only [h, and_self, ite_true, g]
        have h' : t - r ≤ t ∧ t - (t - r) < K := by omega
        simp only [h', and_self, ite_true]
        have hsub : t - (t - r) = r := by omega
        rw [hsub]
        split_ifs with hlt1
        · exact hF r (t - r)
        · omega
      · simp only [h, ite_false, g]
        split_ifs <;> rfl
  rw [h1, hgt_eq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  simp only [g]
  by_cases h : r ≤ t ∧ t - r < K
  · simp only [h, and_self, ite_true]
    rcases lt_trichotomy r (t - r) with hlt | heq | hgt
    · have hne : ¬(r = t - r) := ne_of_lt hlt
      simp only [ite_eq_left hlt, ite_eq_right hne, add_zero]; ring
    · have hnl : ¬(r < t - r) := by omega
      simp only [ite_eq_right hnl, ite_eq_left heq, zero_add, add_zero]
      rw [← heq]
    · have hnl : ¬(r < t - r) := not_lt.mpr (le_of_lt hgt)
      have hne : ¬(r = t - r) := ne_of_gt hgt
      simp only [ite_eq_right hnl, ite_eq_right hne, add_zero]
  · simp only [h, ite_false]; split_ifs <;> simp

lemma pairLo_eq (b L : ℕ) (X : ℕ → ℕ) (K t : ℕ) :
    pairLo b L X K t = ∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
      if r₁ + r₂ = t then (X r₁ * X r₂) &&& ((1 <<< (b * L)) - 1) else 0 :=
  sym_pair_sum K t (fun r s => (X r * X s) &&& ((1 <<< (b * L)) - 1))
    (fun r s => by rw [mul_comm])

lemma pairHi_eq (b L : ℕ) (X : ℕ → ℕ) (K t : ℕ) :
    pairHi b L X K t = ∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
      if r₁ + r₂ + 1 = t then (X r₁ * X r₂) >>> (b * L) else 0 := by
  cases t with
  | zero =>
    unfold pairHi
    have h1 : ∀ r ∈ range K,
        (if r + 1 ≤ 0 ∧ 0 - 1 - r < K then
          if r < 0 - 1 - r then 2 * ((X r * X (0 - 1 - r)) >>> (b * L))
          else if r = 0 - 1 - r then (X r * X r) >>> (b * L) else 0 else 0) = 0 := by
      intro r _; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const_zero]
    symm; apply Finset.sum_eq_zero; intro r₁ _; apply Finset.sum_eq_zero; intro r₂ _; simp
  | succ t' =>
    have hsub : ∀ r, r + 1 ≤ t' + 1 ↔ r ≤ t' := fun r => by omega
    have hsub2 : ∀ r, t' + 1 - 1 - r = t' - r := fun r => by omega
    have hlhs : pairHi b L X K (t' + 1)
        = ∑ r ∈ range K,
            if r ≤ t' ∧ t' - r < K then
              if r < t' - r then 2 * ((X r * X (t' - r)) >>> (b * L))
              else if r = t' - r then (X r * X r) >>> (b * L)
              else 0
            else 0 := by
      unfold pairHi
      apply Finset.sum_congr rfl; intro r _
      simp only [hsub, hsub2]
    rw [hlhs, sym_pair_sum K t' (fun r s => (X r * X s) >>> (b * L)) (fun r s => by rw [mul_comm])]
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    have hiff : r₁ + r₂ = t' ↔ r₁ + r₂ + 1 = t' + 1 := by omega
    simp only [hiff]

lemma cnt0_eq (K t : ℕ) :
    cnt0 K t = ∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ = t then 1 else 0 := by
  unfold cnt0
  apply Finset.sum_congr rfl; intro r₁ _
  by_cases h : r₁ ≤ t ∧ t - r₁ < K
  · rw [ite_eq_left h, Finset.sum_eq_single (t - r₁)]
    · rw [ite_eq_left (by omega)]
    · intro r₂ _ hne; rw [ite_eq_right (by omega)]
    · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
  · rw [ite_eq_right h]; symm; apply Finset.sum_eq_zero; intro r₂ hr₂
    have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega

lemma cnt1_eq (K t : ℕ) :
    cnt1 K t = ∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ + 1 = t then 1 else 0 := by
  unfold cnt1
  apply Finset.sum_congr rfl; intro r₁ _
  by_cases h : r₁ + 1 ≤ t ∧ t - 1 - r₁ < K
  · rw [ite_eq_left h, Finset.sum_eq_single (t - 1 - r₁)]
    · rw [ite_eq_left (by omega)]
    · intro r₂ _ hne; rw [ite_eq_right (by omega)]
    · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
  · rw [ite_eq_right h]; symm; apply Finset.sum_eq_zero; intro r₂ hr₂
    have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega

/-! ### Per-block soundness & Master Block-Decomposed Certificate -/

lemma checkInBlock_sound {b fuelL L xmax SXr Xr : ℕ}
    (hb : 2 ≤ b) (hfuelL : L < 2 ^ fuelL)
    (hxmax_lt : xmax < 2 ^ (b - 1))
    (hL_xmax_lt : L * xmax < 2 ^ b - 1)
    (hchk : checkInBlock b fuelL L xmax SXr Xr = true) :
    (Xr < (2 ^ b) ^ L) ∧
    (∀ j < L, digit (2 ^ b) Xr j ≤ xmax) ∧
    (∑ j ∈ range L, digit (2 ^ b) Xr j = SXr) := by
  unfold checkInBlock at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hchk
  have hX_guard : Xr &&& (repOnes b fuelL L <<< (b - 1)) = 0 := Nat.eq_of_beq_eq_true h1
  have hX_add : Xr + (xmax * repOnes b fuelL L - Xr) = xmax * repOnes b fuelL L := Nat.eq_of_beq_eq_true h2
  have hDX_guard : (xmax * repOnes b fuelL L - Xr) &&& (repOnes b fuelL L <<< (b - 1)) = 0 := Nat.eq_of_beq_eq_true h3
  have hSX_mod : Xr % (2 ^ b - 1) = SXr := by
    have hsh : (1 <<< b) - 1 = 2 ^ b - 1 := by simp [Nat.shiftLeft_eq]
    rw [hsh] at h4; exact Nat.eq_of_beq_eq_true h4
  set B := 2 ^ b
  have hB2 : 2 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  have hR : repOnes b fuelL L = ∑ j ∈ range L, B ^ j := repOnes_eq_sum b fuelL L hfuelL
  have hX_lt : Xr < B ^ L := by
    have hMR_lt : xmax * repOnes b fuelL L < B ^ L := by
      rw [hR, Finset.mul_sum]
      exact sum_lt_pow L (fun _ => xmax) (fun _ _ =>
        lt_trans hxmax_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
    omega
  have hX_sum : Xr = ∑ j ∈ range L, digit B Xr j * B ^ j := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hX_lt]
  have hu_lt_H := digit_lt_half_of_guard hb hfuelL hX_guard
  have hu_le := guard_cert_le hb hfuelL (digit B Xr) hu_lt_H hX_sum hxmax_lt hX_add hDX_guard
  have hsum_le : ∑ j ∈ range L, digit B Xr j ≤ L * xmax := by
    calc ∑ j ∈ range L, digit B Xr j
        ≤ ∑ _j ∈ range L, xmax := Finset.sum_le_sum (fun j hj => hu_le j (Finset.mem_range.mp hj))
      _ = L * xmax := by simp
  have hsum_eq : ∑ j ∈ range L, digit B Xr j = SXr := by
    rw [sum_digit_eq_mod hB2 hX_lt (lt_of_le_of_lt hsum_le hL_xmax_lt), hSX_mod]
  exact ⟨hX_lt, hu_le, hsum_eq⟩

/-- **Master Block-Decomposed Signed Autoconvolution Certificate**:
From `K` input block checks (`checkInBlock`) and `2 * K` output block checks (`checkOutBlock`),
proves `LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q`! -/
theorem block_signed_autoconv_radicalUpperBound
    {b fuelL L K xmax off M p q : ℕ}
    (X SX : ℕ → ℕ)
    (hb : 2 ≤ b) (hK : 0 < K) (hL : 0 < L) (hq : 0 < q)
    (hfuelL : L < 2 ^ fuelL)
    (hxmax_lt : xmax < 2 ^ (b - 1))
    (hL_xmax_lt : L * xmax < 2 ^ b - 1)
    (hpos_bound : K * L * (xmax ^ 2 + off ^ 2) + M < 2 ^ (b - 1))
    (hneg_bound : 2 * (K * L) * (xmax * off) + M < 2 ^ (b - 1))
    (hS : K * L * off < ∑ r ∈ range K, SX r)
    (hratio : 2 * (K * L) * M * q ≤ p * (∑ r ∈ range K, SX r - K * L * off) ^ 2)
    (hIn : ∀ r < K, checkInBlock b fuelL L xmax (SX r) (X r) = true)
    (hOut : ∀ t < 2 * K, checkOutBlock b fuelL L K off M X t = true) :
    LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(↑p, 1)] q := by
  set B := 2 ^ b
  set u : ℕ → ℕ := blockDigit B L X
  set v : ℕ → ℕ := fun _ => off
  have hN : 0 < K * L := Nat.mul_pos hK hL
  have hR : repOnes b fuelL L = ∑ j ∈ range L, B ^ j := repOnes_eq_sum b fuelL L hfuelL
  have hQ0_sum : off * repOnes b fuelL L = ∑ j ∈ range L, off * B ^ j := by
    rw [hR, Finset.mul_sum]
  have hBlk : ∀ r < K, (X r < B ^ L) ∧ (∀ j < L, digit B (X r) j ≤ xmax) ∧
      (∑ j ∈ range L, digit B (X r) j = SX r) :=
    fun r hr => checkInBlock_sound hb hfuelL hxmax_lt hL_xmax_lt (hIn r hr)
  have hXr_sum : ∀ r < K, X r = ∑ j ∈ range L, digit B (X r) j * B ^ j := by
    intro r hr
    rw [sum_digit_pow, Nat.mod_eq_of_lt (hBlk r hr).1]
  have hu_at : ∀ r j, j < L → u (r * L + j) = digit B (X r) j := by
    intro r j hj
    unfold u blockDigit
    rw [mul_comm r L, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hsumU : ∑ i ∈ range (K * L), u i = ∑ r ∈ range K, SX r := by
    rw [sum_range_mul_eq K L u]
    apply Finset.sum_congr rfl; intro r hr
    have hrK := Finset.mem_range.mp hr
    rw [Finset.sum_congr rfl (fun j hj => hu_at r j (Finset.mem_range.mp hj))]
    exact (hBlk r hrK).2.2
  have hsumV : ∑ _i ∈ range (K * L), v _i = K * L * off := by simp [v]
  have hu_le : ∀ i < K * L, u i ≤ xmax := by
    intro i hi
    have hdiv : i / L < K := (Nat.div_lt_iff_lt_mul hL).mpr hi
    exact (hBlk (i / L) hdiv).2.1 (i % L) (Nat.mod_lt i hL)
  have hOutBounds : ∀ t < 2 * K, ∀ m < L,
      (conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m)
        ≤ 2 * crossConv (K * L) u v (t * L + m) + M) ∧
      (2 * crossConv (K * L) u v (t * L + m)
        ≤ conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m) + M) := by
    intro t ht
    have hct := hOut t ht
    unfold checkOutBlock at hct
    simp only [Bool.and_eq_true] at hct
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hct
    have hHi_add := Nat.eq_of_beq_eq_true hc1
    have hHi_guard := Nat.eq_of_beq_eq_true hc2
    have hLo_add := Nat.eq_of_beq_eq_true hc3
    have hLo_guard := Nat.eq_of_beq_eq_true hc4
    have hL_xmax2_lt : L * xmax ^ 2 < B := by
      have h1 : L * xmax ^ 2 ≤ K * L * xmax ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left L hK)
      have h2 : K * L * xmax ^ 2 ≤ K * L * (xmax ^ 2 + off ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have h3 : 2 ^ (b - 1) < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hL_off2_lt : L * off ^ 2 < B := by
      have h1 : L * off ^ 2 ≤ K * L * off ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left L hK)
      have h2 : K * L * off ^ 2 ≤ K * L * (xmax ^ 2 + off ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      have h3 : 2 ^ (b - 1) < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hpair_prod : ∀ r₁ < K, ∀ r₂ < K,
        X r₁ * X r₂ = ∑ k ∈ range (2 * L),
          crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) k * B ^ k := by
      intro r₁ hr₁ r₂ hr₂
      rw [hXr_sum r₁ hr₁, hXr_sum r₂ hr₂, mul_pack]
      apply Finset.sum_congr rfl; intro k _
      congr 1; unfold crossConv
      apply Finset.sum_congr rfl; intro j₁ hj₁
      apply Finset.sum_congr rfl; intro j₂ hj₂
      dsimp only; rw [hu_at r₁ j₁ (Finset.mem_range.mp hj₁), hu_at r₂ j₂ (Finset.mem_range.mp hj₂)]
    have hpair_lt : ∀ r₁ < K, ∀ r₂ < K, ∀ k < 2 * L,
        crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) k < B := by
      intro r₁ hr₁ r₂ hr₂ k _
      have h1 := crossConv_le L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) xmax xmax
        (fun j hj => by rw [hu_at r₁ j hj]; exact (hBlk r₁ hr₁).2.1 j hj)
        (fun j hj => by rw [hu_at r₂ j hj]; exact (hBlk r₂ hr₂).2.1 j hj) k
      rw [← sq] at h1
      exact lt_of_le_of_lt h1 hL_xmax2_lt
    have hQ0sq_prod : (off * repOnes b fuelL L) * (off * repOnes b fuelL L)
        = ∑ k ∈ range (2 * L), conv L (fun _ => off) k * B ^ k := by
      rw [hQ0_sum, sq_pack]
    have hQ0sq_lt : ∀ k < 2 * L, conv L (fun _ => off) k < B := by
      intro k _
      exact lt_of_le_of_lt (conv_le L (fun _ => off) off (fun _ _ => le_rfl) k) hL_off2_lt
    have hP_eq : blkPos b fuelL L K off X t
        = ∑ m ∈ range L, (conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m)) * B ^ m := by
      unfold blkPos; dsimp only
      rw [pairLo_eq, pairHi_eq, cnt0_eq, cnt1_eq]
      have hLoX : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
            if r₁ + r₂ = t then (X r₁ * X r₂) &&& ((1 <<< (b * L)) - 1) else 0)
          = ∑ m ∈ range L, (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) m else 0) * B ^ m := by
        have hstep : ∀ r₁ ∈ range K, ∀ r₂ ∈ range K,
            (if r₁ + r₂ = t then (X r₁ * X r₂) &&& ((1 <<< (b * L)) - 1) else 0)
              = ∑ m ∈ range L, (if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) m else 0) * B ^ m := by
          intro r₁ hr₁ r₂ hr₂
          split_ifs with heq
          · rw [hpair_prod r₁ (Finset.mem_range.mp hr₁) r₂ (Finset.mem_range.mp hr₂)]
            exact (pack_lo_hi _ (hpair_lt r₁ (Finset.mem_range.mp hr₁) r₂ (Finset.mem_range.mp hr₂))).1
          · simp
        rw [Finset.sum_congr rfl (fun r₁ hr₁ => Finset.sum_congr rfl (fun r₂ hr₂ => hstep r₁ hr₁ r₂ hr₂))]
        rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_mul]
      have hHiX : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
            if r₁ + r₂ + 1 = t then (X r₁ * X r₂) >>> (b * L) else 0)
          = ∑ m ∈ range L, (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) (L + m) else 0) * B ^ m := by
        have hstep : ∀ r₁ ∈ range K, ∀ r₂ ∈ range K,
            (if r₁ + r₂ + 1 = t then (X r₁ * X r₂) >>> (b * L) else 0)
              = ∑ m ∈ range L, (if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun j => u (r₂ * L + j)) (L + m) else 0) * B ^ m := by
          intro r₁ hr₁ r₂ hr₂
          split_ifs with heq
          · rw [hpair_prod r₁ (Finset.mem_range.mp hr₁) r₂ (Finset.mem_range.mp hr₂)]
            exact (pack_lo_hi _ (hpair_lt r₁ (Finset.mem_range.mp hr₁) r₂ (Finset.mem_range.mp hr₂))).2
          · simp
        rw [Finset.sum_congr rfl (fun r₁ hr₁ => Finset.sum_congr rfl (fun r₂ hr₂ => hstep r₁ hr₁ r₂ hr₂))]
        rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_mul]
      have hLoQ : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ = t then 1 else 0) *
            (((off * repOnes b fuelL L) * (off * repOnes b fuelL L)) &&& ((1 <<< (b * L)) - 1))
          = ∑ m ∈ range L, (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ = t then crossConv L (fun _ => off) (fun _ => off) m else 0) * B ^ m := by
        rw [hQ0sq_prod, (pack_lo_hi _ hQ0sq_lt).1, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        have h1 : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ = t then 1 else 0) *
            (conv L (fun _ => off) m * B ^ m)
            = ((∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ = t then 1 else 0) * conv L (fun _ => off) m) * B ^ m := by ring
        rw [h1]; congr 1
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₂ _
        split_ifs <;> simp [conv, crossConv]
      have hHiQ : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ + 1 = t then 1 else 0) *
            (((off * repOnes b fuelL L) * (off * repOnes b fuelL L)) >>> (b * L))
          = ∑ m ∈ range L, (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ + 1 = t then crossConv L (fun _ => off) (fun _ => off) (L + m) else 0) * B ^ m := by
        rw [hQ0sq_prod, (pack_lo_hi _ hQ0sq_lt).2, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        have h1 : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ + 1 = t then 1 else 0) *
            (conv L (fun _ => off) (L + m) * B ^ m)
            = ((∑ r₁ ∈ range K, ∑ r₂ ∈ range K, if r₁ + r₂ + 1 = t then 1 else 0) * conv L (fun _ => off) (L + m)) * B ^ m := by ring
        rw [h1]; congr 1
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₂ _
        split_ifs <;> simp [conv, crossConv]
      rw [hLoX, hHiX, hLoQ, hHiQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m hm
      have hmL := Finset.mem_range.mp hm
      have huD := crossConv_block_decomp K L hL u u t m hmL
      have hvD := crossConv_block_decomp K L hL v v t m hmL
      change _ = (crossConv (K * L) u u (t * L + m) + crossConv (K * L) v v (t * L + m)) * B ^ m
      rw [huD, hvD]
      simp only [v]
      ring
    have hQ_eq : blkNeg b fuelL L K off X t
        = ∑ m ∈ range L, (2 * crossConv (K * L) u v (t * L + m)) * B ^ m := by
      unfold blkNeg; dsimp only
      have hKL_xo_lt : K * L * (xmax * off) < B := by
        have h2 : 2 ^ (b - 1) < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
        have h3 : K * L * (xmax * off) ≤ 2 * (K * L) * (xmax * off) := by
          have : 1 * (K * L * (xmax * off)) ≤ 2 * (K * L * (xmax * off)) := Nat.mul_le_mul_right _ (by omega)
          linarith
        omega
      have hsumX0_prod : sumX0 K X t * (off * repOnes b fuelL L)
          = ∑ k ∈ range (2 * L),
              (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
                if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) * B ^ k := by
        unfold sumX0
        rw [Finset.sum_mul]
        have hstep : ∀ r₁ ∈ range K,
            (if r₁ ≤ t ∧ t - r₁ < K then X r₁ else 0) * (off * repOnes b fuelL L)
              = ∑ k ∈ range (2 * L),
                  (∑ r₂ ∈ range K, if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) * B ^ k := by
          intro r₁ hr₁
          have hr₁K := Finset.mem_range.mp hr₁
          by_cases h : r₁ ≤ t ∧ t - r₁ < K
          · rw [ite_eq_left h, hXr_sum r₁ hr₁K, hQ0_sum, mul_pack]
            apply Finset.sum_congr rfl; intro k _
            congr 1
            rw [Finset.sum_eq_single (t - r₁)]
            · rw [ite_eq_left (by omega)]
              unfold crossConv
              apply Finset.sum_congr rfl; intro j₁ hj₁
              apply Finset.sum_congr rfl; intro j₂ _
              dsimp only; rw [hu_at r₁ j₁ (Finset.mem_range.mp hj₁)]
            · intro r₂ _ hne; rw [ite_eq_right (by omega)]
            · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
          · rw [ite_eq_right h, zero_mul]; symm
            apply Finset.sum_eq_zero; intro k _
            have hz : ∑ r₂ ∈ range K, (if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r₂ hr₂
              have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega
            rw [hz, zero_mul]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
      have hsumX0_lt : ∀ k < 2 * L,
          (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
            if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) < B := by
        intro k _
        have h1 : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0)
            ≤ ∑ _r₁ ∈ range K, L * (xmax * off) := by
          apply Finset.sum_le_sum; intro r₁ hr₁
          have hr₁K := Finset.mem_range.mp hr₁
          by_cases h : r₁ ≤ t ∧ t - r₁ < K
          · rw [Finset.sum_eq_single (t - r₁)]
            · rw [ite_eq_left (by omega)]
              exact crossConv_le L _ _ xmax off
                (fun j hj => by rw [hu_at r₁ j hj]; exact (hBlk r₁ hr₁K).2.1 j hj)
                (fun _ _ => le_rfl) k
            · intro r₂ _ hne; rw [ite_eq_right (by omega)]
            · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
          · have hz : ∑ r₂ ∈ range K, (if r₁ + r₂ = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r₂ hr₂
              have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega
            rw [hz]; exact Nat.zero_le _
        have h2 : ∑ _r₁ ∈ range K, L * (xmax * off) = K * L * (xmax * off) := by simp [mul_assoc]
        omega
      have hsumX1_prod : sumX1 K X t * (off * repOnes b fuelL L)
          = ∑ k ∈ range (2 * L),
              (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
                if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) * B ^ k := by
        unfold sumX1
        rw [Finset.sum_mul]
        have hstep : ∀ r₁ ∈ range K,
            (if r₁ + 1 ≤ t ∧ t - 1 - r₁ < K then X r₁ else 0) * (off * repOnes b fuelL L)
              = ∑ k ∈ range (2 * L),
                  (∑ r₂ ∈ range K, if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) * B ^ k := by
          intro r₁ hr₁
          have hr₁K := Finset.mem_range.mp hr₁
          by_cases h : r₁ + 1 ≤ t ∧ t - 1 - r₁ < K
          · rw [ite_eq_left h, hXr_sum r₁ hr₁K, hQ0_sum, mul_pack]
            apply Finset.sum_congr rfl; intro k _
            congr 1
            rw [Finset.sum_eq_single (t - 1 - r₁)]
            · rw [ite_eq_left (by omega)]
              unfold crossConv
              apply Finset.sum_congr rfl; intro j₁ hj₁
              apply Finset.sum_congr rfl; intro j₂ _
              dsimp only; rw [hu_at r₁ j₁ (Finset.mem_range.mp hj₁)]
            · intro r₂ _ hne; rw [ite_eq_right (by omega)]
            · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
          · rw [ite_eq_right h, zero_mul]; symm
            apply Finset.sum_eq_zero; intro k _
            have hz : ∑ r₂ ∈ range K, (if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r₂ hr₂
              have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega
            rw [hz, zero_mul]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
      have hsumX1_lt : ∀ k < 2 * L,
          (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
            if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) < B := by
        intro k _
        have h1 : (∑ r₁ ∈ range K, ∑ r₂ ∈ range K,
              if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0)
            ≤ ∑ _r₁ ∈ range K, L * (xmax * off) := by
          apply Finset.sum_le_sum; intro r₁ hr₁
          have hr₁K := Finset.mem_range.mp hr₁
          by_cases h : r₁ + 1 ≤ t ∧ t - 1 - r₁ < K
          · rw [Finset.sum_eq_single (t - 1 - r₁)]
            · rw [ite_eq_left (by omega)]
              exact crossConv_le L _ _ xmax off
                (fun j hj => by rw [hu_at r₁ j hj]; exact (hBlk r₁ hr₁K).2.1 j hj)
                (fun _ _ => le_rfl) k
            · intro r₂ _ hne; rw [ite_eq_right (by omega)]
            · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
          · have hz : ∑ r₂ ∈ range K, (if r₁ + r₂ + 1 = t then crossConv L (fun j => u (r₁ * L + j)) (fun _ => off) k else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r₂ hr₂
              have := Finset.mem_range.mp hr₂; rw [ite_eq_right]; omega
            rw [hz]; exact Nat.zero_le _
        have h2 : ∑ _r₁ ∈ range K, L * (xmax * off) = K * L * (xmax * off) := by simp [mul_assoc]
        omega
      rw [hsumX0_prod, (pack_lo_hi _ hsumX0_lt).1, hsumX1_prod, (pack_lo_hi _ hsumX1_lt).2,
          ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hmL := Finset.mem_range.mp hm
      have hccD := crossConv_block_decomp K L hL u v t m hmL
      rw [hccD]; simp only [v]; ring
    have hpos_le : ∀ m, conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m)
        ≤ K * L * (xmax ^ 2 + off ^ 2) := by
      intro m
      have h1 := conv_le (K * L) u xmax hu_le (t * L + m)
      have h2 := conv_le (K * L) v off (fun _ _ => le_rfl) (t * L + m)
      have h3 : K * L * xmax ^ 2 + K * L * off ^ 2 = K * L * (xmax ^ 2 + off ^ 2) := by ring
      omega
    have hneg_le : ∀ m, 2 * crossConv (K * L) u v (t * L + m)
        ≤ 2 * (K * L) * (xmax * off) := by
      intro m
      have h1 := crossConv_le (K * L) u v xmax off hu_le (fun _ _ => le_rfl) (t * L + m)
      have h2 : 2 * (K * L * (xmax * off)) = 2 * (K * L) * (xmax * off) := by ring
      omega
    have hHi := guard_cert_le_diff hb hfuelL
      (fun m => conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m))
      (fun m => 2 * crossConv (K * L) u v (t * L + m))
      (fun m _ => by have := hpos_le m; omega)
      (fun m _ => by have := hneg_le m; omega)
      hP_eq hQ_eq hHi_add hHi_guard
    have hLo := guard_cert_le_diff hb hfuelL
      (fun m => 2 * crossConv (K * L) u v (t * L + m))
      (fun m => conv (K * L) u (t * L + m) + conv (K * L) v (t * L + m))
      (fun m _ => by have := hneg_le m; omega)
      (fun m _ => by have := hpos_le m; omega)
      hQ_eq hP_eq hLo_add hLo_guard
    exact fun m hm => ⟨hHi m hm, hLo m hm⟩
  have hAllHi : ∀ k < 2 * (K * L),
      conv (K * L) u k + conv (K * L) v k ≤ 2 * crossConv (K * L) u v k + M := by
    intro k hk
    have hdiv : k / L < 2 * K := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_assoc]; exact hk)
    have hmod : k % L < L := Nat.mod_lt k hL
    have heq : k / L * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
    rw [← heq]
    exact (hOutBounds (k / L) hdiv (k % L) hmod).1
  have hAllLo : ∀ k < 2 * (K * L),
      2 * crossConv (K * L) u v k ≤ conv (K * L) u k + conv (K * L) v k + M := by
    intro k hk
    have hdiv : k / L < 2 * K := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_assoc]; exact hk)
    have hmod : k % L < L := Nat.mod_lt k hL
    have heq : k / L * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
    rw [← heq]
    exact (hOutBounds (k / L) hdiv (k % L) hmod).2
  exact signedAutoconvolution_radicalUpperBound_of_steps u v hN hS hq hsumU hsumV hAllHi hAllLo hratio

end LeapsInBounds.Proofs.StepCert
