module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# O(1) Guard-Bit & Mod-(B-1) Kronecker Certificates in Pure `ℕ`

This module provides pure kernel-checked (`decide +kernel`, zero `native_decide`)
certificates for discrete autoconvolutions and cross-correlations of step functions
using Kronecker substitution in base `B = 2 ^ b`:

1. `repOnes b fuel L = ∑ k < L, (2 ^ b) ^ k` computed in `O(log L)` bit shifts.
2. **O(1) Guard-Bit Upper Bound (`guard_cert_le`)**: Given `C = ∑ k < L, c k * B^k`
   with `c k < 2^(b-1)` and `M < 2^(b-1)`, checking `C + D = M * R` and `D &&& G = 0`
   (where `D = M * R - C` and `G = R <<< (b - 1)`) proves `∀ k < L, c k ≤ M` in
   O(1) GMP kernel operations!
3. **O(1) Digit Sum (`sum_digit_eq_mod`)**: Casting out `B - 1` proves
   `∑ i < N, digit B A i = A % (B - 1)` in ONE GMP modulo operation!
4. **Reversed-Complement Check (`chkRevComp`)**: Divide-and-conquer bitwise check
   that `digit B A (N - 1 - j) + digit B C j = D` for all `j < N`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.StepCert

open Finset

/-- Discrete autoconvolution of `a` on indices `< N`. -/
def conv (N : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * a j else 0

/-- Discrete convolution of `a` and `b` on indices `< N`. -/
def crossConv (N : ℕ) (a b : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * b j else 0

/-- The `i`-th base-`B` digit of `Y`. -/
def digit (B Y i : ℕ) : ℕ := Y / B ^ i % B

/-- Balanced binary-tree packing of fixed-width bit chunks into one `ℕ`. -/
def packTree (s : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [x], _ => x
  | xs, fuel + 1 =>
    let m := xs.length / 2
    packTree s (xs.take m) fuel + (packTree s (xs.drop m) fuel <<< (s * m))
  | _, 0 => 0

/-- `∑ k ∈ range L, (2 ^ b) ^ k` computed by binary doubling (`L < 2 ^ fuel`). -/
def repOnes (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, L =>
    if L = 1 then 1
    else
      let m := L / 2
      let r := repOnes b fuel m
      if L % 2 = 0 then r + (r <<< (b * m))
      else 1 + ((r + (r <<< (b * m))) <<< b)

/-- Bitwise divide-and-conquer check that `digit (2^b) A (n - 1 - j) + digit (2^b) C j = D`
for all `j < n`. -/
def chkRevComp (b D : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, A, C, n =>
    if n ≤ 1 then
      if n = 0 then true
      else Nat.beq ((A &&& ((1 <<< b) - 1)) + (C &&& ((1 <<< b) - 1))) D
    else
      let m := n / 2
      let r := n - m
      let bm := b * m
      let br := b * r
      chkRevComp b D fuel (A >>> br) (C &&& ((1 <<< bm) - 1)) m &&
      chkRevComp b D fuel (A &&& ((1 <<< br) - 1)) (C >>> bm) r

/-! ### Basic digit and geometric sum lemmas -/

lemma digit_zero {B Y : ℕ} : digit B Y 0 = Y % B := by
  simp [digit]

theorem sum_digit_pow (B Y : ℕ) : ∀ n, ∑ i ∈ range n, digit B Y i * B ^ i = Y % B ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, digit]
    ring

theorem sum_lt_pow {B : ℕ} : ∀ (n : ℕ) (d : ℕ → ℕ),
    (∀ k < n, d k < B) → ∑ k ∈ range n, d k * B ^ k < B ^ n := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro d hd
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : ∑ k ∈ range n, d k * B ^ k < B ^ n := ih d (fun k hk => hd k (by omega))
    have h2 : d n + 1 ≤ B := hd n (by omega)
    have h3 : (d n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
    calc ∑ k ∈ range n, d k * B ^ k + d n * B ^ n
        < B ^ n + d n * B ^ n := Nat.add_lt_add_right h1 _
      _ = (d n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := h3
      _ = B ^ n * B := by ring

theorem digit_of_sum (B : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ m < n, d m < B) →
    ∀ k < n, digit B (∑ m ∈ range n, d m * B ^ m) k = d k := by
  intro n
  induction n with
  | zero => intro _ _ k hk; omega
  | succ n ih =>
    intro d hd k hk
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0 (by omega))
    have hrepr : ∑ m ∈ range (n + 1), d m * B ^ m
        = d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro m _; ring
    rw [hrepr]
    have hd0 : d 0 < B := hd 0 (by omega)
    rcases k with _ | k
    · rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    · have hstep : digit B (d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m) (k + 1)
          = digit B (∑ m ∈ range n, d (m + 1) * B ^ m) k := by
        unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hd0, zero_add]
      rw [hstep]
      exact ih (fun m => d (m + 1)) (fun m hm => hd (m + 1) (by omega)) k (by omega)

theorem repOnes_eq_sum (b : ℕ) : ∀ fuel L, L < 2 ^ fuel →
    repOnes b fuel L = ∑ k ∈ range L, (2 ^ b) ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro L hL
    have : L = 0 := by simp at hL; omega
    subst this; simp [repOnes]
  | succ fuel ih =>
    intro L hL
    cases L with
    | zero => simp [repOnes]
    | succ L' =>
      simp only [repOnes]
      set L := L' + 1
      split_ifs with h1 h2
      · rw [h1]; simp
      · have hm : L / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hr := ih (L / 2) hm
        rw [hr, Nat.shiftLeft_eq]
        have hL2 : L = L / 2 + L / 2 := by omega
        conv_rhs => rw [hL2, Finset.sum_range_add]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add, pow_mul, mul_comm]
      · have hm : L / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hr := ih (L / 2) hm
        rw [hr, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        have hL2 : L = 1 + (L / 2 + L / 2) := by omega
        have hsum2 : (∑ x ∈ range (L / 2), (2 ^ b) ^ x) +
            (∑ x ∈ range (L / 2), (2 ^ b) ^ x) * 2 ^ (b * (L / 2))
            = ∑ x ∈ range (L / 2 + L / 2), (2 ^ b) ^ x := by
          rw [Finset.sum_range_add]
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [pow_add, pow_mul, mul_comm]
        rw [hsum2]
        conv_rhs => rw [hL2, add_comm 1, Finset.sum_range_succ']
        rw [add_comm 1, pow_zero, Finset.sum_mul]
        congr 1

/-! ### Bit-level digit lemmas and O(1) Guard-Bit Certificate -/

lemma testBit_digit (b X k j : ℕ) (hj : j < b) :
    (digit (2 ^ b) X k).testBit j = X.testBit (b * k + j) := by
  unfold digit
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      ← pow_mul, Nat.testBit_div_two_pow, add_comm]

lemma lt_two_pow_pred_of_testBit_false {b x : ℕ} (hb : 1 ≤ b)
    (hx : x < 2 ^ b) (hbit : x.testBit (b - 1) = false) :
    x < 2 ^ (b - 1) := by
  have hb_eq : b = (b - 1) + 1 := by omega
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [hb_eq, pow_succ]
    ring
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hmod : (x / 2 ^ (b - 1)) % 2 ≠ 1 := by simpa using hbit
  have hdiv_lt : x / 2 ^ (b - 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← h2b]; exact hx)
  have hdiv_zero : x / 2 ^ (b - 1) = 0 := by
    generalize x / 2 ^ (b - 1) = q at hmod hdiv_lt ⊢; omega
  by_contra hge
  push Not at hge
  have hpos : 1 ≤ x / 2 ^ (b - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
  omega

lemma digit_lt_half_of_guard {b fuel L X : ℕ} (hb : 2 ≤ b) (hfuel : L < 2 ^ fuel)
    (hguard : X &&& (repOnes b fuel L <<< (b - 1)) = 0) :
    ∀ k < L, digit (2 ^ b) X k < 2 ^ (b - 1) := by
  intro k hk
  set B := 2 ^ b
  set H := 2 ^ (b - 1)
  have hH_lt_B : H < B := Nat.pow_lt_pow_right (by omega) (by omega)
  have hG_sum : repOnes b fuel L <<< (b - 1) = ∑ j ∈ range L, H * B ^ j := by
    rw [Nat.shiftLeft_eq, repOnes_eq_sum b fuel L hfuel, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  have hG_dig : digit B (repOnes b fuel L <<< (b - 1)) k = H := by
    rw [hG_sum]
    exact digit_of_sum B L (fun _ => H) (fun _ _ => hH_lt_B) k hk
  have hG_bit : (repOnes b fuel L <<< (b - 1)).testBit (b * k + (b - 1)) = true := by
    rw [← testBit_digit b _ k (b - 1) (by omega), hG_dig]
    exact Nat.testBit_two_pow_self
  have hand : (X &&& (repOnes b fuel L <<< (b - 1))).testBit (b * k + (b - 1)) = false := by
    rw [hguard]; simp
  rw [Nat.testBit_and, hG_bit, Bool.and_true] at hand
  have hdig_bit : (digit B X k).testBit (b - 1) = false := by
    rw [testBit_digit b X k (b - 1) (by omega)]; exact hand
  have hdig_lt : digit B X k < B := Nat.mod_lt _ (Nat.two_pow_pos b)
  exact lt_two_pow_pred_of_testBit_false (by omega) hdig_lt hdig_bit

/-- **O(1) Guard-Bit Upper Bound Certificate**:
If `C = ∑ k < L, c k * (2^b)^k` with `c k < 2^(b-1)` and `M < 2^(b-1)`,
and `D := M * repOnes b fuel L - C` satisfies `C + D = M * repOnes b fuel L`
and `D &&& (repOnes b fuel L <<< (b - 1)) = 0`, then `c k ≤ M` for all `k < L`. -/
theorem guard_cert_le {b fuel L M C : ℕ} (hb : 2 ≤ b) (hfuel : L < 2 ^ fuel)
    (c : ℕ → ℕ) (hc_lt : ∀ k < L, c k < 2 ^ (b - 1))
    (hC : C = ∑ k ∈ range L, c k * (2 ^ b) ^ k)
    (hM : M < 2 ^ (b - 1))
    (hadd : C + (M * repOnes b fuel L - C) = M * repOnes b fuel L)
    (hguard : (M * repOnes b fuel L - C) &&& (repOnes b fuel L <<< (b - 1)) = 0) :
    ∀ k < L, c k ≤ M := by
  set B := 2 ^ b
  set H := 2 ^ (b - 1)
  set R := repOnes b fuel L
  set D := M * R - C
  have hB_eq : B = H + H := by
    have : b = (b - 1) + 1 := by omega
    show 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1)
    conv_lhs => rw [this, pow_succ]
    ring
  have hM_lt_B : M < B := by omega
  have hR : R = ∑ k ∈ range L, B ^ k := repOnes_eq_sum b fuel L hfuel
  have hMR_sum : M * R = ∑ k ∈ range L, M * B ^ k := by
    rw [hR, Finset.mul_sum]
  have hMR_lt : M * R < B ^ L := by
    rw [hMR_sum]
    exact sum_lt_pow L (fun _ => M) (fun _ _ => hM_lt_B)
  have hD_lt : D < B ^ L := lt_of_le_of_lt (by omega : D ≤ M * R) hMR_lt
  have hD_sum : ∑ k ∈ range L, digit B D k * B ^ k = D := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hD_lt]
  have hd_lt_H : ∀ k < L, digit B D k < H :=
    digit_lt_half_of_guard hb hfuel hguard
  have hcd_lt_B : ∀ k < L, c k + digit B D k < B := by
    intro k hk
    have h1 := hc_lt k hk
    have h2 := hd_lt_H k hk
    omega
  have hsum_eq : ∑ k ∈ range L, (c k + digit B D k) * B ^ k = ∑ k ∈ range L, M * B ^ k := by
    calc ∑ k ∈ range L, (c k + digit B D k) * B ^ k
        = (∑ k ∈ range L, c k * B ^ k) + (∑ k ∈ range L, digit B D k * B ^ k) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = C + D := by rw [← hC, hD_sum]
      _ = M * R := hadd
      _ = ∑ k ∈ range L, M * B ^ k := hMR_sum
  intro k hk
  have hdig1 := digit_of_sum B L (fun j => c j + digit B D j) hcd_lt_B k hk
  have hdig2 := digit_of_sum B L (fun _ => M) (fun _ _ => hM_lt_B) k hk
  rw [hsum_eq] at hdig1
  have heq : c k + digit B D k = M := hdig1.symm.trans hdig2
  omega

/-- **O(1) Exact Digit Sum (Casting out `B - 1`)**:
If `A < B ^ N` and `∑ i < N, digit B A i < B - 1`, then `∑ i < N, digit B A i = A % (B - 1)`. -/
theorem sum_digit_eq_mod {B N A : ℕ} (hB : 2 ≤ B) (hA : A < B ^ N)
    (hsum_lt : ∑ i ∈ range N, digit B A i < B - 1) :
    ∑ i ∈ range N, digit B A i = A % (B - 1) := by
  have hB1 : B ≡ 1 [MOD (B - 1)] := by
    rw [Nat.ModEq]
    have hBeq : B = 1 + (B - 1) := by omega
    calc B % (B - 1) = (1 + (B - 1)) % (B - 1) := by rw [← hBeq]
      _ = 1 % (B - 1) := Nat.add_mod_right _ _
  have hmod : ∀ n, (∑ i ∈ range n, digit B A i * B ^ i) ≡ ∑ i ∈ range n, digit B A i [MOD (B - 1)] := by
    intro n
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      apply Nat.ModEq.add ih
      have hpow : B ^ n ≡ 1 [MOD (B - 1)] := by simpa using hB1.pow n
      simpa using (Nat.ModEq.refl (digit B A n)).mul hpow
  have hA_eq : ∑ i ∈ range N, digit B A i * B ^ i = A := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hA]
  have hmodN : A ≡ ∑ i ∈ range N, digit B A i [MOD (B - 1)] := by
    simpa [hA_eq] using hmod N
  rw [Nat.ModEq, Nat.mod_eq_of_lt hsum_lt] at hmodN
  exact hmodN.symm

/-! ### Bitwise `chkRevComp` soundness -/

lemma digit_land_mask (b Y m k : ℕ) (hk : k < m) :
    digit (2 ^ b) (Y &&& ((1 <<< (b * m)) - 1)) k = digit (2 ^ b) Y k := by
  have hmask : (1 <<< (b * m)) - 1 = 2 ^ (b * m) - 1 := by simp [Nat.shiftLeft_eq]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  unfold digit
  have hpow : 2 ^ (b * m) = (2 ^ b) ^ k * (2 ^ b) ^ (m - k) := by
    rw [← pow_add, ← pow_mul]; congr 1; rw [show k + (m - k) = m by omega]
  rw [hpow, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self _ (by omega)

lemma digit_shiftRight_mul (b Y m k : ℕ) :
    digit (2 ^ b) (Y >>> (b * m)) k = digit (2 ^ b) Y (m + k) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; ring

theorem chkRevComp_sound (b D : ℕ) : ∀ (fuel A C n : ℕ),
    chkRevComp b D fuel A C n = true →
    ∀ j < n, digit (2 ^ b) A (n - 1 - j) + digit (2 ^ b) C j = D := by
  intro fuel
  induction fuel with
  | zero => intro A C n h; simp [chkRevComp] at h
  | succ fuel ih =>
    intro A C n h j hj
    simp only [chkRevComp] at h
    split_ifs at h with hn1 hn0
    · omega
    · have hj0 : j = 0 := by omega
      have hn : n = 1 := by omega
      subst hj0 hn
      simp only [Nat.sub_self, digit_zero]
      have hmask : (1 <<< b) - 1 = 2 ^ b - 1 := by simp [Nat.shiftLeft_eq]
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
      exact Nat.eq_of_beq_eq_true h
    · rw [Bool.and_eq_true] at h
      set m := n / 2
      set r := n - m
      by_cases hjm : j < m
      · have h1 := ih _ _ m h.1 j hjm
        rw [digit_shiftRight_mul, digit_land_mask b C m j hjm] at h1
        have hidx : r + (m - 1 - j) = n - 1 - j := by omega
        rwa [hidx] at h1
      · have hjr : j - m < r := by omega
        have h2 := ih _ _ r h.2 (j - m) hjr
        have hidx1 : r - 1 - (j - m) < r := by omega
        rw [digit_land_mask b A r (r - 1 - (j - m)) hidx1, digit_shiftRight_mul] at h2
        have hidxA : r - 1 - (j - m) = n - 1 - j := by omega
        have hidxC : m + (j - m) = j := by omega
        rwa [hidxA, hidxC] at h2

/-! ### Kronecker polynomial multiplication -/

theorem mul_pack (B N : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ range N, a i * B ^ i) * (∑ j ∈ range N, b j * B ^ j)
      = ∑ m ∈ range (2 * N), crossConv N a b m * B ^ m := by
  rw [Finset.sum_mul_sum]
  have h1 : ∀ i ∈ range N, ∀ j ∈ range N, a i * B ^ i * (b j * B ^ j)
      = ∑ m ∈ range (2 * N), if i + j = m then a i * b j * B ^ m else 0 := by
    intro i hi j hj
    rw [Finset.sum_ite_eq, ite_eq_left (by simp at hi hj ⊢; omega), pow_add]
    ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [crossConv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

theorem sq_pack (B N : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ range N, a i * B ^ i) * (∑ j ∈ range N, a j * B ^ j)
      = ∑ m ∈ range (2 * N), conv N a m * B ^ m := by
  simpa [conv, crossConv] using mul_pack B N a a

theorem crossConv_le (N : ℕ) (a b : ℕ → ℕ) (amax bmax : ℕ)
    (ha : ∀ i < N, a i ≤ amax) (hb : ∀ j < N, b j ≤ bmax) (m : ℕ) :
    crossConv N a b m ≤ N * (amax * bmax) := by
  unfold crossConv
  calc ∑ i ∈ range N, ∑ j ∈ range N, (if i + j = m then a i * b j else 0)
      ≤ ∑ i ∈ range N, (amax * bmax) := by
        apply Finset.sum_le_sum
        intro i hi
        calc ∑ j ∈ range N, (if i + j = m then a i * b j else 0)
            ≤ ∑ j ∈ range N, (if j = m - i then a i * b j else 0) := by
              apply Finset.sum_le_sum; intro j _
              split_ifs <;> first | exact le_rfl | omega
          _ = if m - i ∈ range N then a i * b (m - i) else 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ amax * bmax := by
              split_ifs with h
              · simp at hi h
                exact Nat.mul_le_mul (ha i hi) (hb _ h)
              · exact Nat.zero_le _
    _ = N * (amax * bmax) := by simp

theorem conv_le (N : ℕ) (a : ℕ → ℕ) (amax : ℕ) (ha : ∀ i < N, a i ≤ amax) (m : ℕ) :
    conv N a m ≤ N * amax ^ 2 := by
  simpa [conv, crossConv, sq] using crossConv_le N a a amax amax ha ha m

/-! ### Master Certificate Theorems -/

/-- **Master O(1) Autoconvolution Certificate (`C1a`)**:
Verifies `∑ i < N, digit (2^b) A i = S` and `∀ m < 2 * N, conv N (digit (2^b) A) m ≤ M`
using ONLY O(1) GMP kernel operations! -/
theorem autoconv_cert {b N fuelN fuel2N amax M S A : ℕ}
    (hb : 2 ≤ b)
    (hfuelN : N < 2 ^ fuelN) (hfuel2N : 2 * N < 2 ^ fuel2N)
    (hamax_lt : amax < 2 ^ (b - 1))
    (hN_amax2 : N * amax ^ 2 < 2 ^ (b - 1))
    (hN_amax_lt : N * amax < 2 ^ b - 1)
    (hM_lt : M < 2 ^ (b - 1))
    (hA_guard : A &&& (repOnes b fuelN N <<< (b - 1)) = 0)
    (hA_add : A + (amax * repOnes b fuelN N - A) = amax * repOnes b fuelN N)
    (hDA_guard : (amax * repOnes b fuelN N - A) &&& (repOnes b fuelN N <<< (b - 1)) = 0)
    (hS_mod : A % (2 ^ b - 1) = S)
    (hM_add : A * A + (M * repOnes b fuel2N (2 * N) - A * A) = M * repOnes b fuel2N (2 * N))
    (hDM_guard : (M * repOnes b fuel2N (2 * N) - A * A) &&& (repOnes b fuel2N (2 * N) <<< (b - 1)) = 0) :
    (∑ i ∈ range N, digit (2 ^ b) A i = S) ∧
    (∀ m < 2 * N, conv N (digit (2 ^ b) A) m ≤ M) := by
  set B := 2 ^ b
  have hB2 : 2 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  have hRN : repOnes b fuelN N = ∑ i ∈ range N, B ^ i := repOnes_eq_sum b fuelN N hfuelN
  have hA_lt_BN : A < B ^ N := by
    have hMR_lt : amax * repOnes b fuelN N < B ^ N := by
      rw [hRN, Finset.mul_sum]
      exact sum_lt_pow N (fun _ => amax) (fun _ _ =>
        lt_trans hamax_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
    omega
  have hA_sum : A = ∑ i ∈ range N, digit B A i * B ^ i := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hA_lt_BN]
  have ha_lt_H : ∀ i < N, digit B A i < 2 ^ (b - 1) :=
    digit_lt_half_of_guard hb hfuelN hA_guard
  have ha_le : ∀ i < N, digit B A i ≤ amax :=
    guard_cert_le hb hfuelN (digit B A) ha_lt_H hA_sum hamax_lt hA_add hDA_guard
  have hsum_le : ∑ i ∈ range N, digit B A i ≤ N * amax := by
    calc ∑ i ∈ range N, digit B A i
        ≤ ∑ _i ∈ range N, amax := Finset.sum_le_sum (fun i hi => ha_le i (Finset.mem_range.mp hi))
      _ = N * amax := by simp
  have hsum_eq : ∑ i ∈ range N, digit B A i = S := by
    rw [sum_digit_eq_mod hB2 hA_lt_BN (lt_of_le_of_lt hsum_le hN_amax_lt), hS_mod]
  have hAA_sum : A * A = ∑ m ∈ range (2 * N), conv N (digit B A) m * B ^ m := by
    conv_lhs => rw [hA_sum]
    exact sq_pack B N (digit B A)
  have hconv_lt : ∀ m < 2 * N, conv N (digit B A) m < 2 ^ (b - 1) :=
    fun m _ => lt_of_le_of_lt (conv_le N (digit B A) amax ha_le m) hN_amax2
  have hconv_le : ∀ m < 2 * N, conv N (digit B A) m ≤ M :=
    guard_cert_le hb hfuel2N (conv N (digit B A)) hconv_lt hAA_sum hM_lt hM_add hDM_guard
  exact ⟨hsum_eq, hconv_le⟩

/-- **Master Minimum-Overlap Certificate (Erdős #36)**:
Verifies `∀ i < N, a i ≤ D`, `∑ i < N, a i = S`, and
`∀ k < 2 * N, crossConv N a (fun j => D - a (N - 1 - j)) k ≤ M`. -/
theorem overlap_cert {b N fuelRev fuel2N D M S A C : ℕ}
    (hb : 2 ≤ b)
    (hfuel2N : 2 * N < 2 ^ fuel2N)
    (hN_D2 : N * D ^ 2 < 2 ^ (b - 1))
    (hN_D_lt : N * D < 2 ^ b - 1)
    (hM_lt : M < 2 ^ (b - 1))
    (hA_lt : A < (2 ^ b) ^ N)
    (hC_lt : C < (2 ^ b) ^ N)
    (hRev : chkRevComp b D fuelRev A C N = true)
    (hS_mod : A % (2 ^ b - 1) = S)
    (hM_add : A * C + (M * repOnes b fuel2N (2 * N) - A * C) = M * repOnes b fuel2N (2 * N))
    (hDM_guard : (M * repOnes b fuel2N (2 * N) - A * C) &&& (repOnes b fuel2N (2 * N) <<< (b - 1)) = 0) :
    (∀ i < N, digit (2 ^ b) A i ≤ D) ∧
    (∑ i ∈ range N, digit (2 ^ b) A i = S) ∧
    (∀ k < 2 * N, crossConv N (digit (2 ^ b) A) (fun j => D - digit (2 ^ b) A (N - 1 - j)) k ≤ M) := by
  set B := 2 ^ b
  have hB2 : 2 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  have hrev_eq := chkRevComp_sound b D fuelRev A C N hRev
  have ha_le : ∀ i < N, digit B A i ≤ D := by
    intro i hi
    have := hrev_eq (N - 1 - i) (by omega)
    have hidx : N - 1 - (N - 1 - i) = i := by omega
    rw [hidx] at this
    change digit B A i + digit B C (N - 1 - i) = D at this
    omega
  have hc_eq : ∀ j < N, digit B C j = D - digit B A (N - 1 - j) := by
    intro j hj
    have := hrev_eq j hj
    change digit B A (N - 1 - j) + digit B C j = D at this
    omega
  have hc_le : ∀ j < N, digit B C j ≤ D := fun j hj => by rw [hc_eq j hj]; exact Nat.sub_le _ _
  have hsum_le : ∑ i ∈ range N, digit B A i ≤ N * D := by
    calc ∑ i ∈ range N, digit B A i
        ≤ ∑ _i ∈ range N, D := Finset.sum_le_sum (fun i hi => ha_le i (Finset.mem_range.mp hi))
      _ = N * D := by simp
  have hsum_eq : ∑ i ∈ range N, digit B A i = S := by
    rw [sum_digit_eq_mod hB2 hA_lt (lt_of_le_of_lt hsum_le hN_D_lt), hS_mod]
  have hA_sum : A = ∑ i ∈ range N, digit B A i * B ^ i := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hA_lt]
  have hC_sum : C = ∑ j ∈ range N, digit B C j * B ^ j := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hC_lt]
  have hAC_sum : A * C = ∑ m ∈ range (2 * N), crossConv N (digit B A) (digit B C) m * B ^ m := by
    conv_lhs => rw [hA_sum, hC_sum]
    exact mul_pack B N (digit B A) (digit B C)
  have hcc_lt : ∀ m < 2 * N, crossConv N (digit B A) (digit B C) m < 2 ^ (b - 1) := by
    intro m _
    have h1 := crossConv_le N (digit B A) (digit B C) D D ha_le hc_le m
    rw [← sq] at h1
    exact lt_of_le_of_lt h1 hN_D2
  have hcc_le : ∀ m < 2 * N, crossConv N (digit B A) (digit B C) m ≤ M :=
    guard_cert_le hb hfuel2N (crossConv N (digit B A) (digit B C)) hcc_lt hAC_sum hM_lt hM_add hDM_guard
  refine ⟨ha_le, hsum_eq, fun k hk => ?_⟩
  have hsame : crossConv N (digit B A) (fun j => D - digit B A (N - 1 - j)) k
      = crossConv N (digit B A) (digit B C) k := by
    unfold crossConv
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j hj
    rw [hc_eq j (Finset.mem_range.mp hj)]
  rw [hsame]
  exact hcc_le k hk

end LeapsInBounds.Proofs.StepCert
