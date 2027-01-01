module

public import LeapsInBounds.Statements.Autocorrelation
import LeapsInBounds.Proofs.StepCert.BlockSignedAutoconv
import LeapsInBounds.Proofs.SignedPatch.Blocks
import LeapsInBounds.Proofs.SignedPatch.Out00
import LeapsInBounds.Proofs.SignedPatch.Out01
import LeapsInBounds.Proofs.SignedPatch.Out02
import LeapsInBounds.Proofs.SignedPatch.Out03
import LeapsInBounds.Proofs.SignedPatch.Out04
import LeapsInBounds.Proofs.SignedPatch.Out05
import LeapsInBounds.Proofs.SignedPatch.Out06
import LeapsInBounds.Proofs.SignedPatch.Out07
import LeapsInBounds.Proofs.SignedPatch.Out08
import LeapsInBounds.Proofs.SignedPatch.Out09
import LeapsInBounds.Proofs.SignedPatch.Out10
import LeapsInBounds.Proofs.SignedPatch.Out11
import LeapsInBounds.Proofs.SignedPatch.Out12
import LeapsInBounds.Proofs.SignedPatch.Out13
import LeapsInBounds.Proofs.SignedPatch.Out14
import LeapsInBounds.Proofs.SignedPatch.Out15

/-!
# Formal Upper Bound for `signed-autoconvolution-supremum` (`N = 13,107,200`)

Source: `a.gz` (sha256:d2634e40b56c6897...)
Proves `C_{1d} ≤ 18338341157974129131866728620629924249600 / 12635806950703098094294178781836968439721 ≈ 1.4512995671363691`
using block-decomposed (K=8, L=1,638,400) pure-kernel O(1) guard-bit Kronecker verification
(default `LEAN_NAT_MAX_SIZE`, zero `sorry`, zero `native_decide`; axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace LeapsInBounds.Proofs.SignedPatch
open LeapsInBounds.Proofs.StepCert

private theorem h_params :
    (2 ≤ b) ∧ (0 < K) ∧ (0 < L) ∧ (0 < q) ∧
    (L < 2 ^ fuelL) ∧ (xmax < 2 ^ (b - 1)) ∧ (L * xmax < 2 ^ b - 1) ∧
    (K * L * (xmax ^ 2 + off ^ 2) + M < 2 ^ (b - 1)) ∧
    (2 * (K * L) * (xmax * off) + M < 2 ^ (b - 1)) ∧
    (K * L * off < ∑ r ∈ Finset.range K, SX r) ∧
    (2 * (K * L) * M * q ≤ p * (∑ r ∈ Finset.range K, SX r - K * L * off) ^ 2) := by
  decide +kernel

private theorem hOut_all : ∀ t < 2 * K, checkOutBlock b fuelL L K off M X t = true := by
  intro t ht
  have ht2K : t < 16 := ht
  match t with
  | 0 => exact Out00.ok
  | 1 => exact Out01.ok
  | 2 => exact Out02.ok
  | 3 => exact Out03.ok
  | 4 => exact Out04.ok
  | 5 => exact Out05.ok
  | 6 => exact Out06.ok
  | 7 => exact Out07.ok
  | 8 => exact Out08.ok
  | 9 => exact Out09.ok
  | 10 => exact Out10.ok
  | 11 => exact Out11.ok
  | 12 => exact Out12.ok
  | 13 => exact Out13.ok
  | 14 => exact Out14.ok
  | 15 => exact Out15.ok
  | _ + 16 => omega

public theorem upper : LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [(18338341157974129131866728620629924249600, 1)] 12635806950703098094294178781836968439721 := by
  obtain ⟨hb, hK, hL, hq, hfL, hxmax, hLxmax, hpos, hneg, hS, hrat⟩ := h_params
  exact block_signed_autoconv_radicalUpperBound X SX hb hK hL hq hfL hxmax hLxmax hpos hneg hS hrat hIn_all hOut_all

end LeapsInBounds.Proofs.SignedPatch
