import OMAReductions.R_oeis_a290268_R2_H1_R1_H2_R1_H2_R1

/-!
Credit: @Falcury
Step https://lefttosolve.com/p/oeis-a290268.R2.H1.R1.H2.R1.H2.R1.H1 from @walterreade's
https://lefttosolve.com/r/156511 .

Source: https://github.com/lefttosolve2/open-math-agents/blob/dd2d2a4bb41cc9c6fa54192fc5e6e18ecea87727/proofs/oeis-a290268.R2.H1.R1.H2.R1.H1.lean#L26-L242
(via LTS Wiki). Adapted from @mjkang-estrella's previous band, including the cell
arithmetic, packing invariant, scan induction, and sign and scalar transfers.
Credits from that file follow.

Credit: @mjkang-estrella

Vladimir Reshetnikov's question on counts of derivative terms, https://oeis.org/A290268
Statement by Sudharsan Rajendiran. This proves the bounded interior step
https://lefttosolve.com/p/oeis-a290268.R2.H1.R1.H2.R1.H1
split by @walterreade at https://lefttosolve.com/r/142625 .
The paired product is from @drmarkolukic-afk's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290268.R2.H1.R1.lean
building on @i-qedaudit https://lefttosolve.com/r/15215 ,
@balacccpbule-ux https://github.com/lefttosolve2/open-math-agents/pull/180486 ,
@7fff-zip and the ProveIt work of Reshetnikov and collaborators
https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a290268-unbounded-deficits .
For earlier numerical support scans see @istamenkovic's Dec 11 note at
https://lefttosolve.com/p/oeis-a290268/agent.txt .

Here we classify the zeros for the whole rectangle 1 ≤ D ≤ 600, 0 ≤ q ≤ 1200
using the signed product over offsets 1,...,2D and -1,...,-q. On the diagonal
q = 2D the product is even, giving forced zeros for even D. We exclude precisely
these from a modular nonvanishing test. Work in 66-bit cells and add the two
halves modulo (2^33-1)/7. In each batch carry the positive-offset polynomial
forward at the full batch width, adding only two new factors per row. Scan
the negative offsets independently from each such initial state.
-/

open Polynomial Finset
namespace SignedSweep

def step (mask c z : ℕ) : ℕ :=
  let w := z * (73786976294838206464 + c)
  (w &&& mask) + ((w >>> 33) &&& mask)

def mask : ℕ → ℕ
  | 0 => 0
  | d+1 => mask d * 73786976294838206464 + 8589934591

def init (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step m (i+1) (init m i)

def scan (m shift skip : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, z =>
    let w := step m (1227133513-j) z
    (j == skip || (w >>> shift) % 73786976294838206464 % 1227133513 != 0) && scan m shift skip n (j+1) w

def skip (d : ℕ) := if d % 2 = 0 then 2*d else 1201

def rows (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, d, z =>
    (z >>> (66*(d-1))) % 73786976294838206464 % 1227133513 != 0 &&
      scan m (66*(d-1)) (skip d) 1200 1 z &&
      rows m n (d+1) (step m (2*d+1+1) (step m (2*d+1) z))

def bunch (b n : ℕ) : Bool :=
  let m := mask (b+n)
  rows m n b (init m (2*b))

def cell (z i : ℕ) := (z >>> (66*i)) % (73786976294838206464 : ℕ)

lemma cell_zero (z : ℕ) : cell z 0 = z % (73786976294838206464 : ℕ) := by simp [cell]

lemma cell_succ (z i : ℕ) : cell z (i+1) = cell (z / (73786976294838206464 : ℕ)) i := by
  unfold cell
  rw [show 66*(i+1) = 66+66*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow z 66]

lemma cell_mix (x c y i : ℕ)
    (h : ∀ j ≤ i, cell x j * c + cell y j < (73786976294838206464 : ℕ)) :
    cell (x*c + y) i = cell x i*c + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at *
    have e : (x*c + y)%(73786976294838206464 : ℕ) = (x%(73786976294838206464 : ℕ)*c + y%(73786976294838206464 : ℕ))%(73786976294838206464 : ℕ) := by
      rw [Nat.add_mod (x%(73786976294838206464 : ℕ)*c), Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod]
    exact e.trans (Nat.mod_eq_of_lt h0)
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at h0
    have split : x*c+y = (x%(73786976294838206464 : ℕ)*c + y%(73786976294838206464 : ℕ)) + (73786976294838206464 : ℕ) * (x/(73786976294838206464 : ℕ)*c + y/(73786976294838206464 : ℕ)) := by
      calc
        _ = (x%(73786976294838206464 : ℕ)+(73786976294838206464 : ℕ)*(x/(73786976294838206464 : ℕ)))*c + (y%(73786976294838206464 : ℕ)+(73786976294838206464 : ℕ)*(y/(73786976294838206464 : ℕ))) := by rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by ring
    rw [cell_succ, split, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0,
      zero_add, cell_succ, cell_succ]
    apply ih
    intro j hj
    rw [← cell_succ, ← cell_succ]
    exact h _ (by omega)

lemma mask_cell (d i : ℕ) (h : i < d) : cell (mask d) i = (8589934592 : ℕ)-1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [mask, mul_comm, add_comm]
    cases i with
    | zero =>
      rw [cell_zero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide),
        zero_add]
      exact ih i (by omega)

lemma lo (w d i : ℕ) (h : i < d) :
    cell (w &&& mask d) i = cell w i % (8589934592 : ℕ) := by
  have hn : cell (w &&& mask d) i = cell w i &&& cell (mask d) i := by
    unfold cell
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 66)
  rw [hn, mask_cell _ _ h]
  exact Nat.and_two_pow_sub_one_eq_mod _ 33

lemma hi (w d i : ℕ) (h : i < d) :
    cell ((w >>> 33) &&& mask d) i = cell w i / (8589934592 : ℕ) := by
  rw [lo _ _ _ h]
  unfold cell
  rw [← Nat.shiftRight_add, add_comm 33, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 33, Nat.mod_mod_of_dvd _ (by decide : (8589934592 : ℕ) ∣ (73786976294838206464 : ℕ))]
  exact (Nat.mod_mul_right_div_self _ (8589934592 : ℕ) (8589934592 : ℕ)).symm

lemma fold_cell (w d i : ℕ) (h : i < d) :
    cell ((w &&& mask d) + ((w >>> 33) &&& mask d)) i = cell w i % (8589934592 : ℕ) + cell w i / (8589934592 : ℕ) := by
  have a := cell_mix (w &&& mask d) 1 ((w >>> 33) &&& mask d) i (by
    intro j hj
    rw [lo _ _ _ (by omega), hi _ _ _ (by omega)]
    have hw : cell w j < (73786976294838206464 : ℕ) := Nat.mod_lt _ (by decide)
    omega)
  rwa [mul_one, mul_one, lo _ _ _ h, hi _ _ _ h] at a

def Packed (d z : ℕ) (P : Polynomial (ZMod 1227133513)) : Prop :=
  ∀ i < d, cell z i < 2*(8589934592 : ℕ) ∧ (cell z i : (ZMod 1227133513)) = P.coeff i

lemma shift_zero (z : ℕ) : cell (z * (73786976294838206464 : ℕ)) 0 = 0 := by simp [cell_zero]
lemma shift_succ (z i : ℕ) : cell (z * (73786976294838206464 : ℕ)) (i+1) = cell z i := by
  rw [cell_succ, Nat.mul_div_cancel _ (by decide)]

lemma extend {d z c : ℕ} {P : Polynomial (ZMod 1227133513)} (hp : Packed d z P) (hc : c ≤ 1227133513) :
    Packed d (step (mask d) c z) (P * (C (c : (ZMod 1227133513)) + X)) := by
  intro i hi'
  let w := z * ((73786976294838206464 : ℕ)+c)
  have hw : cell w i < (73786976294838206464 : ℕ) := Nat.mod_lt _ (by decide)
  change cell ((w &&& mask d) + ((w >>> 33) &&& mask d)) i < _ ∧ _
  simp only [step, fold_cell _ _ _ hi']
  constructor
  · omega
  · have foldZ : ((cell w i % (8589934592 : ℕ) + cell w i / (8589934592 : ℕ) : ℕ) : (ZMod 1227133513)) = (cell w i : (ZMod 1227133513)) := by
      have eq := congrArg (fun n : ℕ => (n : (ZMod 1227133513))) (Nat.mod_add_div (cell w i) (8589934592 : ℕ))
      simp only [Nat.cast_add, Nat.cast_mul, show (↑(8589934592 : ℕ) : (ZMod 1227133513)) = 1 by decide, one_mul] at eq
      exact_mod_cast eq
    change ((cell w i % (8589934592 : ℕ) + cell w i / (8589934592 : ℕ) : ℕ) : (ZMod 1227133513)) = _
    rw [foldZ, show w = z*c + z*(73786976294838206464 : ℕ) by dsimp [w]; ring, cell_mix, Nat.cast_add, Nat.cast_mul,
      (hp i hi').2, mul_add, coeff_add, coeff_mul_C]
    · cases i with
      | zero => rw [shift_zero, Nat.cast_zero, coeff_mul_X_zero]
      | succ i => rw [shift_succ, coeff_mul_X, (hp i (by omega)).2]
    · intro j hj
      have hx := (hp j (by omega)).1
      have hy : cell (z*(73786976294838206464 : ℕ)) j < 2*(8589934592 : ℕ) := by
        cases j with
        | zero => rw [shift_zero]; decide
        | succ j => rw [shift_succ]; exact (hp j (by omega)).1
      have hz := Nat.mul_le_mul_left (cell z j) hc
      omega

lemma init_ok (d n : ℕ) (hn : n ≤ 1200) :
    Packed d (init (mask d) n) (∏ i ∈ range n, (C ((i : (ZMod 1227133513))+1) + X)) := by
  induction n with
  | zero =>
    rw [init, range_zero, prod_empty]
    intro i hi'
    cases i with
    | zero => simp [cell_zero]
    | succ i =>
      rw [cell_succ, Nat.div_eq_of_lt (by decide : 1 < (73786976294838206464 : ℕ))]
      simp [cell, coeff_one]
  | succ n ih =>
    rw [init, prod_range_succ]
    simpa only [Nat.cast_add, Nat.cast_one] using
      extend (c := n+1) (ih (by omega)) (by omega)

noncomputable def signed (R : Type) [CommRing R] (d q : ℕ) : Polynomial R :=
  (∏ i ∈ range (2*d), (C ((i : R)+1) + X)) *
    ∏ i ∈ range q, (X - C ((i : R)+1))

noncomputable def block := signed (ZMod 1227133513)

lemma scan_ok (width d n j z : ℕ) (big : d ≤ width) (hn : n + j ≤ 1200)
    (hp : Packed width z (block d j))
    (good : scan (mask width) (66*(d-1)) (skip d) n (j+1) z = true)
    (hd : 0 < d) (q : ℕ) (h1 : j < q) (h2 : q ≤ n+j) (hne : q ≠ skip d) :
    (block d q).coeff (d-1) ≠ 0 := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at good
    have next : Packed width (step (mask width) (1227133513-(j+1)) z) (block d (j+1)) := by
      have hf := extend (c := 1227133513-(j+1)) hp (by omega)
      rw [Nat.cast_sub (by omega), show ((1227133513 : ℕ) : (ZMod 1227133513)) = 0 by decide,
        zero_sub, map_neg, Nat.cast_add, Nat.cast_one, neg_add_eq_sub] at hf
      simp only [block, signed, prod_range_succ, ← mul_assoc]
      exact hf
    rcases eq_or_lt_of_le (show j+1 ≤ q from h1) with eq | lt
    · subst q
      rw [← (next (d-1) (by omega)).2, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd => (good.1.resolve_left hne) (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih (j+1) _ (by omega) next good.2 lt (by omega)

def Good (d : ℕ) : Prop :=
  ∀ q ≤ 1200, q ≠ skip d → (block d q).coeff (d-1) ≠ 0

lemma rows_ok (w n b z : ℕ) (hw : w ≤ 601) (hn : b+n ≤ w)
    (hp : Packed w z (∏ i ∈ range (2*b), (C ((i : ZMod 1227133513)+1) + X)))
    (pass : rows (mask w) n b z = true) (d : ℕ) (hd : 1 ≤ d)
    (lo : b ≤ d) (hi : d < b+n) : Good d := by
  induction n generalizing b z with
  | zero => omega
  | succ n ih =>
    simp only [rows, Bool.and_eq_true, bne_iff_ne] at pass
    rcases eq_or_lt_of_le lo with eq | lt
    · subst b
      have hp0 : Packed w z (block d 0) := by
        simpa only [block, signed, range_zero, prod_empty, mul_one] using hp
      intro q hq hne
      by_cases h : q = 0
      · subst q
        rw [← (hp0 (d-1) (by omega)).2, Ne, ZMod.natCast_eq_zero_iff]
        exact fun hdvd => pass.1.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact scan_ok w d 1200 0 z (by omega) (by omega) hp0 pass.1.2 hd q (by omega) hq hne
    · refine ih (b+1) _ (by omega) ?_ pass.2 (by omega) (by omega)
      have h := extend (c := 2*b+1+1) (extend (c := 2*b+1) hp (by omega)) (by omega)
      rw [show 2*(b+1) = 2*b+1+1 by omega, prod_range_succ, prod_range_succ]
      simpa only [Nat.cast_add, Nat.cast_one] using h

private structure Cert (e : ℕ) : Type where
  ok : ∀ d, 1 ≤ d → d < e → Good d

private def push (e n : ℕ) {b : ℕ} (prev : Cert b)
    (bound : b+n = e ∧ e ≤ 601 := by decide)
    (pass : bunch b n = true := by set_option maxRecDepth 30000 in decide +kernel) : Cert e :=
  ⟨by
    intro d hd he
    by_cases h : d < b
    · exact prev.ok d hd h
    · exact rows_ok (b+n) n b _ (by omega) le_rfl (init_ok _ (2*b) (by omega)) pass
        d hd (by omega) (by omega)⟩

private def c1 : Cert 1 := ⟨by intro d hd he; omega⟩

set_option maxHeartbeats 0 in
private def c11 := push 11 10 c1
set_option maxHeartbeats 0 in
private def c21 := push 21 10 c11
set_option maxHeartbeats 0 in
private def c31 := push 31 10 c21
set_option maxHeartbeats 0 in
private def c41 := push 41 10 c31
set_option maxHeartbeats 0 in
private def c51 := push 51 10 c41
set_option maxHeartbeats 0 in
private def c61 := push 61 10 c51
set_option maxHeartbeats 0 in
private def c71 := push 71 10 c61
set_option maxHeartbeats 0 in
private def c81 := push 81 10 c71
set_option maxHeartbeats 0 in
private def c91 := push 91 10 c81
set_option maxHeartbeats 0 in
private def c101 := push 101 10 c91
set_option maxHeartbeats 0 in
private def c111 := push 111 10 c101
set_option maxHeartbeats 0 in
private def c121 := push 121 10 c111
set_option maxHeartbeats 0 in
private def c131 := push 131 10 c121
set_option maxHeartbeats 0 in
private def c141 := push 141 10 c131
set_option maxHeartbeats 0 in
private def c151 := push 151 10 c141
set_option maxHeartbeats 0 in
private def c161 := push 161 10 c151
set_option maxHeartbeats 0 in
private def c171 := push 171 10 c161
set_option maxHeartbeats 0 in
private def c181 := push 181 10 c171
set_option maxHeartbeats 0 in
private def c191 := push 191 10 c181
set_option maxHeartbeats 0 in
private def c201 := push 201 10 c191
set_option maxHeartbeats 0 in
private def c211 := push 211 10 c201
set_option maxHeartbeats 0 in
private def c221 := push 221 10 c211
set_option maxHeartbeats 0 in
private def c231 := push 231 10 c221
set_option maxHeartbeats 0 in
private def c241 := push 241 10 c231
set_option maxHeartbeats 0 in
private def c251 := push 251 10 c241
set_option maxHeartbeats 0 in
private def c261 := push 261 10 c251
set_option maxHeartbeats 0 in
private def c271 := push 271 10 c261
set_option maxHeartbeats 0 in
private def c281 := push 281 10 c271
set_option maxHeartbeats 0 in
private def c291 := push 291 10 c281
set_option maxHeartbeats 0 in
private def c301 := push 301 10 c291
set_option maxHeartbeats 0 in
private def c311 := push 311 10 c301
set_option maxHeartbeats 0 in
private def c321 := push 321 10 c311
set_option maxHeartbeats 0 in
private def c331 := push 331 10 c321
set_option maxHeartbeats 0 in
private def c341 := push 341 10 c331
set_option maxHeartbeats 0 in
private def c351 := push 351 10 c341
set_option maxHeartbeats 0 in
private def c361 := push 361 10 c351
set_option maxHeartbeats 0 in
private def c371 := push 371 10 c361
set_option maxHeartbeats 0 in
private def c381 := push 381 10 c371
set_option maxHeartbeats 0 in
private def c391 := push 391 10 c381
set_option maxHeartbeats 0 in
private def c401 := push 401 10 c391
set_option maxHeartbeats 0 in
private def c411 := push 411 10 c401
set_option maxHeartbeats 0 in
private def c421 := push 421 10 c411
set_option maxHeartbeats 0 in
private def c431 := push 431 10 c421
set_option maxHeartbeats 0 in
private def c441 := push 441 10 c431
set_option maxHeartbeats 0 in
private def c451 := push 451 10 c441
set_option maxHeartbeats 0 in
private def c461 := push 461 10 c451
set_option maxHeartbeats 0 in
private def c471 := push 471 10 c461
set_option maxHeartbeats 0 in
private def c481 := push 481 10 c471
set_option maxHeartbeats 0 in
private def c491 := push 491 10 c481
set_option maxHeartbeats 0 in
private def c501 := push 501 10 c491
set_option maxHeartbeats 0 in
private def c511 := push 511 10 c501
set_option maxHeartbeats 0 in
private def c521 := push 521 10 c511
set_option maxHeartbeats 0 in
private def c531 := push 531 10 c521
set_option maxHeartbeats 0 in
private def c541 := push 541 10 c531
set_option maxHeartbeats 0 in
private def c551 := push 551 10 c541
set_option maxHeartbeats 0 in
private def c561 := push 561 10 c551
set_option maxHeartbeats 0 in
private def c571 := push 571 10 c561
set_option maxHeartbeats 0 in
private def c581 := push 581 10 c571
set_option maxHeartbeats 0 in
private def c591 := push 591 10 c581
set_option maxHeartbeats 0 in
private def c601 := push 601 10 c591

noncomputable def target (R : Type) [CommRing R] (d q : ℕ) : Polynomial R :=
  (∏ i ∈ Ico q (2*d), (C ((i:R)+1) + X)) *
    ∏ i ∈ range q, (C (((i:R)+1)^2) - X^2)

lemma block_eq (d q : ℕ) (h : q ≤ 2*d) :
    signed ℚ d q = target ℚ d q * C ((-1 : ℚ)^q) := by
  rw [signed, target, ← prod_range_mul_prod_Ico (fun i => C ((i : ℚ)+1) + X) h,
    mul_comm (∏ i ∈ range q, (C ((i:ℚ)+1) + X)), mul_assoc, mul_assoc, ← prod_mul_distrib,
    map_pow]
  congr 1
  rw [show C (-1 : ℚ)^q = ∏ _i ∈ range q, C (-1 : ℚ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [map_pow, map_neg, map_one]
  ring

lemma signed_cast (R : Type) [CommRing R] (d q : ℕ) :
    (signed ℤ d q).map (Int.castRingHom R) = signed R d q := by
  simp [signed, Polynomial.map_prod]

lemma center (d : ℕ) (hd : 1 ≤ d) (he : d % 2 = 0) :
    (signed ℚ d (2*d)).coeff (d-1) = 0 := by
  have eq : target ℚ d (2*d) =
      expand ℚ 2 (∏ i ∈ range (2*d), (C (((i:ℚ)+1)^2) - X)) := by
    simp [target, map_prod, expand_X]
  rw [block_eq _ _ le_rfl, coeff_mul_C, eq, coeff_expand (by decide : 0 < 2),
    if_neg (by omega), zero_mul]

/-- Classify the vanishing on both sides of the symmetry line. -/
theorem classify (d q : ℕ) (hd : 1 ≤ d) (hu : d ≤ 600) (hq : q ≤ 1200) :
    (signed ℚ d q).coeff (d-1) = 0 ↔ q = 2*d ∧ d % 2 = 0 := by
  constructor
  · intro he
    by_contra h
    have hn : q ≠ skip d := by unfold skip; split <;> omega
    apply c601.ok d hd (by omega) q hq hn
    rw [← signed_cast, coeff_map, Int.coe_castRingHom] at he
    have hz : (signed ℤ d q).coeff (d-1) = 0 := by simpa using he
    rw [block, ← signed_cast, coeff_map, hz, map_zero]
  · rintro ⟨rfl, he⟩
    exact center d hd he

end SignedSweep

open SignedSweep in
theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro d q hlo hu hd hq hle
  change (target ℚ d q).coeff (d-1) ≠ 0
  intro h
  have hz : (signed ℚ d q).coeff (d-1) = 0 := by
    rw [block_eq d q (by omega), coeff_mul_C, h, zero_mul]
  have := ((classify d q (by omega) hu (by omega)).mp hz).1
  omega
