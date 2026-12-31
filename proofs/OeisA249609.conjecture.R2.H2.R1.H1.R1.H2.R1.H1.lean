import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1

-- Step OeisA249609.conjecture.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R2.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A249609
-- Source: https://lefttosolve.com/r/159568
-- One three-bit offset from column 9 per exponent, starting at e = 306. The table only
-- suggests columns. The kernel checks their bounds and their coefficients.
namespace PascalParity

private def weight (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private theorem weight_zero : weight 0 = 0 := by
  simp [weight]

private theorem weight_step (n : ℕ) : weight n = weight (n / 2) + n % 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  unfold weight
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem weight_split (k n : ℕ) :
    weight n = weight (n % 2^k) + weight (n / 2^k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, Nat.mod_one, weight_zero, Nat.div_one, zero_add]
  | succ k ih =>
    rw [pow_succ', weight_step n, weight_step (n % (2 * 2^k)),
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      ← Nat.div_div_eq_div_mul n 2 (2^k), ih (n / 2)]
    omega

-- XOR adds each pair of bits modulo two, so the total weight is additive
-- modulo two. Induct on a strict upper bound for the sum of the inputs.
private theorem weight_xor (x y : ℕ) :
    weight (x ^^^ y) % 2 = (weight x + weight y) % 2 := by
  suffices h : ∀ m a b : ℕ, a + b < m →
      weight (a ^^^ b) % 2 = (weight a + weight b) % 2 from
    h (x+y+1) x y (by omega)
  intro m
  induction m with
  | zero => intro a b hab; omega
  | succ m ih =>
    intro a b hab
    by_cases h : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, weight_zero]
    have recEq := ih (a / 2) (b / 2) (by omega)
    rw [weight_step (a ^^^ b), Nat.xor_div_two, Nat.xor_mod_two_eq,
      weight_step a, weight_step b]
    omega

private def foldBits (ws : List ℕ) (n : ℕ) : ℕ :=
  ws.foldl (fun x k => (x % 2^k) ^^^ (x / 2^k)) n

private theorem fold_weight (ws : List ℕ) (n : ℕ) :
    weight (foldBits ws n) % 2 = weight n % 2 := by
  induction ws generalizing n with
  | nil => rfl
  | cons k ws ih =>
    change weight (foldBits ws ((n % 2^k) ^^^ (n / 2^k))) % 2 = _
    rw [ih, weight_xor, ← weight_split k n]

-- No bound on the bit length is assumed. The checker requires the
-- entire folded number to be zero, including any remaining high bits.
private def widths : List ℕ :=
  [8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1]

private theorem evil_of_zero {n : ℕ} (h : foldBits widths n = 0) :
    OeisA249609.isEvil n = true := by
  have hp := fold_weight widths n
  rw [h, weight_zero] at hp
  unfold OeisA249609.isEvil
  rw [beq_iff_eq]
  exact hp.symm

private def column (e : ℕ) : ℕ :=
  9 + ((0x20261040000800029124828808102034170a840401401280e0a00085000020a0002450084404090c20810404716585602000080000182480232000000a26580000410910082e02406800110820000450204044102000100006ca290288042010282249280201206a402110002c8000409000 >>> (3 * (e - 306))) % 8)

private def passes (e : ℕ) : Bool :=
  let k := column e
  decide (9 ≤ k ∧ k ≤ 2 ^ (e-1) ∧
    foldBits widths ((2 ^ e : ℕ).descFactorial k / k.factorial) = 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem certificate :
    (List.range 305).all (fun i => passes (306+i)) = true := by
  decide +kernel

private theorem found (e : ℕ) (lo : 305 < e) (hi : e ≤ 610) :
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e-1) ∧ OeisA249609.isEvil ((2 ^ e).choose k) = true := by
  have ok := List.all_eq_true.mp certificate (e-306) (List.mem_range.mpr (by omega))
  change passes (306 + (e-306)) = true at ok
  rw [Nat.add_sub_of_le (by omega : 306 ≤ e)] at ok
  unfold passes at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨hk, hk', hz⟩ := ok
  refine ⟨column e, hk, hk', ?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact evil_of_zero hz

end PascalParity

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro e lo hi _ _
  exact PascalParity.found e lo hi
