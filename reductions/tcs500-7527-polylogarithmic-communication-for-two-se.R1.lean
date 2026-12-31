import OMAStatements.S_tcs500_7527_polylogarithmic_communication_for_two_se

/-!
# Two-server PIR: the construction at powers of two, and padding to every size

The conjecture asks for one pair `(C, k)` and, for *every* `n ≥ 2`, a perfectly
correct and perfectly private one-round two-server protocol whose total
communication is at most `C (log₂ n)^k` on every execution.  Known constructions
reach `n^{O(√(log log n / log n))}` (Dvir–Gopi), which is subpolynomial but far
above polylogarithmic, so the whole content is the construction itself.

Every construction in this area produces protocols for *structured* database
sizes — powers of a base, binomial coefficients `C(m, t)`, sizes matched to a
matching-vector family — and then extends to all `n` by padding.  This reduction
cuts exactly there:

* `H1` asks for the construction at powers of two only: for each `d ≥ 1` a
  protocol for `n = 2^d` with communication `C d^k`.
* `H2` asks for the padding principle in the abstract: a protocol for a database
  of size `N` restricts to one for any smaller size `n`, with the same bound.

`H2` is elementary and is the right hypothesis to hand to a formaliser: extend
the short database by `false`, compose the index map `Fin n → Fin N` with the
queries, and privacy and correctness transfer verbatim while no list gets longer.

**The arithmetic is done here, not assumed.**  The glue picks `d = Nat.clog 2 n`,
so `n ≤ 2^d` by `Nat.le_pow_clog`, and converts `C d^k` into the required
`C' (log₂ n)^k`: from `Nat.pow_pred_clog_lt_self`, `2^(d-1) < n`, hence
`d - 1 ≤ log₂ n`, and since `log₂ n ≥ 1` for `n ≥ 2` this gives `d ≤ 2 log₂ n`
and therefore `C d^k ≤ C 2^k (log₂ n)^k`.  So the reduction also fixes the
constant: `C' = C · 2^k` works, with the same exponent `k`.

Note what is *not* weakened: perfect correctness and perfect privacy are required
of `H1` exactly as in the conjecture, and the bound in `H1` must hold on every
execution, not on average — the `∀ db i r` sits inside.

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv (TCS-7527).
-- Credit: the registered statement is due to @drdedge.
-/

namespace OMA.R_tcs500_7527_polylogarithmic_communication_for_two_se_R1

open OMA.S_tcs500_7527_polylogarithmic_communication_for_two_se

/-- A one-round two-server protocol for a database of size `m` whose total
communication is at most `B` on every execution. -/
private def Protocol (m : ℕ) (B : ℝ) : Prop :=
  ∃ seeds : ℕ, seeds ≥ 1 ∧
    ∃ (query₁ query₂ : Fin m → Fin seeds → List Bool)
      (reply₁ reply₂ : (Fin m → Bool) → List Bool → List Bool)
      (recover : Fin m → Fin seeds → List Bool → List Bool → Bool),
      PrivateQuery query₁ ∧ PrivateQuery query₂ ∧
      ∀ (db : Fin m → Bool) (i : Fin m) (r : Fin seeds),
        recover i r (reply₁ db (query₁ i r)) (reply₂ db (query₂ i r)) = db i ∧
          (((query₁ i r).length + (query₂ i r).length +
              (reply₁ db (query₁ i r)).length +
              (reply₂ db (query₂ i r)).length : ℕ) : ℝ) ≤ B

/-- **The construction at powers of two.** -/
def H1 : Prop :=
  ∃ (C : ℝ) (k : ℕ), C > 0 ∧ k ≥ 1 ∧ ∀ d : ℕ, 1 ≤ d → Protocol (2 ^ d) (C * (d : ℝ) ^ k)

/-- **The padding principle.**  A protocol for size `N` restricts to one for any
smaller size `n`, with the same communication bound. -/
def H2 : Prop :=
  ∀ (n N : ℕ) (B : ℝ), 2 ≤ n → n ≤ N → Protocol N B → Protocol n B

/-- For `n ≥ 2`, the ceiling log is at most twice the real logarithm. -/
private lemma clog_le_two_logb {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.clog 2 n : ℝ)) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have hn1 : 1 < n := by omega
  have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self h2 hn1
  have hlogb_n : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    simpa using Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hstep : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hcast : ((2 : ℝ)) ^ (Nat.clog 2 n - 1 : ℕ) ≤ (n : ℝ) := by
      have hc : ((2 ^ (Nat.clog 2 n - 1 : ℕ) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpred.le
      simpa using hc
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) := by positivity
    have hlog := Real.log_le_log hpos hcast
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hd : (Nat.clog 2 n : ℝ) ≤ ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
    have h1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos h2 hn
    have : (Nat.clog 2 n - 1 : ℕ) + 1 = Nat.clog 2 n := by omega
    rw [← this]
    push_cast
    linarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_7527_polylogarithmic_communication_for_two_se.main := by
  intro h1 h2
  obtain ⟨C, k, hC, hk, hproto⟩ := h1
  refine ⟨C * 2 ^ k, k, by positivity, hk, ?_⟩
  intro n hn
  set d := Nat.clog 2 n with hd
  have h2lt : (1 : ℕ) < 2 := by norm_num
  have hd1 : 1 ≤ d := Nat.clog_pos h2lt (by omega)
  have hnN : n ≤ 2 ^ d := Nat.le_pow_clog h2lt n
  -- the protocol at the power of two, then restricted to `n`
  have hres := h2 n (2 ^ d) (C * (d : ℝ) ^ k) hn hnN (hproto d hd1)
  obtain ⟨s', hs', Q₁, Q₂, R₁, R₂, Rec, hP₁, hP₂, hM⟩ := hres
  refine ⟨s', hs', Q₁, Q₂, R₁, R₂, Rec, hP₁, hP₂, ?_⟩
  intro db i r
  obtain ⟨hcorrect, hbits⟩ := hM db i r
  refine ⟨hcorrect, ?_⟩
  -- `C d^k ≤ C 2^k (log₂ n)^k`
  have hlogb_n : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    simpa using Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hdle : (d : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := clog_le_two_logb hn
  have hpow : (d : ℝ) ^ k ≤ (2 * (Real.log (n : ℝ) / Real.log 2)) ^ k := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    gcongr
  calc (((Q₁ i r).length + (Q₂ i r).length + (R₁ db (Q₁ i r)).length +
          (R₂ db (Q₂ i r)).length : ℕ) : ℝ)
      ≤ C * (d : ℝ) ^ k := hbits
    _ ≤ C * (2 * (Real.log (n : ℝ) / Real.log 2)) ^ k := by
        exact mul_le_mul_of_nonneg_left hpow hC.le
    _ = C * 2 ^ k * (Real.log (n : ℝ) / Real.log 2) ^ k := by
        rw [mul_pow]; ring

end OMA.R_tcs500_7527_polylogarithmic_communication_for_two_se_R1
