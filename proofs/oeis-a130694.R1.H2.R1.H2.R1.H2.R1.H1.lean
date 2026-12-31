import OMAReductions.R_oeis_a130694_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A130694 (Greg Dresden, Chai Wah Wu)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407518
-- Credit: @jdehorty (suffix lemmas and the digit mask for the preceding interval)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a130694.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/reductions/oeis-a130694.R1.H2.R1.H2.R1.H2.R1.lean

namespace NextBlock
open OMA.S_oeis_a130694

-- Taking a remainder can also strip zeroes at the outer edge. It never
-- creates a new digit, even in the case where the whole remainder is zero.
private lemma trunc (x r : ℕ) :
    (Nat.digits 10 (x % 10^r)).Sublist (Nat.digits 10 x) := by
  induction r generalizing x with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    rw [pow_succ]
    by_cases h : x % (10^r*10) = 0
    · simp [h]
    have nx : x ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h),
      Nat.digits_def' (n := x) (by decide : 1 < 10) (Nat.pos_of_ne_zero nx),
      Nat.mod_mod_of_dvd x (dvd_mul_left 10 (10^r)),Nat.mod_mul_left_div_self]
    exact (ih (x/10)).cons_cons _

private lemma nested (x : ℕ) {a b : ℕ} (h : a ≤ b) :
    (Nat.digits 10 (x % 10^a)).Sublist (Nat.digits 10 (x % 10^b)) := by
  have s := trunc (x % 10^b) a
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 h)] at s

-- Accumulate one bit per digit, stopping as soon as all ten have appeared.
private def collect : ℕ → ℕ → ℕ → Bool
  | 0, _, seen => seen == 1023
  | f+1, x, seen => seen == 1023 ||
      (x != 0 && collect f (x/10) (seen ||| 2^(x%10)))

private lemma sound {f x seen d : ℕ} (h : collect f x seen = true)
    (hd : d < 10) (miss : seen.testBit d = false) : d ∈ Nat.digits 10 x := by
  have full : seen ≠ 1023 := by
    rintro rfl
    have yes : (1023 : ℕ).testBit d = true := by
      change Nat.testBit (2^10-1) d = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true hd]
    exact Bool.false_ne_true (miss.symm.trans yes)
  induction f generalizing x seen with
  | zero => simp [collect,full] at h
  | succ f ih =>
    simp only [collect,Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨nz,go⟩ := h.resolve_left full
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero nz),List.mem_cons]
    by_cases eq : x % 10 = d
    · exact Or.inl eq.symm
    right
    have no : (seen ||| 2^(x%10)).testBit d = false := by
      rw [Nat.testBit_or,miss,Nat.testBit_two_pow_of_ne eq]
      rfl
    exact ih go no (fun e => by
      rw [e] at no
      change Nat.testBit (2^10-1) d = false at no
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hd] at no
      contradiction)


/-- Only three indices need more than 100 digits in the canonical residue. -/
def width (k : ℕ) : ℕ :=
  if k = 24943 then 107 else if k = 27592 then 108 else if k = 34519 then 117 else 100

def check (k : ℕ) := collect (width k) (2^k % 10^(width k)) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem checked {k : ℕ} (lo : 22000 < k) (hi : k ≤ 44000) : check k = true := by
  have blocks : ∀ i : Fin 110, ∀ j : Fin 200, check (22001+i.val*200+j.val) = true := by
    intro i
    fin_cases i <;> decide +kernel
  have e := blocks ⟨(k-22001)/200,by omega⟩ ⟨(k-22001)%200,by omega⟩
  dsimp only at e
  rwa [show 22001+(k-22001)/200*200+(k-22001)%200 = k by omega] at e


/-- The ten digits occur in the ordinary expansion of the low residue.
No artificial leading zero is counted. -/
def hasAll (k r : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (2^k % 10^r)

theorem enough {k : ℕ} (lo : 22000 < k) (hi : k ≤ 44000) : hasAll k (width k) := by
  intro d hd
  exact sound (f := width k) (seen := 0) (checked lo hi) hd (by simp)

private lemma obstruction {k r a d : ℕ} (h : hasAll k r) (hd : d < 10)
    (missing : d ∉ Nat.digits 10 (2^k % 10^a)) : a < r := by
  by_contra! hle
  exact missing ((nested _ hle).subset (h _ hd))

set_option maxRecDepth 10000 in
/-- At residue widths from 100 on, the threshold is known exactly
for each individual exponent. The three larger widths are all necessary. -/
theorem criterion {k r : ℕ} (lo : 22000 < k) (hi : k ≤ 44000) (hr : 100 ≤ r) :
    hasAll k r ↔ width k ≤ r := by
  constructor
  · intro h
    unfold width
    split_ifs with ha hb hc
    · subst k
      exact obstruction (a:=106) (d:=9) h (by decide) (by decide +kernel)
    · subst k
      exact obstruction (a:=107) (d:=7) h (by decide) (by decide +kernel)
    · subst k
      exact obstruction (a:=116) (d:=7) h (by decide) (by decide +kernel)
    · exact hr
  · exact fun h d hd => (nested _ h).subset (enough lo hi d hd)

set_option maxRecDepth 10000 in
/-- Sharp minimax widths for the full interval and the interval
with its three exceptional exponents removed. -/
theorem best :
    IsLeast {r | ∀ k, 22000 < k → k ≤ 44000 → hasAll k r} 117 ∧
    IsLeast {r | ∀ k, 22000 < k → k ≤ 44000 →
      k ≠ 24943 → k ≠ 27592 → k ≠ 34519 → hasAll k r} 100 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro k lo hi
    apply (criterion lo hi (by decide : 100 ≤ 117)).mpr
    unfold width
    split_ifs <;> decide
  · intro r h
    exact obstruction (a:=116) (d:=7) (h 34519 (by decide) (by decide)) (by decide)
      (by decide +kernel)
  · intro k lo hi ha hb hc
    simpa [width,ha,hb,hc] using enough lo hi
  · intro r h
    exact obstruction (a:=99) (d:=6)
      (h 22498 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide +kernel)

-- Exponent shifts preserve the entire suffix. Modulo 2^(r+1) both
-- powers vanish. Modulo 5^(r+1) the base is a unit, so Euler applies.
theorem repeat_suffix (k j r : ℕ) (h : r+1 ≤ k) :
    2^(k + (5^r*4)*j) % 10^(r+1) = 2^k % 10^(r+1) := by
  change 2^(k + (5^r*4)*j) ≡ 2^k [MOD 10^(r+1)]
  rw [show (10:ℕ) = 2*5 by decide, mul_pow]
  have co : Nat.Coprime 2 5 := by decide
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _)).mp
  constructor
  · exact (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (h.trans (Nat.le_add_right _ _)))).trans
      (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)).symm
  · have v := Nat.ModEq.pow_totient (co.pow_right (r+1))
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at v
    have y := (v.pow j).mul_left (2^k)
    rw [one_pow,mul_one] at y
    rw [pow_add 2 k ((5^r*4)*j),pow_mul 2 (5^r*4) j]
    exact y

/-- Most starts need a shift of only 4·5^99. The three larger
suffixes give their own valid, longer progressions. -/
theorem progression {k : ℕ} (lo : 22000 < k) (hi : k ≤ 44000) (j : ℕ) :
    P (k + (5^(width k-1)*4)*j) := by
  have h : 1 ≤ width k ∧ width k ≤ 117 := by unfold width; split_ifs <;> decide
  intro d hd
  apply (trunc _ (width k-1+1)).subset
  rw [repeat_suffix k j (width k-1) (by omega),Nat.sub_add_cancel h.1]
  exact enough lo hi d hd

end NextBlock

theorem OMA.solution : OMA.R_oeis_a130694_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  simpa only [Nat.mul_zero,Nat.add_zero] using NextBlock.progression lo hi 0
