import OMAStatements.S_oeis_a370662

/-
# A carry sieve for Mersenne indices of Catalan numbers

Credit: @retiredrats
Source: https://oeis.org/A370662
See also @DevinWatson's parity reduction in PR #113023.
Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a370662.R1.lean

For 9 ≤ r < 2*3^16 the certificate uses only the lowest 54 positions.
It therefore eliminates the corresponding infinite residue classes
of exponents as well. On the surviving exponents it suffices to find a carry
above position 54.
-/
namespace OMA.R_oeis_a370662_R2

def H1 : Prop :=
  ∀ r : ℕ, 9 ≤ r → r < 2*3^16 →
    ∃ j : ℕ, j ≤ 54 ∧ 3^j ≤ 2*((2^r-1)%3^j)

def H2 : Prop :=
  ∀ r : ℕ, 2*3^16 ≤ r →
    (r % (2*3^53) < 9 ∨ 2*3^16 ≤ r % (2*3^53)) →
    (∀ j : ℕ, j ≤ 54 → 2*((2^r-1)%3^j) < 3^j) →
    ∃ j : ℕ, 54 < j ∧ 3^j ≤ 2*((2^r-1)%3^j)

theorem period (k : ℕ) : 2^(2*3^k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have le : 1 ≤ 2^(2*3^k) := by exact Nat.succ_le_of_lt (by positivity)
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp ih.symm
    have e : 2^(2*3^k) = 1+3^(k+1)*t := by omega
    rw [show 2*3^(k+1) = 2*3^k*3 by ring, pow_mul 2 _ 3, e]
    symm
    apply (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ (1+3^(k+1)*t)^3)).mpr
    refine ⟨t*(1+3^(k+1)*t+3^(2*k+1)*t^2),?_⟩
    apply Nat.sub_eq_of_eq_add
    ring

theorem low_residue (r j k : ℕ) (h : j ≤ k+1) :
    (2^r-1)%3^j = (2^(r%(2*3^k))-1)%3^j := by
  let q := 2*3^k
  have v := (period k).pow (r/q)
  rw [one_pow,← pow_mul] at v
  have d : 2^r ≡ 2^(r%q) [MOD 3^(k+1)] := by
    simpa only [← pow_add,Nat.mod_add_div,mul_one,q] using v.mul_left (2^(r%q))
  exact (Nat.ModEq.of_dvd (pow_dvd_pow _ h) d).sub
    (by exact Nat.succ_le_of_lt (by positivity)) (by exact Nat.succ_le_of_lt (by positivity)) (Nat.ModEq.refl 1)

theorem criterion (r : ℕ) :
    3 ∣ catalan (2^r-1) ↔
      ∃ i ∈ Finset.Ico 1 (Nat.log 3 (2*(2^r-1)) + 1), 3^i ≤ 2*((2^r-1)%3^i) := by
  let m := 2^r-1
  have pe : m+1 = 2^r := Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))
  have prod : 2^r * catalan m = (2*m).choose m := by
    rw [← pe, succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have cop : Nat.Coprime 3 (2^r) := (by decide : Nat.Coprime 3 2).pow_right _
  have eq : 3 ∣ catalan m ↔ 3 ∣ (2*m).choose m := by
    rw [← prod, cop.dvd_mul_left]
  have pp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ne : (2*m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have iff : 3 ∣ (2*m).choose m ↔
      1 ≤ padicValNat 3 ((2*m).choose m) := by
    simpa using (padicValNat_dvd_iff_le (p:=3) (n:=1) ne)
  refine eq.trans (iff.trans ?_)
  rw [padicValNat_choose (by omega) (Nat.lt_add_one _),Finset.one_le_card]
  simp only [Finset.Nonempty,Finset.mem_filter,show 2*m-m=m by omega, ← two_mul] <;> rfl

theorem via_carry (r j : ℕ) (h : 3^j ≤ 2*((2^r-1)%3^j)) :
    3 ∣ catalan (2^r-1) := by
  have jp : 1 ≤ j := by
    by_contra! no
    rw [show j=0 by omega] at h
    simp [Nat.mod_one] at h
  have up := h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  exact (criterion r).mpr ⟨j,Finset.mem_Ico.mpr
    ⟨jp,Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) up)⟩,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370662.main := by
  intro small large r
  by_cases early : r ≤ 8
  · rw [criterion]
    interval_cases r <;> decide +kernel
  have nine : 9 ≤ r := by omega
  have exc : 2^r-1 ∉ ({0,1,3,31,255} : Finset ℕ) := by
    have low : 512 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) nine
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  suffices done : 3 ∣ catalan (2^r-1) by simp [done,exc]
  by_cases below : r < 2*3^16
  · obtain ⟨j,_,h⟩ := small r nine below
    exact via_carry r j h
  by_cases clear : ∀ j : ℕ, j ≤ 54 → 2*((2^r-1)%3^j) < 3^j
  · have allowed : r % (2*3^53) < 9 ∨ 2*3^16 ≤ r % (2*3^53) := by
      by_contra! bad
      obtain ⟨j,lim,h⟩ := small _ bad.1 bad.2
      have t := clear j lim
      rw [low_residue r j 53 lim] at t
      exact (not_le.mpr t) h
    obtain ⟨j,_,h⟩ := large r (le_of_not_gt below) allowed clear
    exact via_carry r j h
  · push Not at clear
    obtain ⟨j,_,h⟩ := clear
    exact via_carry r j h

end OMA.R_oeis_a370662_R2
