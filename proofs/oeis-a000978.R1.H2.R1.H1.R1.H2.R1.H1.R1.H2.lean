import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Proof of oeis-a000978.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.
Every prime p with 150 < p <= 300 and p % 4 = 1 has composite W p that fails the
Vrba-Reix test S (W p) (p - 1) = S (W p) 0 directly via fast Nat iteration.
-/

namespace OeisA000978H2H2Proof

open OMA.S_oeis_a000978

private lemma three_dvd_two_pow_add_one : ∀ {p : ℕ}, Odd p → 3 ∣ 2 ^ p + 1 := by
  rintro p ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) + 1 = 4 * (2 ^ (2 * k + 1) + 1) - 3 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hpow]
    rcases ih with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have hpos : 1 ≤ 2 ^ (2 * k + 1) + 1 := Nat.succ_pos _
      rw [hm] at hpos
      omega
    refine ⟨4 * m - 1, ?_⟩
    rw [hm]
    omega

private lemma three_mul_W {p : ℕ} (hp : Odd p) : 3 * W p = 2 ^ p + 1 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_one hp)

private lemma W_odd_and_ge {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    Odd (W p) ∧ 11 ≤ W p := by
  have hodd : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
  have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have hpow32 : 32 ≤ 2 ^ p := by
    have h5 : 5 ≤ p := by omega
    exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)
  have h3W := three_mul_W hodd
  have h8 : 8 ∣ 2 ^ p := by
    rw [show p = (p - 3) + 3 by omega, pow_add]
    exact ⟨2 ^ (p - 3), by ring⟩
  rcases h8 with ⟨k, hk⟩
  have hodd_rhs : (2 ^ p + 1) % 2 = 1 := by rw [hk]; omega
  have hWodd : Odd (W p) := by
    rw [Nat.odd_iff]
    omega
  exact ⟨hWodd, by omega⟩

private lemma S_val_eq_nat (m : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∀ i : ℕ, (S m i).val =
      ((fun s => (s * s + (m - 2)) % m)^[i] ((3 * ((m + 1) / 2)) % m)) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hinv2 : (2 : ZMod m)⁻¹ = (((m + 1) / 2 : ℕ) : ZMod m) := by
    have hgcd : Nat.gcd (2 : ZMod m).val m = 1 := by
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
      exact Nat.coprime_two_left.mpr hm_odd
    have hmul_inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (2 : ZMod m)
    have h2 : 2 * ((m + 1) / 2) = m + 1 := by
      rcases hm_odd with ⟨k, rfl⟩
      omega
    have hmul_nat : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
      calc (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)
        _ = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
        _ = ((m + 1 : ℕ) : ZMod m) := by rw [h2]
        _ = 1 := by push_cast; simp
    calc (2 : ZMod m)⁻¹ = 1 * (2 : ZMod m)⁻¹ := (one_mul _).symm
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * (2 : ZMod m) * (2 : ZMod m)⁻¹ := by
        rw [mul_comm (((m + 1) / 2 : ℕ) : ZMod m) 2, hmul_nat]
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := mul_assoc _ _ _
      _ = (((m + 1) / 2 : ℕ) : ZMod m) := by rw [hmul_inv, mul_one]
  intro i
  induction i with
  | zero =>
    simp only [S, Function.iterate_zero, id_eq, hinv2]
    rw [show (3 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = ((3 * ((m + 1) / 2) : ℕ) : ZMod m) from by
      push_cast; rfl]
    exact ZMod.val_natCast m (3 * ((m + 1) / 2))
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hsub : S m (i + 1) = S m i * S m i + ((m - 2 : ℕ) : ZMod m) := by
      simp only [S, sq]
      have hm2 : ((m - 2 : ℕ) : ZMod m) = (-2 : ZMod m) := by
        have h1 : (m - 2) + 2 = m := by omega
        have h2 : (((m - 2) + 2 : ℕ) : ZMod m) = 0 := by rw [h1]; simp
        push_cast at h2
        exact eq_neg_of_add_eq_zero_left h2
      rw [hm2, sub_eq_add_neg]
    rw [hsub]
    have hnat : S m i * S m i + ((m - 2 : ℕ) : ZMod m) =
        (((S m i).val * (S m i).val + (m - 2) : ℕ) : ZMod m) := by
      push_cast
      simp
    rw [hnat, ZMod.val_natCast, ih]

private def vrFail (p : ℕ) : Bool :=
  let m := W p
  let s0 := (3 * ((m + 1) / 2)) % m
  decide (((fun s => (s * s + (m - 2)) % m)^[p - 1] s0) ≠ s0)

private lemma S_ne_of_vrFail {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h : vrFail p = true) :
    S (W p) (p - 1) ≠ S (W p) 0 := by
  obtain ⟨hodd, hge⟩ := W_odd_and_ge hp h3
  intro heq
  have hval := congrArg ZMod.val heq
  rw [S_val_eq_nat (W p) hodd (by omega) (p - 1), S_val_eq_nat (W p) hodd (by omega) 0] at hval
  exact of_decide_eq_true h hval

theorem refute_range (p : ℕ) (hlo : 150 < p) (hhi : p ≤ 300) (hp : p.Prime)
    (hmod4 : p % 4 = 1) (hvr : S (W p) (p - 1) = S (W p) 0) : False := by
  have hall : (List.range 301).all (fun n =>
      !(decide (150 < n) && decide (n % 4 = 1) && decide n.Prime) || vrFail n) = true := by
    decide +kernel
  have hmem : p ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hp_ok := List.all_eq_true.mp hall p hmem
  have hcond : (decide (150 < p) && decide (p % 4 = 1) && decide p.Prime) = true := by
    simp [hlo, hmod4, hp]
  rw [hcond] at hp_ok
  exact S_ne_of_vrFail hp (by omega) (by simpa using hp_ok) hvr

end OeisA000978H2H2Proof

theorem OMA.solution : OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p hlo hhi hp _ hmod4 hvr _ _ _ _ _
  exact OeisA000978H2H2Proof.refute_range p hlo hhi hp hmod4 hvr
