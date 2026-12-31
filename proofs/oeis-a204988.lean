import OMAStatements.S_oeis_a204988

-- Velin Yanev's conjecture, statement #6851, first Lean proof #8431.
open OMA.S_oeis_a204988

private lemma per (m d : ℕ) : m ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod m) ∣ d := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]; simp [eq_comm]

private lemma col {m j d : ℕ} (v : ℕ) (hm : Odd m) (hd : 0 < d) :
    2 ^ v * m ∣ 2 ^ (j + d) - 2 ^ j ↔ v ≤ j ∧ orderOf (2 : ZMod m) ∣ d := by
  rw [← per, pow_add, ← Nat.mul_sub_one]
  refine ⟨fun h => ?_, fun ⟨hv, h⟩ => mul_dvd_mul (pow_dvd_pow 2 hv) h⟩
  have ho := Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' hd.ne').2 even_two) odd_one
  have hv := ((Nat.coprime_two_left.mpr ho).pow_left v).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans h)
  exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hv,
    ((Nat.coprime_two_right.mpr hm).pow_right j).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a204988.main := fun n hn => by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : a (2 ^ v * m) = max v 1 := by
    let w := max v 1; let t := orderOf (2 : ZMod m)
    have ht : 0 < t := Nat.pos_of_dvd_of_pos ((per m _).mp ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).symm)) (Nat.totient_pos.mpr hm.pos)
    have hit := (col (j := w) v hm ht).mpr ⟨le_max_left _ _, dvd_refl t⟩
    have least : kmin (2 ^ v * m) = w + t := IsLeast.csInf_eq ⟨⟨w, le_max_right _ _, by omega, hit⟩,
      fun k ⟨j, hj, hjk, h⟩ => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
        obtain ⟨hv, hdiv⟩ := (col v hm (by omega)).mp h
        exact Nat.add_le_add (max_le hv hj) (Nat.le_of_dvd (by omega) hdiv)⟩
    rw [a, least]
    exact IsLeast.csInf_eq ⟨⟨le_max_right _ _, by omega, hit⟩, fun j ⟨hj, hjk, h⟩ => by
      obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le hjk.le; rw [he] at h
      exact max_le ((col v hm (by omega)).mp h).1 hj⟩
  rw [ha, padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr hm ∘ even_iff_two_dvd.mpr), add_zero]
  cases v with
  | zero => simp [Nat.odd_iff.mp hm]
  | succ v => simp [pow_succ, Nat.mul_mod]
