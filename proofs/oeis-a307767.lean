import OMAStatements.S_oeis_a307767

open OMA.S_oeis_a307767

theorem OMA.solution : type_of% @OMA.S_oeis_a307767.main := fun n hn hodd h2 => by
  have tn : ∀ x, ¬ x ^ 2 ≡ 2 [MOD n] := fun x hx => by
    obtain ⟨a, t, ht, hk⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : (n - 1) / 2 ≠ 0)
    have hnk : n - 1 = 2 * ((n - 1) / 2) := by obtain ⟨r, hr⟩ := hodd; omega
    have key : ∀ m, m ∣ n → m ≡ 1 [MOD 2 ^ (a + 2)] := fun m => by
      induction m using Nat.recOnMul with
      | zero => intro h; rw [zero_dvd_iff] at h; omega
      | one => intro _; rfl
      | prime p hp =>
        intro hpn
        have hp2 : p ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ hpn))
        haveI := Fact.mk hp; haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
        have hy : (x : ZMod p) ^ 2 = 2 := by
          have h : ((x ^ 2 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff ..).mpr (hx.of_dvd hpn)
          exact_mod_cast h
        have h2p : (2 : ZMod p) ^ ((n - 1) / 2) = -1 := by
          have := congrArg (ZMod.castHom hpn (ZMod p)) h2
          rw [map_pow, map_neg, map_one, map_ofNat] at this; exact this
        let z : ZMod p := (x : ZMod p) ^ t
        have hz1 : z ^ (2 ^ (a + 1)) = -1 := by
          rw [show z = (x : ZMod p) ^ t from rfl, ← pow_mul, show t * 2 ^ (a + 1) = 2 * (2 ^ a * t) by ring,
            pow_mul, hy, ← hk, h2p]
        have hz2 : z ^ (2 ^ (a + 1 + 1)) = 1 := by rw [pow_succ 2 (a + 1), pow_mul, hz1, neg_one_sq]
        have hord : orderOf z = 2 ^ (a + 1 + 1) := orderOf_eq_prime_pow (by rw [hz1]; exact ZMod.neg_one_ne_one) hz2
        have hz0 : z ≠ 0 := fun h0 => by rw [h0, zero_pow (by positivity)] at hz1; exact (neg_ne_zero.mpr one_ne_zero) hz1.symm
        exact ((Nat.modEq_iff_dvd' hp.one_le).mpr (hord ▸ ZMod.orderOf_dvd_card_sub_one hz0)).symm
      | mul u v iha ihb =>
        intro huv; simpa using (iha ((dvd_mul_right u v).trans huv)).mul (ihb ((dvd_mul_left v u).trans huv))
    have hd : 2 ^ (a + 2) ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp (key n dvd_rfl).symm
    rw [hnk, hk] at hd
    have h2t : 2 ∣ t := (mul_dvd_mul_iff_left (by positivity : 2 * 2 ^ a ≠ 0)).mp
      (by rwa [show 2 * 2 ^ a * 2 = 2 ^ (a + 2) by ring, show 2 * 2 ^ a * t = 2 * (2 ^ a * t) by ring])
    exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h2t)
  have hmem : 2 ∈ {q : ℕ | ¬ ∃ x : ℕ, x < n ∧ x ^ 2 ≡ q [MOD n]} := fun ⟨x, _, hx⟩ => tn x hx
  have hA : A020649 n = 2 := le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ fun q hq => by
    by_contra! hlt; apply hq; interval_cases q
    · exact ⟨0, by omega, by norm_num [Nat.ModEq]⟩
    · exact ⟨1, by omega, by norm_num [Nat.ModEq]⟩)
  exact ⟨hA, fun hnp => ⟨hodd, by omega, hnp, by rw [hA]; exact_mod_cast h2⟩⟩
