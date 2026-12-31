import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1

namespace Erd679

/-- In a binary interval the base of the power test is constant. For each
squarefree modulus it suffices to inspect the first admissible residue. -/
theorem bucket_iff (m K n : ℕ) :
    (∀ k, K < k → k < n → k^(2*m+1) < (n-k)^(2*m) →
      (Nat.log 2 k+1)^(m*(n-k).primeFactors.card) < k^(m+1)) ↔
    ∀ b ≤ Nat.log 2 n, ∀ d ≤ n, Squarefree d →
      let L := max (K+1) (2^b)
      let z := L+(n-L)%d
      L ≤ n → z < n → z < 2^(b+1) → z^(2*m+1) < (n-z)^(2*m) →
        (b+1)^(m*d.primeFactors.card) < z^(m+1) := by
  constructor
  · intro h b _ d _ _
    dsimp only
    let L := max (K+1) (2^b)
    let z := L+(n-L)%d
    intro hL hz hb hsmall
    change z < n at hz
    have hcon : z ≡ n [MOD d] := by
      have he : L + (n-L) = n := by change L ≤ n at hL; omega
      exact he ▸ (Nat.mod_modEq (n-L) d).add_left L
    have hd := (Nat.modEq_iff_dvd' hz.le).mp hcon
    have hcard := Finset.card_le_card (Nat.primeFactors_mono hd (by omega : n-z ≠ 0))
    have hlog : Nat.log 2 z = b := (Nat.log_eq_iff (.inr ⟨by decide, by dsimp [z,L]; positivity⟩)).mpr
      ⟨le_trans (le_max_right ..) (Nat.le_add_right ..),hb⟩
    have hk : K < z := lt_of_lt_of_le (Nat.lt_succ_self K) (le_trans (le_max_left ..) (Nat.le_add_right ..))
    have htest := h z hk hz hsmall
    rw [hlog] at htest
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hcard)) htest
  · intro h k hk hkn hsmall
    let b := Nat.log 2 k
    let d := ∏ p ∈ (n-k).primeFactors, p
    have hd : d ∣ n-k := Nat.prod_primeFactors_dvd _
    have hdp : d.primeFactors = (n-k).primeFactors := Nat.primeFactors_prod_primeFactors _
    have hds : Squarefree d := by simpa only [d, ← Nat.radical_eq_prod_primeFactors] using (UniqueFactorizationMonoid.squarefree_radical (a := n-k))
    let L := max (K+1) (2^b)
    have hL : L ≤ k := max_le (by omega) (Nat.pow_log_le_self _ (by omega))
    have hcon : k ≡ n [MOD d] := (Nat.modEq_iff_dvd' hkn.le).mpr hd
    have hrem : (n-L)%d = (k-L)%d := Nat.ModEq.sub_right (hL.trans hkn.le) hL hcon.symm
    let z := L+(n-L)%d
    have hzk : z ≤ k := by dsimp [z]; rw [hrem]; have := Nat.mod_le (k-L) d; omega
    have hsmall' : z^(2*m+1) < (n-z)^(2*m) := lt_of_le_of_lt (Nat.pow_le_pow_left hzk _) (lt_of_lt_of_le hsmall (Nat.pow_le_pow_left (by omega) _))
    have ht := h b (Nat.log_mono_right hkn.le) d ((Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le ..)) hds
      (hL.trans hkn.le) (lt_of_le_of_lt hzk hkn) (lt_of_le_of_lt hzk (Nat.lt_pow_succ_log_self (by decide) k)) hsmall'
    rw [hdp] at ht
    exact lt_of_lt_of_le ht (Nat.pow_le_pow_left hzk _)

end Erd679

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1.H2 := by
  exact fun m K n => (Erd679.bucket_iff m K n).mpr
