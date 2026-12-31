import OMAReductions.R_oeis_a323250_R1_H2_R2

namespace OEISA323250R2H1

private theorem exists_pow_six_iff_of_cyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    (u : G) :
    (∃ y : G, y ^ 6 = u) ↔ u ^ (Fintype.card G / Nat.gcd 6 (Fintype.card G)) = 1 := by
  set n := Fintype.card G
  set d := Nat.gcd 6 n
  have hn_pos : 0 < n := Fintype.card_pos
  have hd_dvd6 : d ∣ 6 := Nat.gcd_dvd_left 6 n
  have hd_dvdn : d ∣ n := Nat.gcd_dvd_right 6 n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (by decide)
  constructor
  · rintro ⟨y, rfl⟩
    rw [← pow_mul]
    have hmul : 6 * (n / d) = (6 / d) * n := by
      have h1 := Nat.mul_div_cancel' hd_dvd6
      have h2 := Nat.mul_div_cancel' hd_dvdn
      nlinarith
    rw [hmul, mul_comm, pow_mul, pow_card_eq_one, one_pow]
  · intro hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hord : orderOf g = n := by
      simpa [Nat.card_eq_fintype_card] using orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨k, hk⟩ := hg u
    dsimp only at hk
    have hgn : g ^ n = 1 := pow_card_eq_one
    have hgnZ : g ^ (n : ℤ) = 1 := by exact_mod_cast hgn
    have hpow_mod : g ^ k = g ^ ((k % (n : ℤ)).toNat) := by
      have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have hdecomp : k = (n : ℤ) * (k / (n : ℤ)) + k % (n : ℤ) := (Int.mul_ediv_add_emod k n).symm
      conv_lhs => rw [hdecomp, zpow_add, zpow_mul, hgnZ, one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    set a := (k % (n : ℤ)).toNat
    have hu_eq : u = g ^ a := by rw [← hk, hpow_mod]
    rw [hu_eq, ← pow_mul] at hu
    have hdvd_ord : n ∣ a * (n / d) := by
      have htmp := orderOf_dvd_of_pow_eq_one hu
      rwa [hord] at htmp
    have hd_dvda : d ∣ a := by
      obtain ⟨q, hq⟩ := hdvd_ord
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvdn) hd_pos
      have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvdn).symm
      have h1 : a * (n / d) = (d * q) * (n / d) := by
        nlinarith [hq, hn_eq]
      exact ⟨q, Nat.eq_of_mul_eq_mul_right hnd_pos h1⟩
    obtain ⟨q, hq⟩ := hd_dvda
    have hbez : (d : ℤ) = 6 * Nat.gcdA 6 n + (n : ℤ) * Nat.gcdB 6 n := Nat.gcd_eq_gcd_ab 6 n
    let r : ℤ := (q : ℤ) * Nat.gcdA 6 n
    let s : ℤ := (q : ℤ) * Nat.gcdB 6 n
    have ha_lin : (a : ℤ) = 6 * r + (n : ℤ) * s := by
      have h1 : (a : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [h1, hbez]
      dsimp only [r, s]
      ring
    refine ⟨g ^ r, ?_⟩
    rw [hu_eq, ← zpow_natCast g a, ha_lin, zpow_add, zpow_mul g (n : ℤ) s, hgnZ, one_zpow, mul_one]
    rw [← zpow_natCast (g ^ r) 6, ← zpow_mul, mul_comm]
    rfl

private theorem pow_six_prime_pow_iff {p e t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_he : 1 ≤ e) (ht : t ≠ 0) :
    (∃ x : ℕ, x ^ 6 ≡ t [MOD p ^ e]) ↔
      (t.factorization p < e →
        let v := t.factorization p
        let m := p ^ (e - v)
        6 ∣ v ∧ (t / p ^ v) ^ (Nat.totient m / Nat.gcd 6 (Nat.totient m)) ≡ 1 [MOD m]) := by
  set v := t.factorization p
  set u := t / p ^ v
  have ht_eq : p ^ v * u = t := Nat.mul_div_cancel' (Nat.ordProj_dvd t p)
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp ht
  have hu_cop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hu_ndvd).symm
  constructor
  · rintro ⟨x, hx⟩ hvlt
    set m := p ^ (e - v)
    have hpe : p ^ e = p ^ v * m := by
      rw [← pow_add, Nat.add_sub_cancel' hvlt.le]
    have hpv_dvd_t : p ^ v ∣ t := Nat.ordProj_dvd t p
    have hpv_dvd_x6 : p ^ v ∣ x ^ 6 := by
      have h1 : p ^ v ∣ p ^ e := Nat.pow_dvd_pow p hvlt.le
      exact (Nat.ModEq.dvd_iff (hx.of_dvd h1) (dvd_refl _)).mpr hpv_dvd_t
    have hpv1_ndvd_t : ¬ p ^ (v + 1) ∣ t := by
      intro hd
      have hle : v + 1 ≤ t.factorization p := (hp.pow_dvd_iff_le_factorization ht).mp hd
      omega
    have hpv1_ndvd_x6 : ¬ p ^ (v + 1) ∣ x ^ 6 := by
      intro hd
      have h1 : p ^ (v + 1) ∣ p ^ e := Nat.pow_dvd_pow p hvlt
      exact hpv1_ndvd_t ((Nat.ModEq.dvd_iff (hx.of_dvd h1) (dvd_refl _)).mp hd)
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact hpv1_ndvd_x6 (by simp)
    have hx6_ne : x ^ 6 ≠ 0 := pow_ne_zero 6 hx_ne
    have hv_eq : (x ^ 6).factorization p = v := by
      have hle : v ≤ (x ^ 6).factorization p := (hp.pow_dvd_iff_le_factorization hx6_ne).mp hpv_dvd_x6
      have hlt : ¬ v + 1 ≤ (x ^ 6).factorization p := fun h =>
        hpv1_ndvd_x6 ((hp.pow_dvd_iff_le_factorization hx6_ne).mpr h)
      omega
    have h6v : 6 ∣ v := by
      rw [Nat.factorization_pow] at hv_eq
      exact ⟨x.factorization p, by simpa using hv_eq.symm⟩
    refine ⟨h6v, ?_⟩
    obtain ⟨w, hw⟩ := h6v
    have hpw_dvd_x : p ^ w ∣ x := by
      rw [hp.pow_dvd_iff_le_factorization hx_ne]
      rw [Nat.factorization_pow] at hv_eq
      simp only [Finsupp.smul_apply, smul_eq_mul] at hv_eq
      omega
    set y := x / p ^ w
    have hx_eq : p ^ w * y = x := Nat.mul_div_cancel' hpw_dvd_x
    have hx6_eq : x ^ 6 = p ^ v * y ^ 6 := by
      rw [← hx_eq, mul_pow, ← pow_mul, mul_comm w 6, ← hw]
    have hy_cong : y ^ 6 ≡ u [MOD m] := by
      rw [hx6_eq, ← ht_eq, hpe] at hx
      exact Nat.ModEq.mul_left_cancel' (pow_ne_zero v hp.ne_zero) hx
    have hu_cop_m : Nat.Coprime u m := hu_cop.pow_right (e - v)
    have hy_ndvd : ¬ p ∣ y := by
      intro hpy
      have hpy6 : p ∣ y ^ 6 := dvd_pow hpy (by decide)
      have hpm : p ∣ m := dvd_pow_self p (by omega)
      have hpu : p ∣ u := (Nat.ModEq.dvd_iff (hy_cong.of_dvd hpm) (dvd_refl p)).mp hpy6
      exact hu_ndvd hpu
    have hy_cop_m : Nat.Coprime y m := ((hp.coprime_iff_not_dvd.mpr hy_ndvd).symm).pow_right (e - v)
    have hm_pos : 0 < m := pow_pos hp.pos _
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 (e - v)
    let uy : (ZMod m)ˣ := ZMod.unitOfCoprime y hy_cop_m
    let uu : (ZMod m)ˣ := ZMod.unitOfCoprime u hu_cop_m
    have hpow_u : uy ^ 6 = uu := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, uy, uu, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact hy_cong
    have hcrit := (exists_pow_six_iff_of_cyclic uu).mp ⟨uy, hpow_u⟩
    rw [ZMod.card_units_eq_totient] at hcrit
    have hval := congrArg Units.val hcrit
    simp only [Units.val_pow_eq_pow_val, Units.val_one, uu, ZMod.coe_unitOfCoprime] at hval
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hval
    exact hval
  · intro hcond
    by_cases hvlt : v < e
    · obtain ⟨⟨w, hw⟩, hcrit⟩ := hcond hvlt
      set m := p ^ (e - v)
      have hm_pos : 0 < m := pow_pos hp.pos _
      have : NeZero m := ⟨hm_pos.ne'⟩
      have : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 (e - v)
      have hu_cop_m : Nat.Coprime u m := hu_cop.pow_right (e - v)
      let uu : (ZMod m)ˣ := ZMod.unitOfCoprime u hu_cop_m
      have hu_pow : uu ^ (Fintype.card (ZMod m)ˣ / Nat.gcd 6 (Fintype.card (ZMod m)ˣ)) = 1 := by
        rw [ZMod.card_units_eq_totient]
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one, uu, ZMod.coe_unitOfCoprime]
        rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact hcrit
      obtain ⟨uy, huy⟩ := (exists_pow_six_iff_of_cyclic uu).mpr hu_pow
      let y : ℕ := (uy : ZMod m).val
      have hy_cast : (y : ZMod m) = (uy : ZMod m) := ZMod.natCast_zmod_val _
      have hy_cong : y ^ 6 ≡ u [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hy_cast]
        have := congrArg Units.val huy
        simpa [uu, ZMod.coe_unitOfCoprime] using this
      refine ⟨p ^ w * y, ?_⟩
      have hpe : p ^ e = p ^ v * m := by
        rw [← pow_add, Nat.add_sub_cancel' hvlt.le]
      rw [mul_pow, ← pow_mul, mul_comm w 6, ← hw, ← ht_eq, hpe]
      exact hy_cong.mul_left' (p ^ v)
    · have hle : e ≤ v := by omega
      refine ⟨0, ?_⟩
      have hdvd : p ^ e ∣ t := dvd_trans (Nat.pow_dvd_pow p hle) (Nat.ordProj_dvd t p)
      rw [zero_pow (by decide)]
      exact (Nat.modEq_zero_iff_dvd.mpr hdvd).symm

private theorem exists_pow_six_crt : ∀ (S : ℕ), 0 < S → ∀ t : ℕ,
    (∃ x : ℕ, x ^ 6 ≡ t [MOD S]) ↔
      ∀ p ∈ S.primeFactors, ∃ x : ℕ, x ^ 6 ≡ t [MOD p ^ (S.factorization p)] := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro hS t
    by_cases h1 : S = 1
    · subst h1
      constructor
      · intro _ p hp; simp at hp
      · intro _; exact ⟨0, by simp [Nat.ModEq, Nat.mod_one]⟩
    · obtain ⟨p, hp, hpS⟩ := Nat.exists_prime_and_dvd h1
      have hp_mem : p ∈ S.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpS, hS.ne'⟩
      set e := S.factorization p
      set R := S / p ^ e
      have hSR : p ^ e * R = S := Nat.mul_div_cancel' (Nat.ordProj_dvd S p)
      have hcop : Nat.Coprime (p ^ e) R := by
        have hnd : ¬ p ∣ R := Nat.not_dvd_ordCompl hp hS.ne'
        exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
      have hR_pos : 0 < R := Nat.pos_of_ne_zero fun hR0 => by
        rw [hR0, mul_zero] at hSR
        omega
      have he_pos : 0 < e := hp.factorization_pos_of_dvd hS.ne' hpS
      have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
      have hR_lt : R < S := by
        calc R = 1 * R := (one_mul R).symm
          _ < p ^ e * R := Nat.mul_lt_mul_of_pos_right hpe_gt hR_pos
          _ = S := hSR
      have hfac_R : ∀ q ∈ R.primeFactors, q ∈ S.primeFactors ∧ R.factorization q = S.factorization q := by
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        have hqS : q ∣ S := hSR ▸ dvd_mul_of_dvd_right hq'.2.1 _
        refine ⟨Nat.mem_primeFactors.mpr ⟨hq'.1, hqS, hS.ne'⟩, ?_⟩
        have hqp : q ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hp hS.ne' hq'.2.1
        have hadd : S.factorization q = (p ^ e).factorization q + R.factorization q := by
          rw [← hSR, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hR_pos.ne']
          rfl
        have h0 : (p ^ e).factorization q = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq'.1 hp).mp h)),
              mul_zero]
        omega
      constructor
      · rintro ⟨x, hx⟩ q hq
        have hdvd : q ^ (S.factorization q) ∣ S := Nat.ordProj_dvd S q
        exact ⟨x, hx.of_dvd hdvd⟩
      · intro hall
        obtain ⟨x1, hx1⟩ := hall p hp_mem
        have hR_all : ∀ q ∈ R.primeFactors, ∃ x : ℕ, x ^ 6 ≡ t [MOD q ^ (R.factorization q)] := by
          intro q hq
          obtain ⟨hqS, hfq⟩ := hfac_R q hq
          rw [hfq]
          exact hall q hqS
        obtain ⟨x2, hx2⟩ := (ih R hR_lt hR_pos t).mpr hR_all
        let z := Nat.chineseRemainder hcop x1 x2
        refine ⟨z.val, ?_⟩
        rw [← hSR, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
        exact ⟨(z.property.1.pow 6).trans hx1, (z.property.2.pow 6).trans hx2⟩

end OEISA323250R2H1

theorem OMA.solution : OMA.R_oeis_a323250_R1_H2_R2.H1 := by
  intro S t hodd ht
  have hS_pos : 0 < S := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [OEISA323250R2H1.exists_pow_six_crt S hS_pos t]
  constructor
  · intro h p hp hlt
    have hp' := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp'.2.1)
    have he : 1 ≤ S.factorization p := hp'.1.factorization_pos_of_dvd hS_pos.ne' hp'.2.1
    exact ((OEISA323250R2H1.pow_six_prime_pow_iff hp'.1 hp2 he ht).mp (h p hp)) hlt
  · intro h p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp'.2.1)
    have he : 1 ≤ S.factorization p := hp'.1.factorization_pos_of_dvd hS_pos.ne' hp'.2.1
    exact (OEISA323250R2H1.pow_six_prime_pow_iff hp'.1 hp2 he ht).mpr (h p hp)
