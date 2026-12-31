import OMAStatements.S_mo_513069_c2

namespace OMA.S_mo_513069_c2.Proof

private lemma advance_scale (s a b : ℕ) :
    advance (s * a) (s * b) = s * ((s * (a * b)) % (a + b)) := by
  unfold advance
  rw [show s * a * (s * b) = s * (s * (a * b)) by ring,
    show s * a + s * b = s * (a + b) by ring, Nat.mul_mod_mul_left]

private lemma closes_scale_iff {s a b c : ℕ} (hs : 0 < s)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < a + c) :
    closesInThree (s * a) (s * b) (s * c) ↔
      Nat.ModEq (a + b) (s * (a * b)) c ∧
      Nat.ModEq (b + c) (s * (b * c)) a ∧
      Nat.ModEq (a + c) (s * (c * a)) b := by
  unfold closesInThree
  have hmod : ∀ u v m : ℕ, v < m → (s * (u % m) = s * v ↔ Nat.ModEq m u v) := by
    intro u v m hvm
    constructor
    · intro h
      have := Nat.eq_of_mul_eq_mul_left hs h
      rw [Nat.ModEq, this, Nat.mod_eq_of_lt hvm]
    · intro h
      rw [Nat.ModEq, Nat.mod_eq_of_lt hvm] at h
      rw [h]
  have h1 : advance (s * a) (s * b) = s * ((s * (a * b)) % (a + b)) :=
    advance_scale s a b
  have h2 : advance (s * b) (s * c) = s * ((s * (b * c)) % (b + c)) :=
    advance_scale s b c
  have h3 : advance (s * c) (s * a) = s * ((s * (c * a)) % (a + c)) := by
    rw [show a + c = c + a by omega]
    exact advance_scale s c a
  rw [h1, h2, h3, hmod _ c (a + b) hab, hmod _ a (b + c) hbc, hmod _ b (a + c) hca]

private lemma coprime_mul_add {a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.Coprime (a * b) (a + b) := by
  refine Nat.Coprime.mul_left ?_ ?_
  · rw [add_comm, Nat.coprime_add_self_right]; exact hab
  · rw [Nat.coprime_add_self_right]; exact hab.symm

private lemma closes_coprime {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : closesInThree x y z) :
    let g := x.gcd (y.gcd z)
    0 < g ∧ g * (x / g) = x ∧ g * (y / g) = y ∧ g * (z / g) = z ∧
    Nat.Coprime (x / g) (y / g) ∧ Nat.Coprime (y / g) (z / g) ∧ Nat.Coprime (x / g) (z / g) ∧
    x / g < y / g + z / g ∧ y / g < x / g + z / g ∧ z / g < x / g + y / g := by
  obtain ⟨h1, h2, h3⟩ := h
  set g := x.gcd (y.gcd z)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro hg0; simp [g] at hg0; omega)
  have hgx : g ∣ x := Nat.gcd_dvd_left x _
  have hgy : g ∣ y := (Nat.gcd_dvd_right x _).trans (Nat.gcd_dvd_left y z)
  have hgz : g ∣ z := (Nat.gcd_dvd_right x _).trans (Nat.gcd_dvd_right y z)
  have hxe : g * (x / g) = x := Nat.mul_div_cancel' hgx
  have hye : g * (y / g) = y := Nat.mul_div_cancel' hgy
  have hze : g * (z / g) = z := Nat.mul_div_cancel' hgz
  have hdvd_mod : ∀ u v w : ℕ, advance u v = w → u.gcd v ∣ w := by
    intro u v w huv
    unfold advance at huv
    have hd1 : u.gcd v ∣ u * v := (Nat.gcd_dvd_left u v).mul_right v
    have hd2 : u.gcd v ∣ u + v := dvd_add (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
    rw [← huv]
    exact (Nat.dvd_mod_iff hd2).mpr hd1
  have hxy_g : x.gcd y = g :=
    Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.gcd_dvd_left x y) (Nat.dvd_gcd (Nat.gcd_dvd_right x y) (hdvd_mod x y z h1)))
      (Nat.dvd_gcd hgx hgy)
  have hyz_g : y.gcd z = g :=
    Nat.dvd_antisymm
      (Nat.dvd_gcd (hdvd_mod y z x h2) (Nat.dvd_gcd (Nat.gcd_dvd_left y z) (Nat.gcd_dvd_right y z)))
      (Nat.dvd_gcd hgy hgz)
  have hzx_g : z.gcd x = g :=
    Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.gcd_dvd_right z x) (Nat.dvd_gcd (hdvd_mod z x y h3) (Nat.gcd_dvd_left z x)))
      (Nat.dvd_gcd hgz hgx)
  have hcop : ∀ u v : ℕ, g ∣ u → g ∣ v → u.gcd v = g → Nat.Coprime (u / g) (v / g) := by
    intro u v hgu hgv hgcd
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmul : g * (u / g).gcd (v / g) = u.gcd v := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hgu, Nat.mul_div_cancel' hgv]
    rw [hgcd] at hmul
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hlt1 : x < y + z := by rw [← h2]; exact Nat.mod_lt _ (by omega)
  have hlt2 : y < z + x := by rw [← h3]; exact Nat.mod_lt _ (by omega)
  have hlt3 : z < x + y := by rw [← h1]; exact Nat.mod_lt _ (by omega)
  have hlt_div : ∀ u v w : ℕ, u < v + w → g ∣ u → g ∣ v → g ∣ w → u / g < v / g + w / g := by
    intro u v w hlt hgu hgv hgw
    have : g * (u / g) < g * (v / g + w / g) := by
      rw [mul_add, Nat.mul_div_cancel' hgu, Nat.mul_div_cancel' hgv, Nat.mul_div_cancel' hgw]
      exact hlt
    exact (Nat.mul_lt_mul_left hg_pos).mp this
  refine ⟨hg_pos, hxe, hye, hze, hcop x y hgx hgy hxy_g, hcop y z hgy hgz hyz_g,
    (hcop z x hgz hgx hzx_g).symm,
    hlt_div x y z hlt1 hgx hgy hgz,
    by rw [add_comm (x / g) (z / g)]; exact hlt_div y z x (by omega) hgy hgz hgx,
    hlt_div z x y hlt3 hgz hgx hgy⟩

private lemma crt_two {m₁ m₂ a₁ a₂ : ℕ} (h : Nat.ModEq (m₁.gcd m₂) a₁ a₂) :
    ∃ x : ℕ, Nat.ModEq m₁ x a₁ ∧ Nat.ModEq m₂ x a₂ := by
  by_cases hm1 : m₁ = 0
  · subst hm1; simp only [Nat.gcd_zero_left] at h; exact ⟨a₁, Nat.ModEq.refl _, h⟩
  by_cases hm2 : m₂ = 0
  · subst hm2; simp only [Nat.gcd_zero_right] at h; exact ⟨a₂, h.symm, Nat.ModEq.refl _⟩
  set d := m₁.gcd m₂
  have hdiff : (d : ℤ) ∣ ((a₂ : ℤ) - (a₁ : ℤ)) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
  have hbez : (d : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ :=
    Nat.gcd_eq_gcd_ab m₁ m₂
  obtain ⟨q, hq⟩ := hdiff
  let z : ℤ := (a₁ : ℤ) + (m₁ : ℤ) * Nat.gcdA m₁ m₂ * q
  let L : ℕ := m₁.lcm m₂
  have hLpos : 0 < L := Nat.lcm_pos (Nat.pos_of_ne_zero hm1) (Nat.pos_of_ne_zero hm2)
  let x : ℕ := (z % (L : ℤ)).toNat
  have hz_nn : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (by omega)
  have hx_mod : (x : ℤ) ≡ z [ZMOD (L : ℤ)] := by
    rw [show (x : ℤ) = z % (L : ℤ) from Int.toNat_of_nonneg hz_nn]
    exact Int.mod_modEq z L
  have hx1 : (x : ℤ) ≡ (a₁ : ℤ) [ZMOD (m₁ : ℤ)] := by
    refine (hx_mod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m₁ m₂))).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(Nat.gcdA m₁ m₂ * q), by simp only [z]; ring⟩
  have hx2 : (x : ℤ) ≡ (a₂ : ℤ) [ZMOD (m₂ : ℤ)] := by
    refine (hx_mod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m₁ m₂))).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB m₁ m₂ * q, ?_⟩
    simp only [z]
    linear_combination q * hbez + hq
  exact ⟨x, Int.natCast_modEq_iff.mp hx1, Int.natCast_modEq_iff.mp hx2⟩

private lemma int_dvd_of_prime_pow_dvd {d : ℕ} (hd : 0 < d) (z : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p ^ d.factorization p : ℤ) ∣ z) : (d : ℤ) ∣ z := by
  by_cases hz : z = 0
  · subst hz; exact dvd_zero _
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hnat : d ∣ z.natAbs := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hd) hna]
    intro p
    by_cases hp : p.Prime
    · have hpz : p ^ d.factorization p ∣ z.natAbs := by
        have h' : ((p ^ d.factorization p : ℕ) : ℤ) ∣ z := by exact_mod_cast h p hp
        exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h')
      exact (hp.pow_dvd_iff_le_factorization hna).mp hpz
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)

private lemma crt_three {m₁ m₂ m₃ s₁ s₂ s₃ : ℕ}
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) (hm3 : 0 < m₃)
    (h12 : Nat.ModEq (m₁.gcd m₂) s₁ s₂)
    (h13 : Nat.ModEq (m₁.gcd m₃) s₁ s₃)
    (h23 : Nat.ModEq (m₂.gcd m₃) s₂ s₃) :
    ∃ x : ℕ, Nat.ModEq m₁ x s₁ ∧ Nat.ModEq m₂ x s₂ ∧ Nat.ModEq m₃ x s₃ := by
  obtain ⟨t, ht1, ht2⟩ := crt_two h12
  have hd_pos : 0 < (m₁.lcm m₂).gcd m₃ := Nat.gcd_pos_of_pos_right _ hm3
  have ht3 : Nat.ModEq ((m₁.lcm m₂).gcd m₃) t s₃ := by
    refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ?_)
    refine int_dvd_of_prime_pow_dvd hd_pos ((s₃ : ℤ) - (t : ℤ)) fun p hp => ?_
    have hmin : ((m₁.lcm m₂).gcd m₃).factorization p =
        min (max (m₁.factorization p) (m₂.factorization p)) (m₃.factorization p) := by
      rw [Nat.factorization_gcd (Nat.ne_of_gt (Nat.lcm_pos hm1 hm2)) (Nat.ne_of_gt hm3),
        Nat.factorization_lcm (Nat.ne_of_gt hm1) (Nat.ne_of_gt hm2)]
      rfl
    rw [hmin]
    by_cases hle : m₁.factorization p ≤ m₂.factorization p
    · rw [max_eq_right hle]
      have hpe2 : p ^ min (m₂.factorization p) (m₃.factorization p) ∣ m₂.gcd m₃ := by
        rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp.pos _)) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right m₂ hm3))]
        rw [Nat.factorization_gcd (Nat.ne_of_gt hm2) (Nat.ne_of_gt hm3), hp.factorization_pow]
        intro q; by_cases hq : q = p <;> simp [hq]
      have hpe_m2 : p ^ min (m₂.factorization p) (m₃.factorization p) ∣ m₂ :=
        hpe2.trans (Nat.gcd_dvd_left m₂ m₃)
      have hd1 : (p ^ min (m₂.factorization p) (m₃.factorization p) : ℤ) ∣ ((s₃ : ℤ) - (s₂ : ℤ)) :=
        (Int.natCast_dvd_natCast.mpr hpe2).trans (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h23))
      have hd2 : (p ^ min (m₂.factorization p) (m₃.factorization p) : ℤ) ∣ ((s₂ : ℤ) - (t : ℤ)) :=
        (Int.natCast_dvd_natCast.mpr hpe_m2).trans (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ht2))
      simpa [sub_add_sub_cancel] using dvd_add hd1 hd2
    · rw [max_eq_left (le_of_not_ge hle)]
      have hpe1 : p ^ min (m₁.factorization p) (m₃.factorization p) ∣ m₁.gcd m₃ := by
        rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp.pos _)) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right m₁ hm3))]
        rw [Nat.factorization_gcd (Nat.ne_of_gt hm1) (Nat.ne_of_gt hm3), hp.factorization_pow]
        intro q; by_cases hq : q = p <;> simp [hq]
      have hpe_m1 : p ^ min (m₁.factorization p) (m₃.factorization p) ∣ m₁ :=
        hpe1.trans (Nat.gcd_dvd_left m₁ m₃)
      have hd1 : (p ^ min (m₁.factorization p) (m₃.factorization p) : ℤ) ∣ ((s₃ : ℤ) - (s₁ : ℤ)) :=
        (Int.natCast_dvd_natCast.mpr hpe1).trans (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h13))
      have hd2 : (p ^ min (m₁.factorization p) (m₃.factorization p) : ℤ) ∣ ((s₁ : ℤ) - (t : ℤ)) :=
        (Int.natCast_dvd_natCast.mpr hpe_m1).trans (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ht1))
      simpa [sub_add_sub_cancel] using dvd_add hd1 hd2
  obtain ⟨x, hx12, hx3⟩ := crt_two ht3
  exact ⟨x, (hx12.of_dvd (Nat.dvd_lcm_left m₁ m₂)).trans ht1,
    (hx12.of_dvd (Nat.dvd_lcm_right m₁ m₂)).trans ht2, hx3⟩

private lemma exists_inv_mod (u v m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime u m) :
    ∃ s : ℕ, Nat.ModEq m (s * u) v := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hu : IsUnit (u : ZMod m) := (ZMod.isUnit_iff_coprime u m).mpr hcop
  let r : ZMod m := (v : ZMod m) * ((hu.unit⁻¹ : (ZMod m)ˣ) : ZMod m)
  refine ⟨r.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simp only [r, ZMod.natCast_zmod_val, mul_assoc]
  rw [show ((hu.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) = 1 from by
    exact_mod_cast Units.inv_mul hu.unit, mul_one]

private lemma compat_pair {a b c s₁ s₂ : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop_ab : Nat.Coprime a b)
    (hs1 : Nat.ModEq (a + b) (s₁ * (a * b)) c)
    (hs2 : Nat.ModEq (b + c) (s₂ * (b * c)) a) :
    Nat.ModEq ((a + b).gcd (b + c)) s₁ s₂ := by
  set d := (a + b).gcd (b + c)
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
  have : NeZero d := ⟨hd0⟩
  have hd1 : d ∣ a + b := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ b + c := Nat.gcd_dvd_right _ _
  have h1 : (s₁ : ZMod d) * ((a : ZMod d) * (b : ZMod d)) = (c : ZMod d) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (hs1.of_dvd hd1)
    push_cast at this; exact this
  have h2 : (s₂ : ZMod d) * ((b : ZMod d) * (c : ZMod d)) = (a : ZMod d) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (hs2.of_dvd hd2)
    push_cast at this; exact this
  have hab0 : (a : ZMod d) + (b : ZMod d) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a + b) d).mpr hd1
  have hbc0 : (b : ZMod d) + (c : ZMod d) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (b + c) d).mpr hd2
  have hca : (c : ZMod d) = (a : ZMod d) := by linear_combination hbc0 - hab0
  have hcop_d : Nat.Coprime (a * b) d :=
    (coprime_mul_add hcop_ab).coprime_dvd_right hd1
  have hu : IsUnit ((a * b : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (a * b) d).mpr hcop_d
  have hmul : (s₁ : ZMod d) * ((a * b : ℕ) : ZMod d) = (s₂ : ZMod d) * ((a * b : ℕ) : ZMod d) := by
    push_cast
    calc (s₁ : ZMod d) * ((a : ZMod d) * (b : ZMod d))
        = (c : ZMod d) := h1
      _ = (a : ZMod d) := hca
      _ = (s₂ : ZMod d) * ((b : ZMod d) * (c : ZMod d)) := h2.symm
      _ = (s₂ : ZMod d) * ((b : ZMod d) * (a : ZMod d)) := by rw [hca]
      _ = (s₂ : ZMod d) * ((a : ZMod d) * (b : ZMod d)) := by ring
  have heq : (s₁ : ZMod d) = (s₂ : ZMod d) := by
    have := congrArg (· * ((hu.unit⁻¹ : (ZMod d)ˣ) : ZMod d)) hmul
    simp only [mul_assoc, show ((a * b : ℕ) : ZMod d) * ((hu.unit⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 from by
      exact_mod_cast Units.mul_inv hu.unit, mul_one] at this
    exact this
  exact (ZMod.natCast_eq_natCast_iff s₁ s₂ d).mp heq

private lemma exists_scaling {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : a < b + c) (hca : b < a + c) (hab : c < a + b)
    (hcop_ab : Nat.Coprime a b) (hcop_bc : Nat.Coprime b c) (hcop_ac : Nat.Coprime a c) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ s₀ ≤ scaleModulus a b c ∧
      ∀ s : ℕ, 0 < s → Nat.ModEq (scaleModulus a b c) s s₀ →
        closesInThree (s * a) (s * b) (s * c) := by
  obtain ⟨s₁, hs1⟩ := exists_inv_mod (a * b) c (a + b) (by omega) (coprime_mul_add hcop_ab)
  obtain ⟨s₂, hs2⟩ := exists_inv_mod (b * c) a (b + c) (by omega) (coprime_mul_add hcop_bc)
  obtain ⟨s₃, hs3⟩ := exists_inv_mod (c * a) b (a + c) (by omega)
    (by rw [add_comm]; exact coprime_mul_add hcop_ac.symm)
  have h12 := compat_pair ha hb hcop_ab hs1 hs2
  have h23 := compat_pair hb hc hcop_bc hs2 (by rwa [add_comm a c] at hs3)
  have h31 := compat_pair hc ha hcop_ac.symm (by rwa [add_comm a c] at hs3) hs1
  have h13 : Nat.ModEq ((a + b).gcd (a + c)) s₁ s₃ := by
    rw [Nat.gcd_comm]; rw [add_comm c a] at h31; exact h31.symm
  have h23' : Nat.ModEq ((b + c).gcd (a + c)) s₂ s₃ := by rwa [add_comm c a] at h23
  obtain ⟨x, hx1, hx2, hx3⟩ := crt_three (by omega) (by omega) (by omega) h12 h13 h23'
  set L := scaleModulus a b c
  have hLpos : 0 < L := Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
  let s₀ := if x % L = 0 then L else x % L
  have hs0_lo : 1 ≤ s₀ := by
    dsimp only [s₀]; split_ifs with h0
    · exact hLpos
    · omega
  have hs0_hi : s₀ ≤ L := by
    dsimp only [s₀]; split_ifs with h0
    · exact le_refl L
    · exact le_of_lt (Nat.mod_lt x hLpos)
  have hs0_mod : Nat.ModEq L s₀ x := by
    dsimp only [s₀]; split_ifs with h0
    · rw [Nat.ModEq, Nat.mod_self, h0]
    · exact Nat.mod_modEq x L
  refine ⟨s₀, hs0_lo, hs0_hi, fun s hs hss0 => ?_⟩
  have hsx : Nat.ModEq L s x := hss0.trans hs0_mod
  have hm1 : Nat.ModEq (a + b) s x := hsx.of_dvd (Nat.dvd_lcm_left _ _)
  have hm2 : Nat.ModEq (b + c) s x :=
    hsx.of_dvd ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  have hm3 : Nat.ModEq (a + c) s x :=
    hsx.of_dvd ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  exact (closes_scale_iff hs hab hbc hca).mpr
    ⟨((hm1.trans hx1).mul_right (a * b)).trans hs1,
     ((hm2.trans hx2).mul_right (b * c)).trans hs2,
     ((hm3.trans hx3).mul_right (c * a)).trans hs3⟩

private lemma scaling_imp_coprime {a b c : ℕ}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c) (hg : a.gcd (b.gcd c) = 1)
    (hbc : a < b + c) (hca : b < a + c) (hab : c < a + b)
    (h : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ s₀ ≤ scaleModulus a b c ∧
      ∀ s : ℕ, 0 < s → Nat.ModEq (scaleModulus a b c) s s₀ →
        closesInThree (s * a) (s * b) (s * c)) :
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  obtain ⟨s₀, hs0_lo, _, hs0⟩ := h
  obtain ⟨h1, h2, h3⟩ := (closes_scale_iff (by omega) hab hbc hca).mp (hs0 s₀ (by omega) (Nat.ModEq.refl _))
  have hpair : ∀ u v w : ℕ, Nat.ModEq (u + v) (s₀ * (u * v)) w → u.gcd v ∣ w := by
    intro u v w hm
    have hd1 : u.gcd v ∣ u + v := dvd_add (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
    have hd2 : u.gcd v ∣ s₀ * (u * v) := ((Nat.gcd_dvd_left u v).mul_right v).mul_left s₀
    have hz : (u.gcd v : ℤ) ∣ (w : ℤ) - (s₀ * (u * v) : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hd1).trans (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm))
    exact Int.natCast_dvd_natCast.mp (by
      simpa [sub_add_cancel] using dvd_add hz (Int.natCast_dvd_natCast.mpr hd2))
  refine ⟨?_, ?_, ?_⟩
  · have hdv : a.gcd b ∣ a.gcd (b.gcd c) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a b) (Nat.dvd_gcd (Nat.gcd_dvd_right a b) (hpair a b c h1))
    rw [hg] at hdv; exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdv)
  · have hdv : b.gcd c ∣ a.gcd (b.gcd c) :=
      Nat.dvd_gcd (hpair b c a h2) (Nat.dvd_refl _)
    rw [hg] at hdv; exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdv)
  · have hdv : a.gcd c ∣ a.gcd (b.gcd c) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a c) (Nat.dvd_gcd (by rw [Nat.gcd_comm]; exact hpair c a b (by rwa [add_comm c a])) (Nat.gcd_dvd_right a c))
    rw [hg] at hdv; exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdv)

private lemma inf_prim (k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      closesInThree (s₀ * (2 * k + 3)) (s₀ * (2 * k + 5)) (s₀ * (2 * k + 7)) ∧
      s₀ * (2 * k + 3) < s₀ * (2 * k + 5) ∧ s₀ * (2 * k + 5) < s₀ * (2 * k + 7) := by
  have hodd_cop : ∀ a d : ℕ, Odd a → d ∣ 4 → a.gcd (a + d) = 1 := by
    intro a d hodd hd4
    have hd_dvd : a.gcd (a + d) ∣ 4 := by
      have hsub : a.gcd (a + d) ∣ d := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.dvd_sub (Nat.gcd_dvd_right a (a + d)) (Nat.gcd_dvd_left a (a + d))
      exact hsub.trans hd4
    have hnot2 : ¬ 2 ∣ a := fun h2 => by obtain ⟨m, hm⟩ := hodd; omega
    have hle : a.gcd (a + d) ≤ 4 := Nat.le_of_dvd (by decide) hd_dvd
    have ha_pos : 0 < a := by obtain ⟨m, hm⟩ := hodd; omega
    have hpos : 0 < a.gcd (a + d) := Nat.gcd_pos_of_pos_left (a + d) ha_pos
    have hnot2g : ¬ 2 ∣ a.gcd (a + d) := fun h2g => hnot2 (h2g.trans (Nat.gcd_dvd_left a (a + d)))
    set g := a.gcd (a + d)
    have h1234 : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
    rcases h1234 with h | h | h | h
    · exact h
    · exact absurd (show 2 ∣ g by rw [h]) hnot2g
    · rw [h] at hd_dvd; norm_num at hd_dvd
    · exact absurd (show 2 ∣ g by rw [h]; decide) hnot2g
  have h12 : Nat.Coprime (2 * k + 3) (2 * k + 5) :=
    Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [show 2 * k + 5 = (2 * k + 3) + 2 by omega]
      exact hodd_cop _ 2 ⟨k + 1, by omega⟩ (by decide))
  have h23 : Nat.Coprime (2 * k + 5) (2 * k + 7) :=
    Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [show 2 * k + 7 = (2 * k + 5) + 2 by omega]
      exact hodd_cop _ 2 ⟨k + 2, by omega⟩ (by decide))
  have h13 : Nat.Coprime (2 * k + 3) (2 * k + 7) :=
    Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [show 2 * k + 7 = (2 * k + 3) + 4 by omega]
      exact hodd_cop _ 4 ⟨k + 1, by omega⟩ (dvd_refl 4))
  obtain ⟨s₀, hs0_lo, _, hs0⟩ := exists_scaling
    (by omega : 0 < 2 * k + 3) (by omega : 0 < 2 * k + 5) (by omega : 0 < 2 * k + 7)
    (by omega) (by omega) (by omega) h12 h23 h13
  exact ⟨s₀, hs0_lo, hs0 s₀ hs0_lo (Nat.ModEq.refl _),
    Nat.mul_lt_mul_of_pos_left (by omega) hs0_lo,
    Nat.mul_lt_mul_of_pos_left (by omega) hs0_lo⟩

end OMA.S_mo_513069_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_513069_c2.main := by
  refine ⟨?_, ?_, OMA.S_mo_513069_c2.Proof.inf_prim, ?_⟩
  · intro a b c ha hb hc hg hbc hca hab
    exact ⟨OMA.S_mo_513069_c2.Proof.scaling_imp_coprime ha hb hc hg hbc hca hab,
      fun ⟨h1, h2, h3⟩ => OMA.S_mo_513069_c2.Proof.exists_scaling ha hb hc hbc hca hab h1 h2 h3⟩
  · intro x y z hx hy hz hcl
    exact OMA.S_mo_513069_c2.Proof.closes_coprime hx hy hz hcl
  · intro a b h1 h2
    calc a = OMA.S_mo_513069_c2.advance a b := h1.symm
      _ = OMA.S_mo_513069_c2.advance b a := by
          unfold OMA.S_mo_513069_c2.advance; rw [mul_comm, add_comm]
      _ = b := h2
