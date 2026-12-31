import OMAReductions.R_oeis_a262536_c2_R1

-- Credit: @JoakimMunkhammar
-- Source: Zhi-Wei Sun, OEIS A262536, part (i); step of PR #415102.
namespace OMA.R_oeis_a262536_c2_R1_H1_R1

/-- In the negative-error case, test finitely many factor pairs per smaller base,
with both summand bases divisible by 20 and the upper base 1 modulo 64. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → 20 ∣ x → ∀ p ∈ (x^4+1).divisorsAntidiagonal,
    let y := ((p.2-p.1)/2).sqrt
    let z := ((p.2+p.1)/2).sqrt
    x ≤ y → 4*(z-y)<y → 20 ∣ y → z%64=1 →
    ¬ (p.2 = p.1 + 2*y^2 ∧ p.2+p.1=2*z^2)

/-- The two positive errors give independent finite factor-pair tests per base. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∀ e ∈ ({1,2} : Finset ℕ), ∀ p ∈ (x^4-e).divisorsAntidiagonal,
    let y := ((p.2-p.1)/2).sqrt
    let z := ((p.2+p.1)/2).sqrt
    x ≤ y → 4*(z-y)<y → ¬ (p.2 = p.1 + 2*y^2 ∧ p.2+p.1=2*z^2)

/-- Every prime divisor of an even fourth power plus one is 1 modulo 8. -/
theorem prime_residue {x p : ℕ} (he : x % 2 = 0)
    (hp : p.Prime) (hd : p ∣ x^4+1) : p % 8 = 1 := by
  have hp2 := hp.two_le
  have pbig : 2 < p := by
    by_contra! h
    obtain rfl : p = 2 := by omega
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.pow_mod, he] at hm
    norm_num at hm
  let : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p)^4 + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x^4+1) p).mpr hd
  have h4 : (x : ZMod p)^4 = -1 := by linear_combination hz
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro ht
    have htwo : (2 : ZMod p) = 0 := by linear_combination -ht
    have hpd := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    have := Nat.le_of_dvd (by decide : 0 < 2) hpd
    omega
  have h8 : (x : ZMod p)^8 = 1 := by
    calc
      _ = ((x : ZMod p)^4)^2 := by ring
      _ = 1 := by rw [h4]; norm_num
  have hdiv := orderOf_dvd_of_pow_eq_one h8
  have hnot : ¬orderOf (x : ZMod p) ∣ 4 := by
    intro h
    exact hn (h4.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hord : orderOf (x : ZMod p) = 8 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hdiv
    generalize orderOf (x : ZMod p) = t at *
    interval_cases t <;> norm_num at *
  have hx : (x : ZMod p) ≠ 0 := by intro h; rw [h] at h8; norm_num at h8
  have hm := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at hm
  omega

private theorem divisor_residue {x : ℕ} (he : x % 2 = 0) (a : ℕ)
    (ha : a ∣ x^4+1) : a % 8 = 1 := by
  induction a using induction_on_primes with
  | zero => simp at ha
  | one => decide
  | prime_mul p a hp ih =>
    have h₁ := prime_residue he hp ((dvd_mul_right p a).trans ha)
    have h₂ := ih ((dvd_mul_left a p).trans ha)
    rw [Nat.mul_mod, h₁, h₂]

private theorem fourth_mod_five (x : ℕ) :
    (x^4 % 5 = 0 ∧ x % 5 = 0) ∨ x^4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 5)
  generalize x % 5 = r at *
  interval_cases r <;> decide

private theorem fourth_mod_sixteen (x : ℕ) :
    (x^4 % 16 = 0 ∧ x % 2 = 0) ∨ x^4 % 16 = 1 := by
  have eq2 : x % 2 = (x % 16) % 2 := by omega
  rw [eq2, Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 16)
  generalize x % 16 = r at *
  interval_cases r <;> decide

set_option maxRecDepth 4096 in
private theorem factor_restrictions {x y z : ℕ} (hyz : y < z)
    (h : x^4 + y^4 + 1 = z^4) : 20 ∣ x ∧ 20 ∣ y ∧ z % 64 = 1 := by
  have mod5 (a b c : ℕ) (h : a^4+b^4+1=c^4) : a % 5 = 0 := by
    rcases fourth_mod_five a with h₁ | h₁
    · exact h₁.2
    rcases fourth_mod_five b with h₂ | h₂ <;> rcases fourth_mod_five c with h₃ | h₃ <;> omega
  have modeven (a b c : ℕ) (h : a^4+b^4+1=c^4) : a % 2 = 0 := by
    rcases fourth_mod_sixteen a with h₁ | h₁
    · exact h₁.2
    rcases fourth_mod_sixteen b with h₂ | h₂ <;> rcases fourth_mod_sixteen c with h₃ | h₃ <;> omega
  have swapped : y^4+x^4+1=z^4 := by omega
  have fx := mod5 _ _ _ h
  have fy := mod5 _ _ _ swapped
  have ex := modeven _ _ _ h
  have ey := modeven _ _ _ swapped
  have sieve (a b : ℕ) (hb : b ≤ z) (he : a % 2 = 0) (hh : a^4+b^4+1=z^4) :
      (z-b) % 8 = 1 ∧ (z+b) % 8 = 1 := by
    have e : (z-b)*(z+b)*(z^2+b^2)=a^4+1 := by
      zify [hb] at hh ⊢
      linarith only [hh]
    have hminus : z-b ∣ a^4+1 := by rw [← e, mul_assoc]; exact dvd_mul_right .. 
    have hplus : z+b ∣ a^4+1 := by rw [← e]; exact (dvd_mul_left (z+b) (z-b)).trans (dvd_mul_right ..)
    exact ⟨divisor_residue he _ hminus, divisor_residue he _ hplus⟩
  have hxz : x ≤ z := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left (Nat.le_of_lt hh) 4
    omega
  have sy := sieve x y hyz.le ex h
  have sx := sieve y x hxz ey swapped
  have hx4 : 4 ∣ x := by omega
  have hy4 : 4 ∣ y := by omega
  have hz8 : z % 8 = 1 ∨ z % 8 = 5 := by omega
  obtain ⟨u, hu⟩ := hx4
  obtain ⟨v, hv⟩ := hy4
  have hzmod : z^4 % 256 = 1 := by
    rw [← h, hu, hv]
    have h₀ : (4*u)^4+(4*v)^4+1=256*(u^4+v^4)+1 := by ring
    rw [h₀]; omega
  have hz64 : z % 64 = 1 := by
    have hz4 : z % 4 = 1 := by omega
    -- z^4-1 = (z-1)(z+1)(z^2+1); the final two factors
    -- each contribute exactly one factor of 2 when z is 1 modulo 4.
    have hs : ∀ t : Fin 256, t.val % 4 = 1 → t.val^4 % 256 = 1 → t.val % 64 = 1 := by decide
    have he : z % 64 = (z%256)%64 := by omega
    rw [he]
    apply hs ⟨z%256, Nat.mod_lt _ (by decide)⟩
    · change z%256%4 = 1; omega
    · simpa only [Nat.pow_mod z 4 256] using hzmod
  exact ⟨by omega, by omega, hz64⟩

private theorem make_pair {N y z : ℕ} (hyz : y < z) (hN : N + y^4 = z^4) :
    let a := z^2-y^2
    let b := z^2+y^2
    (a,b) ∈ N.divisorsAntidiagonal ∧ ((b-a)/2).sqrt = y ∧
      ((b+a)/2).sqrt = z ∧ b=a+2*y^2 ∧ b+a=2*z^2 := by
  dsimp only
  have hsq := Nat.pow_le_pow_left (Nat.le_of_lt hyz) 2
  have h4 := Nat.pow_lt_pow_left hyz (by decide : 4 ≠ 0)
  have hpos : N ≠ 0 := by omega
  have hm : (z^2-y^2)*(z^2+y^2)=N := by
    zify [hsq] at hN ⊢
    linarith only [hN]
  have h₁ : z^2+y^2 - (z^2-y^2) = 2*y^2 := by omega
  have h₂ : z^2+y^2 + (z^2-y^2) = 2*z^2 := by omega
  refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hm,hpos⟩, ?_, ?_, by omega, h₂⟩
  · rw [h₁]; simp [Nat.sqrt_eq']
  · rw [h₂]; simp [Nat.sqrt_eq']

theorem main : H1 → H2 → OMA.R_oeis_a262536_c2_R1.H1 := by
  intro neg pos x y z hx hxy hyz hgap hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have positive (e : ℕ) (he : e ∈ ({1,2} : Finset ℕ))
      (h : (x : ℤ)^4+y^4-z^4=(e : ℤ)) : False := by
    have hxe : e ≤ x^4 := by
      have hh := Nat.pow_le_pow_left hx 4
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      norm_num at hh
      omega
    have hn : (x^4-e)+y^4 = z^4 := by zify [hxe]; linarith only [h]
    obtain ⟨mem,sy,sz,e₁,e₂⟩ := make_pair hyz hn
    have no := pos x hx e he _ mem
    dsimp only at no sy sz
    rw [sy, sz] at no
    exact no hxy hgap ⟨e₁,e₂⟩
  rcases hm with he | he | he
  · have hh : x^4+y^4+1=z^4 := by zify; linarith only [he]
    obtain ⟨hx20,hy20,hz64⟩ := factor_restrictions hyz hh
    have hn : (x^4+1)+y^4=z^4 := by omega
    obtain ⟨mem,sy,sz,e₁,e₂⟩ := make_pair hyz hn
    have no := neg x hx hx20 _ mem
    dsimp only at no sy sz
    rw [sy, sz] at no
    exact no hxy hgap hy20 hz64 ⟨e₁,e₂⟩
  · exact positive 1 (by decide) (by simpa using he)
  · exact positive 2 (by decide) (by simpa using he)

end OMA.R_oeis_a262536_c2_R1_H1_R1
