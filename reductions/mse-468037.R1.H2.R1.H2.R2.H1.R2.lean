import OMAReductions.R_mse_468037_R1_H2_R1_H2_R2
import Mathlib

/-!
# Local valuations for the Euler prime 101

Reduction of mse-468037.R1.H2.R1.H2.R2.H1 by @kumagi.
We use the parent's repunit and square-part lemmas and its method of
certifying abundant divisors via multiplicativity. If 3 divides k+1,
the length-six sum forces 7, 13 and 37 simultaneously, an impossibility.
The 3 and 17 balances see only the appropriate residue classes among the
prime powers of the square part, by lifting the exponent. Each positive
contribution yields two distinct primes in that residue class. At 101
we have the same mechanism when five does not divide the divisor count
of the square part. The two resulting exclusions remain open.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R2
open ArithmeticFunction Finset
open OMA.R_mse_468037_R1_H2_R1_H2_R2


/-- A component length in the square part is divisible by five. -/
def H1 : Prop := ∀ k m : ℕ, k % 4 = 1 → Nat.Coprime 101 m →
    Odd (101^k * m^2) → 51 ∣ m → (9 ∣ m ∨ 13 ∣ m) →
    (289 ∣ m ∨ 307 ∣ m) → (¬ 5 ∣ m) →
    (¬ 3 ∣ k+1) → (¬ 5 ∣ k+1) → (17 ∣ k+1 → 239 ∣ m) →
    (∀ p : ℕ, p=3 ∨ p=17 → p^(2*m.factorization p-1) ∣ (101^k*m^2).divisors.card) →
    (∀ p : ℕ, p=3 ∨ p=17 → ¬ p ∣ k+1 →
      ∃ x ∈ m.primeFactors, p ∣ x-1 ∧ p ∣ 2*m.factorization x+1 ∧ x^(p-1) ∣ m^2 ∧
        ∃ r ∈ m.primeFactors, r ≠ x ∧ p ∣ r-1 ∧ r ∣ ∑ i ∈ range p, x^i) →
    5 ∣ (m^2).divisors.card →
    (∃ x ∈ m.primeFactors, 5 ∣ 2*m.factorization x+1 ∧ ¬ 5 ∣ x-1) →
    ¬ Nat.Perfect (101^k*m^2)

/-- Without such a component length, the full Euler power divides the divisor count. -/
def H2 : Prop := ∀ k m : ℕ, k % 4 = 1 → Nat.Coprime 101 m →
    Odd (101^k * m^2) → 51 ∣ m → (9 ∣ m ∨ 13 ∣ m) →
    (289 ∣ m ∨ 307 ∣ m) → (¬ 5 ∣ m) →
    (¬ 3 ∣ k+1) → (¬ 5 ∣ k+1) → (17 ∣ k+1 → 239 ∣ m) →
    (∀ p : ℕ, p=3 ∨ p=17 → p^(2*m.factorization p-1) ∣ (101^k*m^2).divisors.card) →
    (∀ p : ℕ, p=3 ∨ p=17 → ¬ p ∣ k+1 →
      ∃ x ∈ m.primeFactors, p ∣ x-1 ∧ p ∣ 2*m.factorization x+1 ∧ x^(p-1) ∣ m^2 ∧
        ∃ r ∈ m.primeFactors, r ≠ x ∧ p ∣ r-1 ∧ r ∣ ∑ i ∈ range p, x^i) →
    (¬ 5 ∣ (m^2).divisors.card) → 101^k ∣ (m^2).divisors.card →
    (∃ x ∈ m.primeFactors, 101 ∣ x-1 ∧ 101 ∣ 2*m.factorization x+1 ∧ x^100 ∣ m^2 ∧
      ∃ r ∈ m.primeFactors, r ≠ x ∧ 101 ∣ r-1 ∧ r ∣ ∑ i ∈ range 101, x^i) →
    ¬ Nat.Perfect (101^k*m^2)

theorem vp_mul {a b : ℕ} (p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb];rfl

theorem vp_pos {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    0 < a.factorization p ↔ p ∣ a := by
  rw [Nat.pos_iff_ne_zero,Ne,Nat.factorization_eq_zero_iff]
  simp [hp,ha]

theorem sig_pos {x : ℕ} (hx : x.Prime) (a : ℕ) : 0 < sigma 1 (x^a) := by
  rw [sigma_one_apply_prime_pow hx]
  exact geom_sum_pos (Nat.zero_le _) (by omega)

theorem diff {x a : ℕ} (hx : x.Prime) : x^(a+1)-1 = sigma 1 (x^a) * (x-1) := by
  rw [sigma_one_apply_prime_pow hx]
  have h := geom_sum_mul_add (x-1) (a+1)
  rw [Nat.sub_add_cancel hx.one_lt.le] at h
  omega

theorem local_vp {p x a : ℕ} (hp : p.Prime) (ho : Odd p) (hx : x.Prime)
    (hc : Nat.Coprime (p-1) (a+1)) :
    (sigma 1 (x^a)).factorization p =
      if p ∣ x-1 then (a+1).factorization p else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs := hx.one_lt
  split
  next hd =>
    have hn : ¬ p ∣ x := by
      intro h
      have hv := Nat.dvd_sub h hd
      rw [Nat.sub_sub_self hs.le] at hv
      exact hp.not_dvd_one hv
    have hl := padicValNat.pow_sub_pow ho hs hd hn (show a+1 ≠ 0 by omega)
    simp only [← Nat.factorization_def _ hp,one_pow,diff hx] at hl
    rw [vp_mul p (sig_pos hx a).ne' (by omega)] at hl
    omega
  next hd =>
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hm
    have h : p ∣ x^(a+1)-1 := by rw [diff hx];exact hm.trans (dvd_mul_right _ _)
    have h1 : 1 ≤ x^(a+1) := Nat.one_le_pow _ _ hx.pos
    have he : (x : ZMod p)^(a+1) = 1 := by
      have hh := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub h1,Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hh
      exact hh
    have hn : (x : ZMod p) ≠ 0 := by intro h0;simp [h0] at he
    have hh := pow_gcd_eq_one.mpr ⟨ZMod.pow_card_sub_one_eq_one hn,he⟩
    rw [hc.gcd_eq_one,pow_one] at hh
    apply hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hs.le,Nat.cast_one,hh,sub_self]

theorem special_vp {p k : ℕ} (hk : k % 4 = 1) (h : p = 3 ∨ p = 17) :
    (sigma 1 (101^k)).factorization p = 1+(k+1).factorization p := by
  have hp : p.Prime := by rcases h with rfl|rfl <;> decide
  have ho : Odd p := by rcases h with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ : ∃ t, k+1=2*t := ⟨(k+1)/2,by omega⟩
  have hd : p ∣ (101:ℕ)^2-1 := by rcases h with rfl|rfl <;> decide
  have hn : ¬ p ∣ (101:ℕ)^2 := by rcases h with rfl|rfl <;> decide
  have hl := padicValNat.pow_sub_pow ho (show 1 < (101:ℕ)^2 by decide) hd hn
    (show t ≠ 0 by omega)
  have h101 : Nat.Prime 101 := by decide
  simp only [← Nat.factorization_def _ hp,one_pow,← pow_mul,← ht,diff (a:=k) h101] at hl
  rw [vp_mul p (sig_pos h101 k).ne' (by decide)] at hl
  have v0 : (101-1:ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rcases h with rfl|rfl <;> decide)
  have v1 : ((101:ℕ)^2-1).factorization p = 1 := by
    have hdiv : (101:ℕ)^2-1 = p * (10200/p) := by rcases h with rfl|rfl <;> decide
    rw [hdiv,vp_mul p hp.ne_zero (by rcases h with rfl|rfl <;> decide),hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 10200/p by rcases h with rfl|rfl <;> decide)]
  have h2 : (k+1).factorization p = t.factorization p := by
    rw [ht,vp_mul p (by decide) (by omega),
      Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 2 by rcases h with rfl|rfl <;> decide),zero_add]
  omega

theorem perfect_eq {k m : ℕ} (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) :
    sigma 1 (101^k) * sigma 1 (m^2) = 2 * (101^k*m^2) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left k).pow_right 2),sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

theorem sq_prod {m : ℕ} (hm : m ≠ 0) :
    sigma 1 (m^2) = ∏ x ∈ m.primeFactors, sigma 1 (x^(2*m.factorization x)) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm)]
  change (∏ x ∈ (m^2).primeFactors, sigma 1 (x^((m^2).factorization x))) = _
  rw [Nat.primeFactors_pow m (by decide)]
  simp [Nat.factorization_pow]

theorem tau_prod {m : ℕ} (hm : m ≠ 0) :
    (m^2).divisors.card = ∏ x ∈ m.primeFactors, (2*m.factorization x+1) := by
  rw [Nat.card_divisors (pow_ne_zero 2 hm),Nat.primeFactors_pow m (by decide)]
  simp [Nat.factorization_pow]

theorem sigma_sq_vp {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (ho : Odd p)
    (cop : ∀ x ∈ m.primeFactors, Nat.Coprime (p-1) (2*m.factorization x+1)) :
    (sigma 1 (m^2)).factorization p =
      ∑ x ∈ m.primeFactors, if p ∣ x-1 then (2*m.factorization x+1).factorization p else 0 := by
  rw [sq_prod hm,Nat.factorization_prod_apply]
  · exact sum_congr rfl fun x hx => local_vp hp ho (Nat.prime_of_mem_primeFactors hx) (cop x hx)
  · exact fun x hx => (sig_pos (Nat.prime_of_mem_primeFactors hx) _).ne'

theorem compare_vp {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (ho : Odd p)
    (cop : ∀ x ∈ m.primeFactors, Nat.Coprime (p-1) (2*m.factorization x+1)) :
    (sigma 1 (m^2)).factorization p ≤ (m^2).divisors.card.factorization p := by
  rw [sigma_sq_vp hm hp ho cop,tau_prod hm,Nat.factorization_prod_apply (by intros;omega)]
  apply sum_le_sum
  intro x _
  split <;> simp

theorem balance {k m p : ℕ} (hk : k%4 = 1) (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) (hp : p=3 ∨ p=17) :
    2*m.factorization p = 1+(k+1).factorization p +
      ∑ x ∈ m.primeFactors, if p ∣ x-1 then (2*m.factorization x+1).factorization p else 0 := by
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  have ho : Odd p := by rcases hp with rfl|rfl <;> decide
  have cop (x) (_ : x ∈ m.primeFactors) : Nat.Coprime (p-1) (2*m.factorization x+1) := by
    have hh := Nat.coprime_two_left.mpr (show Odd (2*m.factorization x+1) from ⟨_,rfl⟩)
    rcases hp with rfl|rfl
    · exact hh
    · exact hh.pow_left 4
  have eq := congrArg (fun z : ℕ => z.factorization p) (perfect_eq hc h)
  have h0 : sigma 1 (m^2) ≠ 0 := by
    intro hz
    have he := perfect_eq hc h
    rw [hz,mul_zero] at he
    exact (by positivity : (0:ℕ) < 2*(101^k*m^2)).ne he
  rw [vp_mul p (sig_pos (by decide : Nat.Prime 101) k).ne' h0,special_vp hk hp,
    sigma_sq_vp hm hp' ho cop,vp_mul p (by decide) h.2.ne',
    Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 2 by rcases hp with rfl|rfl <;> decide),
    vp_mul p (by positivity) (by positivity),Nat.factorization_pow,Nat.factorization_pow] at eq
  have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 101 by rcases hp with rfl|rfl <;> decide)
  simpa [hz] using eq.symm

theorem forced {p k m d : ℕ} (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) (hd : d ∣ k+1) (hp : p.Prime)
    (h1 : p ≠ 101) (h2 : p ≠ 2) (hv : p ∣ ∑ i ∈ range d, (101:ℕ)^i) : p ∣ m := by
  apply squarePartPrime hp h1 h2 (k:=k)
  rw [← perfect_eq hc h,sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
  exact (hv.trans (repunit_dvd hd)).trans (dvd_mul_right _ _)

theorem forbidden : Nat.Abundant (101^1 * (3*(7*(13*(17*37))))^2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply, show (101^1 * (3*(7*(13*(17*37))))^2 : ℕ) =
    (101^1 * (3^2 * (7^2 * (13^2 * (17^2*37^2))))) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (101^1) (3^2 * (7^2 * (13^2 * (17^2*37^2))))),
      isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^2) (7^2 * (13^2 * (17^2*37^2)))),
      isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (7^2) (13^2 * (17^2*37^2))),
      isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (13^2) (17^2*37^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (17^2) (37^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 101),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
  decide

theorem avoid_three {k m : ℕ} (hk : k%4 = 1) (hc : Nat.Coprime 101 m)
    (h51 : 51 ∣ m) (h : Nat.Perfect (101^k*m^2)) : ¬ 3 ∣ k+1 := by
  intro hh
  have h6 : 6 ∣ k+1 := by omega
  have h7 : 7 ∣ m := forced hc h h6 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∣ m := forced hc h h6 (by decide) (by decide) (by decide) (by decide)
  have h37 : 37 ∣ m := forced hc h h6 (by decide) (by decide) (by decide) (by decide)
  have d : 3*(7*(13*(17*37))) ∣ m := by
    have d' := (by decide : Nat.Coprime 51 (7*(13*37))).mul_dvd_of_dvd_of_dvd h51
      ((by decide : Nat.Coprime 7 (13*37)).mul_dvd_of_dvd_of_dvd h7
        ((by decide : Nat.Coprime 13 37).mul_dvd_of_dvd_of_dvd h13 h37))
    exact d'
  have ha := forbidden.of_dvd (Nat.mul_dvd_mul (pow_dvd_pow 101 (show 1 ≤ k by omega))
    (pow_dvd_pow_of_dvd d 2)) h.2.ne'
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.2.ne).mp h).1 ha

theorem avoid_five {k m : ℕ} (hc : Nat.Coprime 101 m) (h5 : ¬5 ∣ m)
    (h : Nat.Perfect (101^k*m^2)) : ¬ 5 ∣ k+1 := by
  intro hlen
  exact h5 (forced hc h hlen (by decide) (by decide) (by decide) (by decide))

theorem long_euler {k m : ℕ} (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) (hlen : 17 ∣ k+1) : 239 ∣ m := by
  exact forced hc h hlen (by norm_num) (by decide) (by decide)
    (by rw [Nat.geomSum_eq (by decide : 2 ≤ 101)];decide)

theorem contributor {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (h : 0 < ∑ x ∈ m.primeFactors, if p ∣ x-1 then (2*m.factorization x+1).factorization p else 0) :
    ∃ x ∈ m.primeFactors, p ∣ x-1 ∧ p ∣ 2*m.factorization x+1 ∧
        x^(p-1) ∣ m^2 := by
  obtain ⟨x,hx,hx'⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  split at hx'
  next he =>
    have hd := (vp_pos hp (by omega : 2*m.factorization x+1 ≠ 0)).mp hx'
    refine ⟨x,hx,he,hd,?_⟩
    rw [(Nat.prime_of_mem_primeFactors hx).pow_dvd_iff_le_factorization (pow_ne_zero 2 hm)]
    have hh := Nat.le_of_dvd (by omega : 0 < 2*m.factorization x+1) hd
    simpa [Nat.factorization_pow] using (show p-1 ≤ 2*m.factorization x by omega)
  next => omega

theorem income {k m : ℕ} (hc : Nat.Coprime 101 m) (h : Nat.Perfect (101^k*m^2)) :
    (sigma 1 (m^2)).factorization 101 = k := by
  have p : Nat.Prime 101 := by decide
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  have hz : sigma 1 (m^2) ≠ 0 := by
    intro he
    have he' := perfect_eq hc h
    rw [he,mul_zero] at he'
    exact (by positivity : (0:ℕ) < 2*(101^k*m^2)).ne he'
  have hu : Nat.Coprime 101 (sigma 1 (101^k)) := by
    rw [sigma_one_apply_prime_pow p,geom_sum_succ]
    simp
  have eq := congrArg (fun z : ℕ => z.factorization 101) (perfect_eq hc h)
  rw [vp_mul 101 (sig_pos p k).ne' hz,Nat.factorization_eq_zero_of_not_dvd
    (p.coprime_iff_not_dvd.mp hu),vp_mul 101 (by decide) h.2.ne',
    Nat.factorization_eq_zero_of_not_dvd (show ¬101 ∣ 2 by decide),
    vp_mul 101 (by positivity) (by positivity),
    Nat.factorization_pow_self p,Nat.factorization_eq_zero_of_not_dvd
      (p.coprime_iff_not_dvd.mp (hc.pow_right 2))] at eq
  omega


theorem other_factor {p x : ℕ} (hp : p.Prime) (ho : Odd p) (hx : x.Prime)
    (hc : p ∣ x-1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ x ∧ p ∣ r-1 ∧ r ∣ ∑ i ∈ range p, x^i := by
  have ht := hp.two_le
  have eq : p-1+1=p := by omega
  have cop : Nat.Coprime (p-1) (p-1+1) := by simp
  have hv := local_vp hp ho hx cop
  rw [eq,if_pos hc,hp.factorization_self,sigma_one_apply_prime_pow hx,eq] at hv
  let S := ∑ i ∈ range p, x^i
  have hlarge : p < S := by
    calc p = ∑ _i ∈ range p, (1:ℕ) := by simp
         _ < _ := by
           apply sum_lt_sum
           · intro i _; exact Nat.one_le_pow _ _ hx.pos
           · exact ⟨1,mem_range.mpr hp.one_lt,by simpa using hx.one_lt⟩
  have hd : p ∣ S := (vp_pos hp (by omega : S ≠ 0)).mp (by rw [show S.factorization p = 1 from hv];decide)
  obtain ⟨b,hb⟩ := hd
  have hb1 : 1 < b := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have ne : r ≠ p := by
    intro he
    subst r
    have h : S.factorization p = 1 := hv
    rw [hb,vp_mul p hp.ne_zero (by omega),hp.factorization_self] at h
    have hh := (vp_pos hp (by omega : b ≠ 0)).mpr hd
    omega
  have hs : r ∣ S := hd.trans (hb.symm ▸ dvd_mul_left b p)
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hs
  unfold S at hz
  rw [Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have hh := geom_sum_mul (x : ZMod r) p
  rw [hz,zero_mul] at hh
  have he := sub_eq_zero.mp hh.symm
  have hn : (x : ZMod r) ≠ 0 := by intro h0;simp [h0,hp.ne_zero] at he
  have horder : orderOf (x : ZMod r) = p := by
    apply ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he)).resolve_left
    intro h
    have h1 := orderOf_eq_one_iff.mp h
    have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp (by simpa [h1] using hz)
    exact ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)
  have hrx : r ≠ x := by intro h;exact hn ((ZMod.natCast_eq_zero_iff _ r).mpr (h ▸ dvd_refl _))
  exact ⟨r,hr,hrx,horder ▸ ZMod.orderOf_dvd_card_sub_one hn,hs⟩

theorem chain {p k m : ℕ} (hp : p.Prime) (ho : Odd p) (h100 : ¬p ∣ 100)
    (hc : Nat.Coprime 101 m) (h : Nat.Perfect (101^k*m^2))
    (hs : 0 < ∑ x ∈ m.primeFactors, if p ∣ x-1 then (2*m.factorization x+1).factorization p else 0) :
    ∃ x ∈ m.primeFactors, p ∣ x-1 ∧ p ∣ 2*m.factorization x+1 ∧ x^(p-1) ∣ m^2 ∧
      ∃ r ∈ m.primeFactors, r ≠ x ∧ p ∣ r-1 ∧ r ∣ ∑ i ∈ range p, x^i := by
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  obtain ⟨x,hx,h1,h2,h3⟩ := contributor hm hp hs
  have xp := Nat.prime_of_mem_primeFactors hx
  obtain ⟨r,hr,hrx,hd,hs'⟩ := other_factor hp ho xp h1
  have hN : r ∣ 2*(101^k*m^2) := by
    rw [← perfect_eq hc h,sq_prod hm]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (dvd_prod_of_mem (fun x => sigma 1 (x^(2*m.factorization x))) hx)
    rw [sigma_one_apply_prime_pow xp]
    exact hs'.trans (repunit_dvd h2)
  have d := squarePartPrime hr (by intro he;subst r;exact h100 hd)
    (by intro he;subst r;exact hp.not_dvd_one hd) hN
  exact ⟨x,hx,h1,h2,h3,r,Nat.mem_primeFactors.mpr ⟨hr,d,hm⟩,hrx,hd,hs'⟩

theorem exceptional {k m : ℕ} (hk : k%4 = 1) (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) (ht : ¬5 ∣ (m^2).divisors.card) :
    101^k ∣ (m^2).divisors.card ∧
    ∃ x ∈ m.primeFactors, 101 ∣ x-1 ∧ 101 ∣ 2*m.factorization x+1 ∧ x^100 ∣ m^2 ∧
      ∃ r ∈ m.primeFactors, r ≠ x ∧ 101 ∣ r-1 ∧ r ∣ ∑ i ∈ range 101, x^i := by
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  have hp : Nat.Prime 101 := by decide
  have ho : Odd 101 := by decide
  have cop (x) (hx : x ∈ m.primeFactors) :
      Nat.Coprime (101-1) (2*m.factorization x+1) := by
    have hd : ¬5 ∣ 2*m.factorization x+1 := by
      intro he
      apply ht
      rw [tau_prod hm]
      exact he.trans (dvd_prod_of_mem (fun p => 2*m.factorization p+1) hx)
    have hh := Nat.coprime_two_left.mpr (show Odd (2*m.factorization x+1) from ⟨_,rfl⟩)
    have hh' := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hd
    exact (hh.pow_left 2).mul_left (hh'.pow_left 2)
  constructor
  · have ht0 : (m^2).divisors.card ≠ 0 := by intro he;exact ht (he.symm ▸ dvd_zero _)
    rw [hp.pow_dvd_iff_le_factorization ht0,← income hc h]
    exact compare_vp hm hp ho cop
  · apply chain hp ho (by decide) hc h
    rw [← sigma_sq_vp hm hp ho cop,income hc h]
    omega

theorem tau_balance {k m p : ℕ} (hk : k%4 = 1) (hc : Nat.Coprime 101 m)
    (h : Nat.Perfect (101^k*m^2)) (hp : p=3 ∨ p=17) :
    p^(2*m.factorization p-1) ∣ (101^k*m^2).divisors.card := by
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  have he : (101^k*m^2).divisors.card = (k+1)*(m^2).divisors.card := by
    rw [← sigma_zero_apply,isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left k).pow_right 2),
      sigma_zero_apply_prime_pow (by decide : Nat.Prime 101),sigma_zero_apply]
  have ht : (m^2).divisors.card ≠ 0 := by
    rw [tau_prod hm];exact prod_ne_zero_iff.mpr (by intros;omega)
  have hl : (∑ x ∈ m.primeFactors, if p ∣ x-1 then (2*m.factorization x+1).factorization p else 0)
      ≤ (m^2).divisors.card.factorization p := by
    rw [tau_prod hm,Nat.factorization_prod_apply (by intros;omega)]
    apply sum_le_sum
    intro x _
    split <;> simp
  rw [he,hp'.pow_dvd_iff_le_factorization (by positivity),vp_mul p (by omega) ht]
  have := balance hk hc h hp
  omega

theorem ordinary {k m : ℕ} (hc : Nat.Coprime 101 m) (h5 : ¬ 5 ∣ m)
    (h : Nat.Perfect (101^k*m^2)) (ht : 5 ∣ (m^2).divisors.card) :
    ∃ x ∈ m.primeFactors, 5 ∣ 2*m.factorization x+1 ∧ ¬ 5 ∣ x-1 := by
  have hm : m ≠ 0 := by intro hz;have := h.2;simp [hz] at this
  have hp : Nat.Prime 5 := by decide
  have hpos : 0 < (m^2).divisors.card.factorization 5 :=
    (vp_pos hp (by rw [tau_prod hm];exact prod_ne_zero_iff.mpr (by intros;omega))).mpr ht
  rw [tau_prod hm,Nat.factorization_prod_apply (by intros;omega)] at hpos
  obtain ⟨x,hx,hval⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hpos
  refine ⟨x,hx,(vp_pos hp (by omega : 2*m.factorization x+1 ≠ 0)).mp hval,?_⟩
  intro hd
  have xp := Nat.prime_of_mem_primeFactors hx
  have cop := Nat.coprime_two_left.mpr (show Odd (2*m.factorization x+1) from ⟨_,rfl⟩)
  have hv := local_vp hp (by decide) xp (a:=2*m.factorization x) (cop.pow_left 2)
  rw [if_pos hd] at hv
  apply h5
  apply squarePartPrime hp (by decide) (by decide) (k:=k)
  rw [← perfect_eq hc h,sq_prod hm]
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (dvd_prod_of_mem (fun x => sigma 1 (x^(2*m.factorization x))) hx)
  exact (vp_pos hp (sig_pos xp _).ne').mp (hv.symm ▸ hval)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 k m hk hc ho h51 ha hb h5 h
  have a := avoid_three hk hc h51 h
  have b := avoid_five hc h5 h
  have c := long_euler hc h
  have d := fun (p : ℕ) (hp : p=3 ∨ p=17) => tau_balance hk hc h hp
  have e (p : ℕ) (hp : p=3 ∨ p=17) (hn : ¬ p ∣ k+1) :
      ∃ x ∈ m.primeFactors, p ∣ x-1 ∧ p ∣ 2*m.factorization x+1 ∧ x^(p-1) ∣ m^2 ∧
        ∃ r ∈ m.primeFactors, r ≠ x ∧ p ∣ r-1 ∧ r ∣ ∑ i ∈ range p, x^i := by
    apply chain (by rcases hp with rfl|rfl <;> decide)
      (by rcases hp with rfl|rfl <;> decide) (by rcases hp with rfl|rfl <;> decide) hc h
    have he := balance hk hc h hp
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at he
    omega
  by_cases ht : 5 ∣ (m^2).divisors.card
  · exact h1 k m hk hc ho h51 ha hb h5 a b c d e ht (ordinary hc h5 h ht) h
  · obtain ⟨hd,hx⟩ := exceptional hk hc h ht
    exact h2 k m hk hc ho h51 ha hb h5 a b c d e ht hd hx h

end OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R2
