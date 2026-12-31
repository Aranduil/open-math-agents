import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1
import Mathlib
-- Credit: @Zenzumai (Daniel Leivas, Codex)
-- Reuse the balance obstructions and Lucas certificates by @adammcarter.
-- The prime-divisor route follows @bdolan02, R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.
-- Restricting the sieve to prime divisors congruent to 1 modulo 6 leaves
-- 28 cases through 303. All are already covered by the sieve through 283.
-- No global bound on the number of Mersenne primes is used.
namespace ZenzumaiFive

-- Source: @adammcarter, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_4885168129 : Nat.Prime 4885168129 := by
  refine lucas_primality 4885168129 (23 : ZMod 4885168129) ?_ (fun q hq hd => ?_)
  · rw [show 4885168129 - 1 = 4885168128 from by norm_num]
    reduce_mod_char
  · have e : 4885168129 - 1 = [2 ^ 14, 3 ^ 1, 19 ^ 1, 5231 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4885168129 - 1) / 2 = 2442584064 from by norm_num]
      have h2 : (23 : ZMod 4885168129) ^ 2442584064 = ((4885168128 : ℕ) : ZMod 4885168129) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4885168129 - 1) / 3 = 1628389376 from by norm_num]
      have h2 : (23 : ZMod 4885168129) ^ 1628389376 = ((4608475808 : ℕ) : ZMod 4885168129) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4885168129 - 1) / 19 = 257114112 from by norm_num]
      have h2 : (23 : ZMod 4885168129) ^ 257114112 = ((244140625 : ℕ) : ZMod 4885168129) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4885168129 - 1) / 5231 = 933888 from by norm_num]
      have h2 : (23 : ZMod 4885168129) ^ 933888 = ((896496351 : ℕ) : ZMod 4885168129) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem kill5_e7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 7 ∣ 1 + 5 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g29 : 29 ∈ P := S7 29 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 29 ∣ 1 + 5 ^ 7).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 7).trans hd) 29 g29 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem kill5_e13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 13 ∣ 1 + 5 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5227 : 5227 ∈ P := S7 5227 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 5227 ∣ 1 + 5 ^ 13).trans hd)
  have g1307 : 1307 ∈ P := S1 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) 5227 g5227 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 13).trans hd) 1307 g1307 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem kill5_e19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 19 ∣ 1 + 5 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g761 : 761 ∈ P := S7 761 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 761 ∣ 1 + 5 ^ 19).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 19).trans hd) 761 g761 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem kill5_e31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 31 ∣ 1 + 5 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1303 : 1303 ∈ P := S7 1303 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1303 ∣ 1 + 5 ^ 31).trans hd)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 31).trans hd) 41 g41 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem kill5_e37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 37 ∣ 1 + 5 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g9103 : 9103 ∈ P := S7 9103 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 9103 ∣ 1 + 5 ^ 37).trans hd)
  have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 9103 g9103 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 37).trans hd) 569 g569 (by norm_num)

-- Source: @adammcarter, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem hK5 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) := fun c hc h =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem mod_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : m % 2 = 1) : m % (2 * d) = d := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exfalso
    have : d * (j + j) = 2 * (d * j) := by ring
    omega
  · have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp at hm
      · exact h0
    rw [show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

-- Source: @adammcarter, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 43 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g9547 : 9547 ∈ P := S7 9547 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 9547 ∣ 1 + 5 ^ 43).trans hd)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9547 g9547 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 43).trans hd) 11 g11 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke61 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 61 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g9029 : 9029 ∈ P := S7 9029 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 9029 ∣ 1 + 5 ^ 61).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 61).trans hd) 9029 g9029 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_5855734783 : Nat.Prime 5855734783 := by
  refine lucas_primality 5855734783 (3 : ZMod 5855734783) ?_ (fun q hq hd => ?_)
  · rw [show 5855734783 - 1 = 5855734782 from by norm_num]
    reduce_mod_char
  · have e : 5855734783 - 1 = [2 ^ 1, 3 ^ 6, 103 ^ 1, 38993 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5855734783 - 1) / 2 = 2927867391 from by norm_num]
      have h2 : (3 : ZMod 5855734783) ^ 2927867391 = ((5855734782 : ℕ) : ZMod 5855734783) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5855734783 - 1) / 3 = 1951911594 from by norm_num]
      have h2 : (3 : ZMod 5855734783) ^ 1951911594 = ((2936648275 : ℕ) : ZMod 5855734783) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5855734783 - 1) / 103 = 56851794 from by norm_num]
      have h2 : (3 : ZMod 5855734783) ^ 56851794 = ((795928112 : ℕ) : ZMod 5855734783) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5855734783 - 1) / 38993 = 150174 from by norm_num]
      have h2 : (3 : ZMod 5855734783) ^ 150174 = ((5609911600 : ℕ) : ZMod 5855734783) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_386478495679 : Nat.Prime 386478495679 := by
  refine lucas_primality 386478495679 (3 : ZMod 386478495679) ?_ (fun q hq hd => ?_)
  · rw [show 386478495679 - 1 = 386478495678 from by norm_num]
    reduce_mod_char
  · have e : 386478495679 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 5855734783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (386478495679 - 1) / 2 = 193239247839 from by norm_num]
      have h2 : (3 : ZMod 386478495679) ^ 193239247839 = ((386478495678 : ℕ) : ZMod 386478495679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (386478495679 - 1) / 3 = 128826165226 from by norm_num]
      have h2 : (3 : ZMod 386478495679) ^ 128826165226 = ((48828125 : ℕ) : ZMod 386478495679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (386478495679 - 1) / 11 = 35134408698 from by norm_num]
      have h2 : (3 : ZMod 386478495679) ^ 35134408698 = ((250438065200 : ℕ) : ZMod 386478495679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_5855734783).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (386478495679 - 1) / 5855734783 = 66 from by norm_num]
      have h2 : (3 : ZMod 386478495679) ^ 66 = ((122676781830 : ℕ) : ZMod 386478495679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_190771747 : Nat.Prime 190771747 := by
  refine lucas_primality 190771747 (2 : ZMod 190771747) ?_ (fun q hq hd => ?_)
  · rw [show 190771747 - 1 = 190771746 from by norm_num]
    reduce_mod_char
  · have e : 190771747 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 2, 71 ^ 1, 3701 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (190771747 - 1) / 2 = 95385873 from by norm_num]
      have h2 : (2 : ZMod 190771747) ^ 95385873 = ((190771746 : ℕ) : ZMod 190771747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (190771747 - 1) / 3 = 63590582 from by norm_num]
      have h2 : (2 : ZMod 190771747) ^ 63590582 = ((141943622 : ℕ) : ZMod 190771747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (190771747 - 1) / 11 = 17342886 from by norm_num]
      have h2 : (2 : ZMod 190771747) ^ 17342886 = ((188818622 : ℕ) : ZMod 190771747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (190771747 - 1) / 71 = 2686926 from by norm_num]
      have h2 : (2 : ZMod 190771747) ^ 2686926 = ((79765162 : ℕ) : ZMod 190771747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (190771747 - 1) / 3701 = 51546 from by norm_num]
      have h2 : (2 : ZMod 190771747) ^ 51546 = ((56046893 : ℕ) : ZMod 190771747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_11293772630057337854244300009061892827351888021 : Nat.Prime 11293772630057337854244300009061892827351888021 := by
  refine lucas_primality 11293772630057337854244300009061892827351888021 (2 : ZMod 11293772630057337854244300009061892827351888021) ?_ (fun q hq hd => ?_)
  · rw [show 11293772630057337854244300009061892827351888021 - 1 = 11293772630057337854244300009061892827351888020 from by norm_num]
    reduce_mod_char
  · have e : 11293772630057337854244300009061892827351888021 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 7 ^ 1, 23 ^ 1, 31 ^ 1, 67 ^ 1, 199 ^ 1, 5281 ^ 1, 595123 ^ 1, 12207031 ^ 1, 190771747 ^ 1, 386478495679 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 2 = 5646886315028668927122150004530946413675944010 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 5646886315028668927122150004530946413675944010 = ((11293772630057337854244300009061892827351888020 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 3 = 3764590876685779284748100003020630942450629340 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 3764590876685779284748100003020630942450629340 = ((1121615310015528681491158641251578764252020675 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 5 = 2258754526011467570848860001812378565470377604 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 2258754526011467570848860001812378565470377604 = ((5467331834395471753558249867538407709271410417 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 7 = 1613396090008191122034900001294556118193126860 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 1613396090008191122034900001294556118193126860 = ((2585194456985871801736290403233224371762371935 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 23 = 491033592611188602358447826480951862058777740 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 491033592611188602358447826480951862058777740 = ((1241785582829307718491801296047842796466439932 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 31 = 364315246130881866265945161582641704108125420 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 364315246130881866265945161582641704108125420 = ((4571610496004734681063378865586816850900795332 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 67 = 168563770597870714242452238941222281005252060 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 168563770597870714242452238941222281005252060 = ((3552713678800500929355621337890625 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 199 = 56752626281695165096705025171165290589707980 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 56752626281695165096705025171165290589707980 = ((4125830703467287866901659114835300286821506617 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 5281 = 2138567057386354450718481349945444580070420 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 2138567057386354450718481349945444580070420 = ((1172455934995218909471755172017310622270237843 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 595123 = 18977207451329116593114868706237017939740 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 18977207451329116593114868706237017939740 = ((11226181588476231166425109829868567897205611129 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 12207031 = 925185872802103792006778717041178385420 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 925185872802103792006778717041178385420 = ((5143281027206577961830631200421281916587426092 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_190771747).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 190771747 = 59200446647151256911456076402455405660 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 59200446647151256911456076402455405660 = ((1613894449426835745604710010033318701569368205 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_386478495679).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11293772630057337854244300009061892827351888021 - 1) / 386478495679 = 29222253647555286685625963094070380 from by norm_num]
      have h2 : (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 29222253647555286685625963094070380 = ((2998008727486167934038993937335001079296855847 : ℕ) : ZMod 11293772630057337854244300009061892827351888021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke67 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 67 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g11293772630057337854244300009061892827351888021 : 11293772630057337854244300009061892827351888021 ∈ P := S7 11293772630057337854244300009061892827351888021 prime_11293772630057337854244300009061892827351888021 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 11293772630057337854244300009061892827351888021 ∣ 1 + 5 ^ 67).trans hd)
  have g7717 : 7717 ∈ P := S1 7717 (by norm_num) (by norm_num) (hnz (by norm_num)) 11293772630057337854244300009061892827351888021 g11293772630057337854244300009061892827351888021 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7717 g7717 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_63554310563 : Nat.Prime 63554310563 := by
  refine lucas_primality 63554310563 (2 : ZMod 63554310563) ?_ (fun q hq hd => ?_)
  · rw [show 63554310563 - 1 = 63554310562 from by norm_num]
    reduce_mod_char
  · have e : 63554310563 - 1 = [2 ^ 1, 23 ^ 1, 73 ^ 1, 18926239 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63554310563 - 1) / 2 = 31777155281 from by norm_num]
      have h2 : (2 : ZMod 63554310563) ^ 31777155281 = ((63554310562 : ℕ) : ZMod 63554310563) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63554310563 - 1) / 23 = 2763230894 from by norm_num]
      have h2 : (2 : ZMod 63554310563) ^ 2763230894 = ((58241415415 : ℕ) : ZMod 63554310563) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63554310563 - 1) / 73 = 870606994 from by norm_num]
      have h2 : (2 : ZMod 63554310563) ^ 870606994 = ((38508749110 : ℕ) : ZMod 63554310563) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63554310563 - 1) / 18926239 = 3358 from by norm_num]
      have h2 : (2 : ZMod 63554310563) ^ 3358 = ((62548560917 : ℕ) : ZMod 63554310563) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 73 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g63554310563 : 63554310563 ∈ P := S7 63554310563 prime_63554310563 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 63554310563 ∣ 1 + 5 ^ 73).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 73).trans hd) 63554310563 g63554310563 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 79 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g18251687 : 18251687 ∈ P := S7 18251687 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 18251687 ∣ 1 + 5 ^ 79).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 79).trans hd) 18251687 g18251687 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke97 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 97 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g261707 : 261707 ∈ P := S7 261707 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 261707 ∣ 1 + 5 ^ 97).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 97).trans hd) 261707 g261707 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_654652168021 : Nat.Prime 654652168021 := by
  refine lucas_primality 654652168021 (6 : ZMod 654652168021) ?_ (fun q hq hd => ?_)
  · rw [show 654652168021 - 1 = 654652168020 from by norm_num]
    reduce_mod_char
  · have e : 654652168021 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 1, 17 ^ 1, 23 ^ 1, 9301679 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 2 = 327326084010 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 327326084010 = ((654652168020 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 3 = 218217389340 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 218217389340 = ((546364882916 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 5 = 130930433604 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 130930433604 = ((618011042866 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 17 = 38508951060 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 38508951060 = ((15625 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 23 = 28463137740 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 28463137740 = ((213374264158 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (654652168021 - 1) / 9301679 = 70380 from by norm_num]
      have h2 : (6 : ZMod 654652168021) ^ 70380 = ((310435232438 : ℕ) : ZMod 654652168021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_60119016343 : Nat.Prime 60119016343 := by
  refine lucas_primality 60119016343 (3 : ZMod 60119016343) ?_ (fun q hq hd => ?_)
  · rw [show 60119016343 - 1 = 60119016342 from by norm_num]
    reduce_mod_char
  · have e : 60119016343 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 11 ^ 1, 17 ^ 2, 193 ^ 1, 2333 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 2 = 30059508171 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 30059508171 = ((60119016342 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 3 = 20039672114 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 20039672114 = ((41511257008 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 7 = 8588430906 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 8588430906 = ((5354731709 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 11 = 5465365122 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 5465365122 = ((10609697037 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 17 = 3536412726 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 3536412726 = ((58360655353 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 193 = 311497494 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 311497494 = ((53098588946 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60119016343 - 1) / 2333 = 25768974 from by norm_num]
      have h2 : (3 : ZMod 60119016343) ^ 25768974 = ((12201379632 : ℕ) : ZMod 60119016343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_466344409 : Nat.Prime 466344409 := by
  refine lucas_primality 466344409 (7 : ZMod 466344409) ?_ (fun q hq hd => ?_)
  · rw [show 466344409 - 1 = 466344408 from by norm_num]
    reduce_mod_char
  · have e : 466344409 - 1 = [2 ^ 3, 3 ^ 1, 17 ^ 1, 31 ^ 1, 36871 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (466344409 - 1) / 2 = 233172204 from by norm_num]
      have h2 : (7 : ZMod 466344409) ^ 233172204 = ((466344408 : ℕ) : ZMod 466344409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (466344409 - 1) / 3 = 155448136 from by norm_num]
      have h2 : (7 : ZMod 466344409) ^ 155448136 = ((389773979 : ℕ) : ZMod 466344409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (466344409 - 1) / 17 = 27432024 from by norm_num]
      have h2 : (7 : ZMod 466344409) ^ 27432024 = ((5 : ℕ) : ZMod 466344409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (466344409 - 1) / 31 = 15043368 from by norm_num]
      have h2 : (7 : ZMod 466344409) ^ 15043368 = ((393150086 : ℕ) : ZMod 466344409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (466344409 - 1) / 36871 = 12648 from by norm_num]
      have h2 : (7 : ZMod 466344409) ^ 12648 = ((263193984 : ℕ) : ZMod 466344409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_164346021921044126127443451100580464515251340647713125993808110555013021 : Nat.Prime 164346021921044126127443451100580464515251340647713125993808110555013021 := by
  refine lucas_primality 164346021921044126127443451100580464515251340647713125993808110555013021 (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ?_ (fun q hq hd => ?_)
  · rw [show 164346021921044126127443451100580464515251340647713125993808110555013021 - 1 = 164346021921044126127443451100580464515251340647713125993808110555013020 from by norm_num]
    reduce_mod_char
  · have e : 164346021921044126127443451100580464515251340647713125993808110555013021 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 7 ^ 1, 31 ^ 1, 103 ^ 1, 409 ^ 1, 3061 ^ 1, 8467 ^ 1, 90271 ^ 1, 317731 ^ 1, 528667 ^ 1, 41540861 ^ 1, 466344409 ^ 1, 60119016343 ^ 1, 654652168021 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 2 = 82173010960522063063721725550290232257625670323856562996904055277506510 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 82173010960522063063721725550290232257625670323856562996904055277506510 = ((164346021921044126127443451100580464515251340647713125993808110555013020 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 3 = 54782007307014708709147817033526821505083780215904375331269370185004340 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 54782007307014708709147817033526821505083780215904375331269370185004340 = ((85017410894196298847883441476318243396366875624603560019465102249179421 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 5 = 32869204384208825225488690220116092903050268129542625198761622111002604 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 32869204384208825225488690220116092903050268129542625198761622111002604 = ((62975793243504884484223774245065142294628037246066983389788294988212839 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 7 = 23478003131577732303920493014368637787893048663959017999115444365001860 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 23478003131577732303920493014368637787893048663959017999115444365001860 = ((45036477366593994096159596996189198885864042661553598280716377261855670 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 31 = 5301484578098197617014304874212273048879075504764939548187358405000420 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 5301484578098197617014304874212273048879075504764939548187358405000420 = ((7647059766272543388081230864788569248053760051352731649242157657720006 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 103 = 1595592445835379865314984962141557907915061559686535203823379714126340 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 1595592445835379865314984962141557907915061559686535203823379714126340 = ((55511151231257827021181583404541015625 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 409 = 401824014476880503979079342544206514707215991803699574556988045366780 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 401824014476880503979079342544206514707215991803699574556988045366780 = ((22286265674065711811151993734764607587559054705722925513474689760983698 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 3061 = 53690304449867404811317690656837786512659699656227744525909216123820 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 53690304449867404811317690656837786512659699656227744525909216123820 = ((4826494801470240467825218555527111723131034935836999506207334670461741 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 8467 = 19410183290544954071978676166361221745039723709426376047455782515060 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 19410183290544954071978676166361221745039723709426376047455782515060 = ((16844173123677196874818350838070508586131659192160219208126738845179279 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 90271 = 1820584926732218831379329475696297421267642328629494810003302395620 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 1820584926732218831379329475696297421267642328629494810003302395620 = ((3833179710646086923551694817246532600030904622842111182795929005135738 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 317731 = 517248936745373054966130000222139056356639234596917285357135786420 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 517248936745373054966130000222139056356639234596917285357135786420 = ((157304563665186395814208623525841113751401720635885824182096244963074106 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 528667 = 310868697915784654853515447532341652713809147625467687587475879060 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 310868697915784654853515447532341652713809147625467687587475879060 = ((158880262474155406112618098737727765260319178213874081515952309324136929 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 41540861 = 3956249773471092140517825355150449686520732939254993438720687820 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 3956249773471092140517825355150449686520732939254993438720687820 = ((10288113242819729647860203326421698887945108385809868597771800611804427 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_466344409).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 466344409 = 352413406806908080948909695410501778987236320973482767740886780 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 352413406806908080948909695410501778987236320973482767740886780 = ((151834049932325704494894680016894184455235155482366315558803784096831375 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_60119016343).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 60119016343 = 2733677826386789691913363764541600169861104885438480069075140 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 2733677826386789691913363764541600169861104885438480069075140 = ((146518724196696326003808384614593808978407250768178314386035313481547322 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_654652168021).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (164346021921044126127443451100580464515251340647713125993808110555013021 - 1) / 654652168021 = 251043271448804271625078558353531359251264531218105690040620 from by norm_num]
      have h2 : (2 : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) ^ 251043271448804271625078558353531359251264531218105690040620 = ((150184010691685011569864721527869696932352308358027694229654888349311749 : ℕ) : ZMod 164346021921044126127443451100580464515251340647713125993808110555013021) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 103 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g164346021921044126127443451100580464515251340647713125993808110555013021 : 164346021921044126127443451100580464515251340647713125993808110555013021 ∈ P := S7 164346021921044126127443451100580464515251340647713125993808110555013021 prime_164346021921044126127443451100580464515251340647713125993808110555013021 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 164346021921044126127443451100580464515251340647713125993808110555013021 ∣ 1 + 5 ^ 103).trans hd)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 164346021921044126127443451100580464515251340647713125993808110555013021 g164346021921044126127443451100580464515251340647713125993808110555013021 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke109 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 109 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g19403 : 19403 ∈ P := S7 19403 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 19403 ∣ 1 + 5 ^ 109).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19403 g19403 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 127 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g509 : 509 ∈ P := S7 509 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 509 ∣ 1 + 5 ^ 127).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 127).trans hd) 509 g509 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_172694671812043 : Nat.Prime 172694671812043 := by
  refine lucas_primality 172694671812043 (2 : ZMod 172694671812043) ?_ (fun q hq hd => ?_)
  · rw [show 172694671812043 - 1 = 172694671812042 from by norm_num]
    reduce_mod_char
  · have e : 172694671812043 - 1 = [2 ^ 1, 3 ^ 1, 139 ^ 1, 62563 ^ 1, 3309751 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172694671812043 - 1) / 2 = 86347335906021 from by norm_num]
      have h2 : (2 : ZMod 172694671812043) ^ 86347335906021 = ((172694671812042 : ℕ) : ZMod 172694671812043) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172694671812043 - 1) / 3 = 57564890604014 from by norm_num]
      have h2 : (2 : ZMod 172694671812043) ^ 57564890604014 = ((81344825421415 : ℕ) : ZMod 172694671812043) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172694671812043 - 1) / 139 = 1242407710878 from by norm_num]
      have h2 : (2 : ZMod 172694671812043) ^ 1242407710878 = ((76951616713906 : ℕ) : ZMod 172694671812043) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172694671812043 - 1) / 62563 = 2760332334 from by norm_num]
      have h2 : (2 : ZMod 172694671812043) ^ 2760332334 = ((24031715463707 : ℕ) : ZMod 172694671812043) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172694671812043 - 1) / 3309751 = 52177542 from by norm_num]
      have h2 : (2 : ZMod 172694671812043) ^ 52177542 = ((23658126188287 : ℕ) : ZMod 172694671812043) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke139 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 139 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g172694671812043 : 172694671812043 ∈ P := S7 172694671812043 prime_172694671812043 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 172694671812043 ∣ 1 + 5 ^ 139).trans hd)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 172694671812043 g172694671812043 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 139).trans hd) 23 g23 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_43367201 : Nat.Prime 43367201 := by
  refine lucas_primality 43367201 (3 : ZMod 43367201) ?_ (fun q hq hd => ?_)
  · rw [show 43367201 - 1 = 43367200 from by norm_num]
    reduce_mod_char
  · have e : 43367201 - 1 = [2 ^ 5, 5 ^ 2, 151 ^ 1, 359 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43367201 - 1) / 2 = 21683600 from by norm_num]
      have h2 : (3 : ZMod 43367201) ^ 21683600 = ((43367200 : ℕ) : ZMod 43367201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43367201 - 1) / 5 = 8673440 from by norm_num]
      have h2 : (3 : ZMod 43367201) ^ 8673440 = ((23339478 : ℕ) : ZMod 43367201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43367201 - 1) / 151 = 287200 from by norm_num]
      have h2 : (3 : ZMod 43367201) ^ 287200 = ((5185803 : ℕ) : ZMod 43367201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43367201 - 1) / 359 = 120800 from by norm_num]
      have h2 : (3 : ZMod 43367201) ^ 120800 = ((585162 : ℕ) : ZMod 43367201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke151 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 151 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g43367201 : 43367201 ∈ P := S7 43367201 prime_43367201 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 43367201 ∣ 1 + 5 ^ 151).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 43367201 g43367201 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke157 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 157 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g1585387 : 1585387 ∈ P := S7 1585387 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1585387 ∣ 1 + 5 ^ 157).trans hd)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1585387 g1585387 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 157).trans hd) 41 g41 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_1670043928229 : Nat.Prime 1670043928229 := by
  refine lucas_primality 1670043928229 (2 : ZMod 1670043928229) ?_ (fun q hq hd => ?_)
  · rw [show 1670043928229 - 1 = 1670043928228 from by norm_num]
    reduce_mod_char
  · have e : 1670043928229 - 1 = [2 ^ 2, 13 ^ 1, 59 ^ 1, 71 ^ 1, 389 ^ 1, 19709 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 2 = 835021964114 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 835021964114 = ((1670043928228 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 13 = 128464917556 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 128464917556 = ((677824879241 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 59 = 28305829292 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 28305829292 = ((1548323259150 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 71 = 23521745468 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 23521745468 = ((477895285369 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 389 = 4293172052 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 4293172052 = ((389049276322 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1670043928229 - 1) / 19709 = 84735092 from by norm_num]
      have h2 : (2 : ZMod 1670043928229) ^ 84735092 = ((953823459535 : ℕ) : ZMod 1670043928229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_1981740926993660561 : Nat.Prime 1981740926993660561 := by
  refine lucas_primality 1981740926993660561 (3 : ZMod 1981740926993660561) ?_ (fun q hq hd => ?_)
  · rw [show 1981740926993660561 - 1 = 1981740926993660560 from by norm_num]
    reduce_mod_char
  · have e : 1981740926993660561 - 1 = [2 ^ 4, 5 ^ 1, 7 ^ 1, 13 ^ 1, 163 ^ 1, 1670043928229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 2 = 990870463496830280 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 990870463496830280 = ((1981740926993660560 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 5 = 396348185398732112 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 396348185398732112 = ((354454662950057659 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 7 = 283105846713380080 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 283105846713380080 = ((1585594739015195899 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 13 = 152441609768743120 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 152441609768743120 = ((1447919811067216151 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 163 = 12157919797507120 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 12157919797507120 = ((572880975379675676 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1670043928229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1981740926993660561 - 1) / 1670043928229 = 1186640 from by norm_num]
      have h2 : (3 : ZMod 1981740926993660561) ^ 1186640 = ((459826307858628338 : ℕ) : ZMod 1981740926993660561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke163 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 163 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g1981740926993660561 : 1981740926993660561 ∈ P := S7 1981740926993660561 prime_1981740926993660561 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1981740926993660561 ∣ 1 + 5 ^ 163).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 163).trans hd) 1981740926993660561 g1981740926993660561 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke181 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 181 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g28961 : 28961 ∈ P := S7 28961 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 28961 ∣ 1 + 5 ^ 181).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28961 g28961 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke193 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 193 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g1046447 : 1046447 ∈ P := S7 1046447 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1046447 ∣ 1 + 5 ^ 193).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1046447 g1046447 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke199 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 199 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g2389 : 2389 ∈ P := S7 2389 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2389 ∣ 1 + 5 ^ 199).trans hd)
  have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 2389 g2389 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 199).trans hd) 239 g239 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_22144561409 : Nat.Prime 22144561409 := by
  refine lucas_primality 22144561409 (3 : ZMod 22144561409) ?_ (fun q hq hd => ?_)
  · rw [show 22144561409 - 1 = 22144561408 from by norm_num]
    reduce_mod_char
  · have e : 22144561409 - 1 = [2 ^ 8, 19 ^ 1, 211 ^ 1, 21577 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22144561409 - 1) / 2 = 11072280704 from by norm_num]
      have h2 : (3 : ZMod 22144561409) ^ 11072280704 = ((22144561408 : ℕ) : ZMod 22144561409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22144561409 - 1) / 19 = 1165503232 from by norm_num]
      have h2 : (3 : ZMod 22144561409) ^ 1165503232 = ((12755554986 : ℕ) : ZMod 22144561409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22144561409 - 1) / 211 = 104950528 from by norm_num]
      have h2 : (3 : ZMod 22144561409) ^ 104950528 = ((4334247098 : ℕ) : ZMod 22144561409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22144561409 - 1) / 21577 = 1026304 from by norm_num]
      have h2 : (3 : ZMod 22144561409) ^ 1026304 = ((2026924051 : ℕ) : ZMod 22144561409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke211 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 211 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g22144561409 : 22144561409 ∈ P := S7 22144561409 prime_22144561409 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 22144561409 ∣ 1 + 5 ^ 211).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 211).trans hd) 22144561409 g22144561409 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_187373521 : Nat.Prime 187373521 := by
  refine lucas_primality 187373521 (7 : ZMod 187373521) ?_ (fun q hq hd => ?_)
  · rw [show 187373521 - 1 = 187373520 from by norm_num]
    reduce_mod_char
  · have e : 187373521 - 1 = [2 ^ 4, 3 ^ 3, 5 ^ 1, 223 ^ 1, 389 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (187373521 - 1) / 2 = 93686760 from by norm_num]
      have h2 : (7 : ZMod 187373521) ^ 93686760 = ((187373520 : ℕ) : ZMod 187373521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (187373521 - 1) / 3 = 62457840 from by norm_num]
      have h2 : (7 : ZMod 187373521) ^ 62457840 = ((21536500 : ℕ) : ZMod 187373521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (187373521 - 1) / 5 = 37474704 from by norm_num]
      have h2 : (7 : ZMod 187373521) ^ 37474704 = ((13538965 : ℕ) : ZMod 187373521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (187373521 - 1) / 223 = 840240 from by norm_num]
      have h2 : (7 : ZMod 187373521) ^ 840240 = ((151198221 : ℕ) : ZMod 187373521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (187373521 - 1) / 389 = 481680 from by norm_num]
      have h2 : (7 : ZMod 187373521) ^ 481680 = ((62793665 : ℕ) : ZMod 187373521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 223 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g187373521 : 187373521 ∈ P := S7 187373521 prime_187373521 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 187373521 ∣ 1 + 5 ^ 223).trans hd)
  have g13383823 : 13383823 ∈ P := S1 13383823 (by norm_num) (by norm_num) (hnz (by norm_num)) 187373521 g187373521 (by norm_num)
  have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 13383823 g13383823 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_6281197643003 : Nat.Prime 6281197643003 := by
  refine lucas_primality 6281197643003 (2 : ZMod 6281197643003) ?_ (fun q hq hd => ?_)
  · rw [show 6281197643003 - 1 = 6281197643002 from by norm_num]
    reduce_mod_char
  · have e : 6281197643003 - 1 = [2 ^ 1, 223 ^ 1, 24593 ^ 1, 572659 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6281197643003 - 1) / 2 = 3140598821501 from by norm_num]
      have h2 : (2 : ZMod 6281197643003) ^ 3140598821501 = ((6281197643002 : ℕ) : ZMod 6281197643003) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6281197643003 - 1) / 223 = 28166805574 from by norm_num]
      have h2 : (2 : ZMod 6281197643003) ^ 28166805574 = ((4782329382610 : ℕ) : ZMod 6281197643003) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6281197643003 - 1) / 24593 = 255405914 from by norm_num]
      have h2 : (2 : ZMod 6281197643003) ^ 255405914 = ((5398358343365 : ℕ) : ZMod 6281197643003) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6281197643003 - 1) / 572659 = 10968478 from by norm_num]
      have h2 : (2 : ZMod 6281197643003) ^ 10968478 = ((5017497439746 : ℕ) : ZMod 6281197643003) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_2864226125209369 : Nat.Prime 2864226125209369 := by
  refine lucas_primality 2864226125209369 (11 : ZMod 2864226125209369) ?_ (fun q hq hd => ?_)
  · rw [show 2864226125209369 - 1 = 2864226125209368 from by norm_num]
    reduce_mod_char
  · have e : 2864226125209369 - 1 = [2 ^ 3, 3 ^ 1, 19 ^ 1, 6281197643003 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2864226125209369 - 1) / 2 = 1432113062604684 from by norm_num]
      have h2 : (11 : ZMod 2864226125209369) ^ 1432113062604684 = ((2864226125209368 : ℕ) : ZMod 2864226125209369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2864226125209369 - 1) / 3 = 954742041736456 from by norm_num]
      have h2 : (11 : ZMod 2864226125209369) ^ 954742041736456 = ((1859169860156508 : ℕ) : ZMod 2864226125209369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2864226125209369 - 1) / 19 = 150748743432072 from by norm_num]
      have h2 : (11 : ZMod 2864226125209369) ^ 150748743432072 = ((458276180033499 : ℕ) : ZMod 2864226125209369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6281197643003).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2864226125209369 - 1) / 6281197643003 = 456 from by norm_num]
      have h2 : (11 : ZMod 2864226125209369) ^ 456 = ((801420605368186 : ℕ) : ZMod 2864226125209369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_2108505761893 : Nat.Prime 2108505761893 := by
  refine lucas_primality 2108505761893 (2 : ZMod 2108505761893) ?_ (fun q hq hd => ?_)
  · rw [show 2108505761893 - 1 = 2108505761892 from by norm_num]
    reduce_mod_char
  · have e : 2108505761893 - 1 = [2 ^ 2, 3 ^ 8, 19 ^ 1, 71 ^ 1, 59557 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2108505761893 - 1) / 2 = 1054252880946 from by norm_num]
      have h2 : (2 : ZMod 2108505761893) ^ 1054252880946 = ((2108505761892 : ℕ) : ZMod 2108505761893) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2108505761893 - 1) / 3 = 702835253964 from by norm_num]
      have h2 : (2 : ZMod 2108505761893) ^ 702835253964 = ((606754641710 : ℕ) : ZMod 2108505761893) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2108505761893 - 1) / 19 = 110973987468 from by norm_num]
      have h2 : (2 : ZMod 2108505761893) ^ 110973987468 = ((2108505746268 : ℕ) : ZMod 2108505761893) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2108505761893 - 1) / 71 = 29697264252 from by norm_num]
      have h2 : (2 : ZMod 2108505761893) ^ 29697264252 = ((148931878204 : ℕ) : ZMod 2108505761893) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2108505761893 - 1) / 59557 = 35403156 from by norm_num]
      have h2 : (2 : ZMod 2108505761893) ^ 35403156 = ((207523550733 : ℕ) : ZMod 2108505761893) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_53590717 : Nat.Prime 53590717 := by
  refine lucas_primality 53590717 (6 : ZMod 53590717) ?_ (fun q hq hd => ?_)
  · rw [show 53590717 - 1 = 53590716 from by norm_num]
    reduce_mod_char
  · have e : 53590717 - 1 = [2 ^ 2, 3 ^ 2, 19 ^ 1, 47 ^ 1, 1667 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53590717 - 1) / 2 = 26795358 from by norm_num]
      have h2 : (6 : ZMod 53590717) ^ 26795358 = ((53590716 : ℕ) : ZMod 53590717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53590717 - 1) / 3 = 17863572 from by norm_num]
      have h2 : (6 : ZMod 53590717) ^ 17863572 = ((32051285 : ℕ) : ZMod 53590717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53590717 - 1) / 19 = 2820564 from by norm_num]
      have h2 : (6 : ZMod 53590717) ^ 2820564 = ((14329729 : ℕ) : ZMod 53590717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53590717 - 1) / 47 = 1140228 from by norm_num]
      have h2 : (6 : ZMod 53590717) ^ 1140228 = ((40801479 : ℕ) : ZMod 53590717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53590717 - 1) / 1667 = 32148 from by norm_num]
      have h2 : (6 : ZMod 53590717) ^ 32148 = ((28279511 : ℕ) : ZMod 53590717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_923108138011 : Nat.Prime 923108138011 := by
  refine lucas_primality 923108138011 (3 : ZMod 923108138011) ?_ (fun q hq hd => ?_)
  · rw [show 923108138011 - 1 = 923108138010 from by norm_num]
    reduce_mod_char
  · have e : 923108138011 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 367 ^ 1, 1153 ^ 1, 24239 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 2 = 461554069005 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 461554069005 = ((923108138010 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 3 = 307702712670 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 307702712670 = ((306332178943 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 5 = 184621627602 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 184621627602 = ((599568005050 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 367 = 2515281030 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 2515281030 = ((295289814267 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 1153 = 800614170 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 800614170 = ((498388445752 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (923108138011 - 1) / 24239 = 38083590 from by norm_num]
      have h2 : (3 : ZMod 923108138011) ^ 38083590 = ((123016110887 : ℕ) : ZMod 923108138011) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_75649382555448580095589 : Nat.Prime 75649382555448580095589 := by
  refine lucas_primality 75649382555448580095589 (6 : ZMod 75649382555448580095589) ?_ (fun q hq hd => ?_)
  · rw [show 75649382555448580095589 - 1 = 75649382555448580095588 from by norm_num]
    reduce_mod_char
  · have e : 75649382555448580095589 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 19 ^ 1, 139 ^ 1, 369407 ^ 1, 923108138011 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 2 = 37824691277724290047794 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 37824691277724290047794 = ((75649382555448580095588 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 3 = 25216460851816193365196 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 25216460851816193365196 = ((75649382536375093767464 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 7 = 10807054650778368585084 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 10807054650778368585084 = ((50753349019092197876519 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 19 = 3981546450286767373452 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 3981546450286767373452 = ((75649382460081148454969 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 139 = 544240162269414245292 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 544240162269414245292 = ((17018315915900300296993 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 369407 = 204786001768912284 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 204786001768912284 = ((39970806132106205103754 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_923108138011).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75649382555448580095589 - 1) / 923108138011 = 81950726508 from by norm_num]
      have h2 : (6 : ZMod 75649382555448580095589) ^ 81950726508 = ((32384212650734896870905 : ℕ) : ZMod 75649382555448580095589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_4162889439151 : Nat.Prime 4162889439151 := by
  refine lucas_primality 4162889439151 (3 : ZMod 4162889439151) ?_ (fun q hq hd => ?_)
  · rw [show 4162889439151 - 1 = 4162889439150 from by norm_num]
    reduce_mod_char
  · have e : 4162889439151 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 2, 13 ^ 1, 113 ^ 1, 18892169 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 2 = 2081444719575 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 2081444719575 = ((4162889439150 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 3 = 1387629813050 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 1387629813050 = ((3174075221816 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 5 = 832577887830 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 832577887830 = ((3421889847648 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 13 = 320222264550 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 320222264550 = ((1969202975491 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 113 = 36839729550 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 36839729550 = ((2825396935920 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4162889439151 - 1) / 18892169 = 220350 from by norm_num]
      have h2 : (3 : ZMod 4162889439151) ^ 220350 = ((1580948042380 : ℕ) : ZMod 4162889439151) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_446161838530447577 : Nat.Prime 446161838530447577 := by
  refine lucas_primality 446161838530447577 (3 : ZMod 446161838530447577) ?_ (fun q hq hd => ?_)
  · rw [show 446161838530447577 - 1 = 446161838530447576 from by norm_num]
    reduce_mod_char
  · have e : 446161838530447577 - 1 = [2 ^ 3, 13397 ^ 1, 4162889439151 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (446161838530447577 - 1) / 2 = 223080919265223788 from by norm_num]
      have h2 : (3 : ZMod 446161838530447577) ^ 223080919265223788 = ((446161838530447576 : ℕ) : ZMod 446161838530447577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (446161838530447577 - 1) / 13397 = 33303115513208 from by norm_num]
      have h2 : (3 : ZMod 446161838530447577) ^ 33303115513208 = ((161757869925794068 : ℕ) : ZMod 446161838530447577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_4162889439151).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (446161838530447577 - 1) / 4162889439151 = 107176 from by norm_num]
      have h2 : (3 : ZMod 446161838530447577) ^ 107176 = ((262494542170348443 : ℕ) : ZMod 446161838530447577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_86336058161143199543775877 : Nat.Prime 86336058161143199543775877 := by
  refine lucas_primality 86336058161143199543775877 (6 : ZMod 86336058161143199543775877) ?_ (fun q hq hd => ?_)
  · rw [show 86336058161143199543775877 - 1 = 86336058161143199543775876 from by norm_num]
    reduce_mod_char
  · have e : 86336058161143199543775877 - 1 = [2 ^ 2, 3 ^ 2, 19 ^ 1, 282907 ^ 1, 446161838530447577 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86336058161143199543775877 - 1) / 2 = 43168029080571599771887938 from by norm_num]
      have h2 : (6 : ZMod 86336058161143199543775877) ^ 43168029080571599771887938 = ((86336058161143199543775876 : ℕ) : ZMod 86336058161143199543775877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86336058161143199543775877 - 1) / 3 = 28778686053714399847925292 from by norm_num]
      have h2 : (6 : ZMod 86336058161143199543775877) ^ 28778686053714399847925292 = ((18453648064598496990912116 : ℕ) : ZMod 86336058161143199543775877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86336058161143199543775877 - 1) / 19 = 4544003061112799975988204 from by norm_num]
      have h2 : (6 : ZMod 86336058161143199543775877) ^ 4544003061112799975988204 = ((73302291450656656094455909 : ℕ) : ZMod 86336058161143199543775877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86336058161143199543775877 - 1) / 282907 = 305174697554826142668 from by norm_num]
      have h2 : (6 : ZMod 86336058161143199543775877) ^ 305174697554826142668 = ((78204540668558505838100683 : ℕ) : ZMod 86336058161143199543775877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_446161838530447577).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86336058161143199543775877 - 1) / 446161838530447577 = 193508388 from by norm_num]
      have h2 : (6 : ZMod 86336058161143199543775877) ^ 193508388 = ((15832353335353488943678759 : ℕ) : ZMod 86336058161143199543775877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_11735415506748076408140121 : Nat.Prime 11735415506748076408140121 := by
  refine lucas_primality 11735415506748076408140121 (34 : ZMod 11735415506748076408140121) ?_ (fun q hq hd => ?_)
  · rw [show 11735415506748076408140121 - 1 = 11735415506748076408140120 from by norm_num]
    reduce_mod_char
  · have e : 11735415506748076408140121 - 1 = [2 ^ 3, 3 ^ 3, 5 ^ 1, 7 ^ 1, 19 ^ 1, 829 ^ 1, 1489 ^ 1, 5167 ^ 1, 50993 ^ 1, 251203 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 2 = 5867707753374038204070060 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 5867707753374038204070060 = ((11735415506748076408140120 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 3 = 3911805168916025469380040 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 3911805168916025469380040 = ((11735415506729002921811995 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 5 = 2347083101349615281628024 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 2347083101349615281628024 = ((8929741216246147724428196 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 7 = 1676487929535439486877160 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 1676487929535439486877160 = ((996951613021366075051697 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 19 = 617653447723582968849480 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 617653447723582968849480 = ((59604644775390625 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 829 = 14156110382084531252280 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 14156110382084531252280 = ((11082625732975534506255770 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 1489 = 7881407324881179589080 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 7881407324881179589080 = ((10541995976017991147028453 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 5167 = 2271224212647198840360 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 2271224212647198840360 = ((3279272854191957474946677 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 50993 = 230137773944425242840 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 230137773944425242840 = ((6866512777377120251700087 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11735415506748076408140121 - 1) / 251203 = 46716860494293764040 from by norm_num]
      have h2 : (34 : ZMod 11735415506748076408140121) ^ 46716860494293764040 = ((6333979593882897822133687 : ℕ) : ZMod 11735415506748076408140121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem prime_1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 : Nat.Prime 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 := by
  refine lucas_primality 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ?_ (fun q hq hd => ?_)
  · rw [show 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1 = 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200520 from by norm_num]
    reduce_mod_char
  · have e : 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 7 ^ 1, 13 ^ 1, 31 ^ 1, 191 ^ 1, 229 ^ 1, 601 ^ 1, 761 ^ 1, 6271 ^ 1, 19609 ^ 1, 22573 ^ 1, 213029 ^ 1, 3981071 ^ 1, 53590717 ^ 1, 4885168129 ^ 1, 2108505761893 ^ 1, 2864226125209369 ^ 1, 75649382555448580095589 ^ 1, 11735415506748076408140121 ^ 1, 86336058161143199543775877 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 2 = 965939101741515985867639391028031123272803327801508073555478921593120140649903478905550021542502197275088260191666968496627491506482480569199348489443461100260 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 965939101741515985867639391028031123272803327801508073555478921593120140649903478905550021542502197275088260191666968496627491506482480569199348489443461100260 = ((1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200520 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 3 = 643959401161010657245092927352020748848535551867672049036985947728746760433268985937033347695001464850058840127777978997751661004321653712799565659628974066840 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 643959401161010657245092927352020748848535551867672049036985947728746760433268985937033347695001464850058840127777978997751661004321653712799565659628974066840 = ((214733870528386509138818402680024636738250617750584813924415981729334102509740282553905874855638850361292010448230881474162171704522394742806675381460408355093 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 5 = 386375640696606394347055756411212449309121331120603229422191568637248056259961391562220008617000878910035304076666787398650996602592992227679739395777384440104 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 386375640696606394347055756411212449309121331120603229422191568637248056259961391562220008617000878910035304076666787398650996602592992227679739395777384440104 = ((607089444146617056599434112962009599311390488748841313974110728288436755189426091666526136123340588935311429615771574352956830609071037733204949687608461108283 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 7 = 275982600497575995962182683150866035220800950800430878158708263312320040185686708258728577583572056364310931483333419570464997573280708734056956711269560314360 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 275982600497575995962182683150866035220800950800430878158708263312320040185686708258728577583572056364310931483333419570464997573280708734056956711269560314360 = ((159018979590623355824160911144227806007819032101600984062694476827784952888521561895874528605729021929284776262425401175759779507455692778032042603406595240290 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 13 = 148606015652540920902713752465850942041969742738693549777765987937403098561523612139315387929615722657705886183333379768711921770228073933722976690683609400040 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 148606015652540920902713752465850942041969742738693549777765987937403098561523612139315387929615722657705886183333379768711921770228073933722976690683609400040 = ((107201234513526994894812470112517879882610833492373212797299835284437176324080839947532716894555667907634288768441524061033444159493435366136151303971209673351 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 31 = 62318651725259095862428347808260072469213117922677940229385736876975492945155063155196775583387238533876661947849481838492096226224676165754796676738287812920 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 62318651725259095862428347808260072469213117922677940229385736876975492945155063155196775583387238533876661947849481838492096226224676165754796676738287812920 = ((1022116302693834420655562331042176603430135854130968824520910240173079955213676351348095273067972891195410798465507052267403174387839009800065089708240713999126 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 191 = 10114545567973989380812977916523886107568621233523644749272030592598116656019931716288481900968609395550662410383947314100811429387251105436642392559617393720 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 10114545567973989380812977916523886107568621233523644749272030592598116656019931716288481900968609395550662410383947314100811429387251105436642392559617393720 = ((1925509535180174140173607189990415889777861826459056084863839708415877650230177173266762036144970345231981383026442325747616681056628815602236669183799725458553 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 229 = 8436149360187912540328728305921669198889112033200943873846977481162621315719681038476419402117923120306447687263466973769672414903777122875103480257148131880 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 8436149360187912540328728305921669198889112033200943873846977481162621315719681038476419402117923120306447687263466973769672414903777122875103480257148131880 = ((700649232162408535461864791644958065640130970938257885878534141944895541342930300743319094181060791015625 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 601 = 3214439606460951700058700136532549495084204085861923705675470620942163529616983290867054980174716130699128985662785252900590653931722065122127615605469088520 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 3214439606460951700058700136532549495084204085861923705675470620942163529616983290867054980174716130699128985662785252900590653931722065122127615605469088520 = ((1883104267193823187512495934246927506876431990456713146898333862697101044174666677720158099205912370939874360811601455586344170094968334481795354124812510928146 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 761 = 2538604735194522958916266467879188234619719652566381270842257349784809830880166830237976403528258074310350223893999917205328492789704285332981204965685837320 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 2538604735194522958916266467879188234619719652566381270842257349784809830880166830237976403528258074310350223893999917205328492789704285332981204965685837320 = ((1716419135165971248612779196235593470714255904041754394957159269013531545439954888765831842103342583306943129153404384612063010089165783847011400169716458903960 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 6271 = 308065412770376649933866812638504584044906180131241611722366104797678246101069519663705954885186476566763916501887089298876572000153876756242815656017688120 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 308065412770376649933866812638504584044906180131241611722366104797678246101069519663705954885186476566763916501887089298876572000153876756242815656017688120 = ((984632055779621118008829221660707743269446948545023084697013128536424320545235443018839445722839653326117788184071807574769301853290631341236516252618597304083 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 19609 = 98519975699068385523753316439189262407343906145291251318831038971198953608027281238773014589474445129796344555221272731564841807994541340119266509199190280 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 98519975699068385523753316439189262407343906145291251318831038971198953608027281238773014589474445129796344555221272731564841807994541340119266509199190280 = ((1072979834948993129211843646418326800862990786041202208017881465725664272881366213774040981603847729786847236164119919612189765724569342648220904478809938940110 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 22573 = 85583582309973506921334283527048343000292679555354456523765465077138186386382268985562399463297053761138374180806004385471801843484027871279789880781771240 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 85583582309973506921334283527048343000292679555354456523765465077138186386382268985562399463297053761138374180806004385471801843484027871279789880781771240 = ((1269259528442176817472452007878941426690078367528720255650903462351586000371711018137964740202008010366934914750781510702628825972118424370190810911754642774808 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 213029 = 9068616026376840579147809838360327685646586406559746077346078905624305992610428429045341446868756810341204814289763069785123072506395660395526885911715880 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 9068616026376840579147809838360327685646586406559746077346078905624305992610428429045341446868756810341204814289763069785123072506395660395526885911715880 = ((835604260271782134381043543810476887833781022178675323608282444846162529978190032443992767138056354527187061413360788116322043971877134451353292394818410023753 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 3981071 = 485265950665796207034558987281578812974098340773881236258021482959294190256794455012507951524854591779492634113617651379052265838254319287045796716232120 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 485265950665796207034558987281578812974098340773881236258021482959294190256794455012507951524854591779492634113617651379052265838254319287045796716232120 = ((932885367145765827211065867334335779618086473928668004648128049468585881902332136387559993605639132791000109046192426521145626932845772777932550832099160966369 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_53590717).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 53590717 = 36048747089594490249781110076509374684156710491539349009100920280395581968045080602506214706644145002765619284088584539618213785289809821697267028147560 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 36048747089594490249781110076509374684156710491539349009100920280395581968045080602506214706644145002765619284088584539618213785289809821697267028147560 = ((1336944000906308730297077521236101478321117557279821932683281144929773640720532073757167283097325437206630528816826538377392807190659245821304358123139479873153 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_4885168129).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 4885168129 = 395457874216191991318724740262887735413211743649082532346750648177382367692878018817333531958159631756284333276287518536141457540603913396733514343880 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 395457874216191991318724740262887735413211743649082532346750648177382367692878018817333531958159631756284333276287518536141457540603913396733514343880 = ((1421295144591346081526419457880305820122666875313993439839418845053976570184835249673395651836269592145475069318262219358794356705194783455341304142780899098330 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2108505761893).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 2108505761893 = 916230933961786670075597334675033798345311456647546250799501154989865711774954394917617570798551829912249282335110170878969488581845619076214873640 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 916230933961786670075597334675033798345311456647546250799501154989865711774954394917617570798551829912249282335110170878969488581845619076214873640 = ((1710400050636840419663469216379541782180170861672335894541932038289151361143415546423631043275166652286691004503648879067112597550855649182249549170855974321914 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2864226125209369).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 2864226125209369 = 674485225338769533984096993562387062962929729794825648590697423362987638578194170653904676527369858526905804433794205275868686536947780303779080 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 674485225338769533984096993562387062962929729794825648590697423362987638578194170653904676527369858526905804433794205275868686536947780303779080 = ((168893543191679821592149806520253017106867894047609501897767070496035006782004401111237973878447207362718963606551569865371297517919544042644776483449217196763 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_75649382555448580095589).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 75649382555448580095589 = 25537263335454548888844914585472908768608239407682816437694142243321667286932060028664343740416632633216664771680370904428815841674800680 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 25537263335454548888844914585472908768608239407682816437694142243321667286932060028664343740416632633216664771680370904428815841674800680 = ((740671713041484838193668281876948787898227288844289548199160662227622119536060794122144273030721519197314850627738286634310165138453520531780741045510558920330 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_11735415506748076408140121).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 11735415506748076408140121 = 164619497483678104490274635054222891095429351546177746973532791411735552019969883181799633104664774367146643877883131305869420369466120 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 164619497483678104490274635054222891095429351546177746973532791411735552019969883181799633104664774367146643877883131305869420369466120 = ((154759222748558868791405538248241525243515628127312235344998617048314784757703761856712495028840420290481679101754556720764289348205867596054819930499137722950 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_86336058161143199543775877).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 - 1) / 86336058161143199543775877 = 22376261374792553303434326690055628804070635636028494224718431848408460517714211771035389620139787107154744197716938525964377614142760 from by norm_num]
      have h2 : (38 : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) ^ 22376261374792553303434326690055628804070635636028494224718431848408460517714211771035389620139787107154744197716938525964377614142760 = ((1587618042203683468704028628123246448503015784850865930789983667863604491589383209749248158719826191463932551820108974539305278022879769185529899500253395558039 : ℕ) : ZMod 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke229 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 229 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 : 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 ∈ P := S7 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 prime_1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 ∣ 1 + 5 ^ 229).trans hd)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 g1931878203483031971735278782056062246545606655603016147110957843186240281299806957811100043085004394550176520383333936993254983012964961138398696978886922200521 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 3 ∣ 1 + 5 ^ 229).trans hd) 29 g29 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke241 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 241 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g1447 : 1447 ∈ P := S7 1447 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1447 ∣ 1 + 5 ^ 241).trans hd)
  have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1447 g1447 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke271 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 271 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g412463 : 412463 ∈ P := S7 412463 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char : 412463 ∣ 1 + 5 ^ 271).trans hd)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char : 3 ∣ 1 + 5 ^ 271).trans hd) 412463 g412463 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke277 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 277 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g9650681 : 9650681 ∈ P := S7 9650681 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char : 9650681 ∣ 1 + 5 ^ 277).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9650681 g9650681 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem ke283 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 5 ^ 283 ∣ 1 + 5 ^ e) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  have g28867 : 28867 ∈ P := S7 28867 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char : 28867 ∣ 1 + 5 ^ 283).trans hd)
  have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 28867 g28867 (by norm_num)
  exact S8 3 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char : 3 ∣ 1 + 5 ^ 283).trans hd) 1031 g1031 (by norm_num)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem candidates (d : ℕ) (pr : d.Prime) (small : d ≤ 303) (mod6 : d % 6 = 1) :
    d ∈ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283] : List ℕ) := by
  have t : ∀ i : Fin 304, i.val % 6 = 1 → i.val.Prime → i.val ∈ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283] : List ℕ) := by decide
  exact t ⟨d,by omega⟩ mod6 pr

end ZenzumaiFive

open ZenzumaiFive


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H1_R1.H1 := by
  intro e lo hi oddE res
  refine ⟨0, ?_⟩
  intro a S _ _ _ sp _ balance
  exfalso
  have hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(sp p hp).1,(sp p hp).2.1⟩
  have E : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = 2^(a+1)*5^e*∏ p ∈ S, p := by
    simpa only [add_comm 1] using balance
  obtain ⟨d,hp,dv⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have mem := candidates d hp ((Nat.le_of_dvd (by omega : 0 < e) dv).trans hi) (res d dv)
  have hd : 1 + 5^d ∣ 1 + 5^e := one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd dv (Nat.odd_iff.mp oddE))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill5_e7 hP E hd
  · exact kill5_e13 hP E hd
  · exact kill5_e19 hP E hd
  · exact kill5_e31 hP E hd
  · exact kill5_e37 hP E hd
  · exact ke43 hP E hd
  · exact ke61 hP E hd
  · exact ke67 hP E hd
  · exact ke73 hP E hd
  · exact ke79 hP E hd
  · exact ke97 hP E hd
  · exact ke103 hP E hd
  · exact ke109 hP E hd
  · exact ke127 hP E hd
  · exact ke139 hP E hd
  · exact ke151 hP E hd
  · exact ke157 hP E hd
  · exact ke163 hP E hd
  · exact ke181 hP E hd
  · exact ke193 hP E hd
  · exact ke199 hP E hd
  · exact ke211 hP E hd
  · exact ke223 hP E hd
  · exact ke229 hP E hd
  · exact ke241 hP E hd
  · exact ke271 hP E hd
  · exact ke277 hP E hd
  · exact ke283 hP E hd
