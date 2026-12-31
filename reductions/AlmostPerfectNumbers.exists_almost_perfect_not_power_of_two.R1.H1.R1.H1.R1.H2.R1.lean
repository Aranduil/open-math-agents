import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1

-- Credit: @seanm27lol
/- For N = 2^(a+1) and A = sum of m/p over primes p dividing m, prove
   (N-1) A < m < N A. The first inequality uses the distinct proper
   divisors m/p. For the second we cover each proper divisor d by a
   prime p dividing m/d. For each p the map d ↦ pd is injective into
   the divisors of m other than 1. Hence m times the sum of proper
   divisors is at most A times (sigma(m)-1). Oddness removes equality.
   These bounds depend only on the prime support after division by m.
   With three primes, omitting 5 and 7 bounds A/m above by
   1/11 + 2/13 = 35/143, contradicting the strict lower bound 1/4.
   Both cases remain as hypotheses in this reduction.
   For related computational bounds on three primes, see I. Shnoudi,
   On the Almost Perfect Number Conjecture, doi:10.5281/zenodo.23674490. -/

open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    m.primeFactors.card = 3 →
    let N : ℕ := 4
    let A := ∑ p ∈ m.primeFactors, m / p
    (N - 1) * A < m → m < N * A →
    (∀ p ∈ m.primeFactors, N ≤ p) →
    (5 ∣ m ∨ 7 ∣ m) →
    1 + (N - 1) * σ 1 m ≠ N * m

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    4 ≤ m.primeFactors.card →
    let N : ℕ := 4
    let A := ∑ p ∈ m.primeFactors, m / p
    (N - 1) * A < m → m < N * A →
    (∀ p ∈ m.primeFactors, N ≤ p) →
    (∃ p ∈ m.primeFactors, p < m.primeFactors.card * N) →
    1 + (N - 1) * σ 1 m ≠ N * m

lemma ap_upper {m : ℕ} (hm : 1 < m) :
    (∑ p ∈ m.primeFactors, m / p) ≤ ∑ d ∈ m.properDivisors, d := by
  have hm0 : 0 < m := by omega
  have hsub : m.primeFactors.image (fun p => m / p) ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpri,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdiv, Nat.div_lt_self hm0 hpri.one_lt⟩
  have hinj : Set.InjOn (fun p => m / p) (m.primeFactors : Set ℕ) := by
    intro p hp q hq he
    change m / p = m / q at he
    have hp' := (Nat.mem_primeFactors.mp hp).2.1
    have hq' := (Nat.mem_primeFactors.mp hq).2.1
    apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hm0 hp') (Nat.mem_primeFactors.mp hp).1.pos)
    rw [Nat.div_mul_cancel hp', he, Nat.div_mul_cancel hq']
  rw [← Finset.sum_image (f := fun t => t) hinj]
  exact Finset.sum_le_sum_of_subset hsub

lemma ap_cover {m : ℕ} (hm : 1 < m) :
    m * (∑ d ∈ m.properDivisors, d) ≤
      (∑ p ∈ m.primeFactors, m / p) * (∑ d ∈ m.divisors.erase 1, d) := by
  have hm0 : m ≠ 0 := by omega
  let F := fun (d p : ℕ) => if p*d ∣ m then m*d else 0
  have hcover (d : ℕ) (hd : d ∈ m.properDivisors) :
      m*d ≤ ∑ p ∈ m.primeFactors, F d p := by
    obtain ⟨k,hk,hdk⟩ := (Nat.mem_properDivisors_iff_exists hm0).mp hd
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hpd : p*d ∣ m := by rw [hdk, Nat.mul_comm d k]; exact Nat.mul_dvd_mul hpk (dvd_refl d)
    have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_mul_right p d) hpd,hm0⟩
    simpa [F,hpd] using Finset.single_le_sum (f := F d) (fun i _ => Nat.zero_le _) hpm
  have hpart (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∑ d ∈ m.properDivisors, F d p) ≤ (m / p) * (∑ d ∈ m.divisors.erase 1, d) := by
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    let S := m.properDivisors.filter (fun d => p*d ∣ m)
    have hsub : S.image (fun d => p*d) ⊆ m.divisors.erase 1 := by
      intro x hx
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hd1,hd2⟩ := Finset.mem_filter.mp hd
      have hd0 := Nat.pos_of_mem_properDivisors hd1
      have hlt := Nat.mul_le_mul_left p hd0
      have hp1 := hpr.one_lt
      exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hd2,hm0⟩⟩
    have hinj : Set.InjOn (fun d => p*d) (S : Set ℕ) := by
      intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_left hpr.pos he
    calc
      _ = ∑ d ∈ S, m*d := by simp only [F,S,Finset.sum_filter]
      _ = (m/p) * ∑ x ∈ S.image (fun d => p*d), x := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Nat.mul_assoc, Nat.div_mul_cancel hdiv]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_le_sum hcover).trans (by rw [Finset.sum_comm]; exact Finset.sum_le_sum hpart)

lemma ap_bounds {m a : ℕ} (hm : 1 < m) (ho : Odd m)
    (h : 1 + (2 ^ (a+1) - 1) * σ 1 m = 2 * (2 ^ a * m)) :
    let A := ∑ p ∈ m.primeFactors, m / p
    (2 ^ (a+1) - 1) * A < m ∧ m < 2 ^ (a+1) * A := by
  let A := ∑ p ∈ m.primeFactors, m / p
  let S := ∑ d ∈ m.properDivisors, d
  let T := ∑ d ∈ m.divisors.erase 1, d
  let N := 2 ^ (a+1)
  have e : T + 1 = S + m := by
    have hmem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    exact (Finset.sum_erase_add _ (fun d => d) hmem).trans Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hs : 0 < S := by
    refine Nat.lt_of_lt_of_le Nat.zero_lt_one ?_
    exact Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)
  have ht : 1 + (N-1)*S = m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      show 2 * (2 ^ a * m) = 2 ^ (a+1) * m by rw [pow_succ]; ring] at h
    change 1 + (N-1) * (S + m) = N * m at h
    have eN : N-1+1=N := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [Nat.mul_add, ← eN] at h
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at h
    omega
  have hT : T = N*S := by
    have eN : N-1+1=N := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [← eN, Nat.add_mul, Nat.one_mul]
    omega
  have hA : A ≤ S := ap_upper hm
  have hB : m * S ≤ A * T := ap_cover hm
  have hle : m ≤ N * A := by
    rw [hT, ← Nat.mul_assoc, Nat.mul_comm A N] at hB
    exact Nat.le_of_mul_le_mul_right hB hs
  have hne : m ≠ N * A := by
    intro heq
    have h2 : 2 ∣ m := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a + 1 ≠ 0)) _
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hA) (by omega : (N-1)*S < m), lt_of_le_of_ne hle hne⟩

lemma ap_prime_bounds {m N : ℕ}
    (hb : (N - 1) * (∑ p ∈ m.primeFactors, m / p) < m ∧
       m < N * (∑ p ∈ m.primeFactors, m / p)) :
    (∀ p ∈ m.primeFactors, N ≤ p) ∧
    (∃ p ∈ m.primeFactors, p < m.primeFactors.card * N) := by
  constructor
  · intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hle := Finset.single_le_sum (s := m.primeFactors) (f := fun q => m / q)
      (fun _ _ => Nat.zero_le _) hp
    have hlo : (N-1) * (m/p) < m := lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hb.1
    have hlt : (N-1) * (m/p) < p * (m/p) := by rwa [Nat.mul_div_cancel' hd]
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra! h
    have hle : m.primeFactors.card * N * (∑ p ∈ m.primeFactors, m / p) ≤ m.primeFactors.card * m := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _p ∈ m.primeFactors, m := by
          apply Finset.sum_le_sum
          intro p hp
          exact (Nat.mul_le_mul_right _ (h p hp)).trans_eq
            (Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1)
        _ = _ := by simp
    have hpos : 0 < m.primeFactors.card := by
      by_contra! hzero
      have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
      simpa [hempty] using hb.2
    rw [Nat.mul_assoc] at hle
    exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left hb.2 hpos)

lemma ap_three {m : ℕ} (hc : m.primeFactors.card = 3)
    (hl : ∀ p ∈ m.primeFactors, 4 ≤ p)
    (hb : m < 4 * ∑ p ∈ m.primeFactors, m / p) :
    5 ∣ m ∨ 7 ∣ m := by
  by_contra! h
  have big (p : ℕ) (hp : p ∈ m.primeFactors) : p = 11 ∨ 13 ≤ p := by
    have hm := hl p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases hh : 13 ≤ p
    · exact Or.inr hh
    have h5 : p ≠ 5 := by rintro rfl; exact h.1 hdiv
    have h7 : p ≠ 7 := by rintro rfl; exact h.2 hdiv
    have hc' : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 11 := by omega
    rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | (exfalso; revert hpr; decide)
  have hcut : 143 * (∑ p ∈ m.primeFactors, m/p) ≤ 35*m := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ m.primeFactors, (11*m + (if p = 11 then 2*m else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1
        rcases big p hp with rfl|hge
        · rw [if_pos rfl]; omega
        · rw [if_neg (by omega : p ≠ 11)]
          have hle := Nat.mul_le_mul_right (m/p) hge
          rw [he] at hle
          omega
      _ ≤ 35*m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, Finset.sum_ite_eq']
        split <;> omega
  omega

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m ho hm hs hc heq
  have hb := ap_bounds (a := 1) hm ho heq
  obtain ⟨hl, hu⟩ := ap_prime_bounds hb
  have hfinal : 1 + (2 ^ (1+1) - 1) * σ 1 m = 2 ^ (1+1) * m := by
    rw [heq, pow_succ (2 : ℕ) 1]
    ring
  by_cases he : m.primeFactors.card = 3
  · exact h1 m ho hm hs he hb.1 hb.2 hl (ap_three he hl hb.2) hfinal
  · exact h2 m ho hm hs (by omega) hb.1 hb.2 hl hu hfinal

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1
