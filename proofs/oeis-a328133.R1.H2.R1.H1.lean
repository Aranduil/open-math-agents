import OMAReductions.R_oeis_a328133_R1_H2_R1

-- 540 <= m <= 840: esigma is evaluated by a checked computable version (trial division),
-- a kernel scan shows only m = 540 has esigma(esigma m) = 4m, and 540 is Zumkeller via the divisor subset {540, 270, 30}.
namespace OMA.A328133Low
open OMA.S_oeis_a328133
def vp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m ≠ 0 ∧ m % p = 0 then vp p f (m / p) + 1 else 0

lemma vp_eq (p : ℕ) (hp : p.Prime) : ∀ f m, m ≤ f → vp p f m = m.factorization p := by
  intro f
  induction f with
  | zero => intro m hm; obtain rfl : m = 0 := by omega
            simp [vp]
  | succ f ih =>
    intro m hm
    simp only [vp]
    split_ifs with h
    · obtain ⟨hm0, hd⟩ := h
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have hk : m / p ≠ 0 := by
        intro h0; rcases Nat.div_eq_zero_iff.mp h0 with h | h
        · exact hp.ne_zero h
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) (by omega)
      have hle : m / p ≤ f := by
        have : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
        omega
      rw [ih _ hle]
      conv_rhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [Nat.factorization_mul hp.ne_zero hk]
      simp [hp.factorization_self]
      ring
    · rcases not_and_or.mp h with h | h
      · push Not at h; subst h; simp
      · have : ¬ p ∣ m := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
        rw [Nat.factorization_eq_zero_of_not_dvd this]

def primeB (p : ℕ) : Bool := 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

lemma primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt]
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hd => ?_⟩
    rcases h m hm with h1 | h1
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [Nat.zero_dvd] at hd; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · left; exact hd2
    · right; intro hmod
      have := h d hd (Nat.dvd_of_mod_eq_zero hmod)
      omega

def PL (m : ℕ) : List ℕ := (List.range (m+1)).filter (fun p => m % p == 0 && primeB p)

def G (p e : ℕ) : ℕ := ∑ b ∈ e.divisors, p ^ b

def esB (m : ℕ) : ℕ := ((PL m).map (fun p => G p (vp p m m))).prod

lemma esigma_eq (m : ℕ) (hm : m ≠ 0) : esigma m = esB m := by
  have hPF : m.primeFactors = (PL m).toFinset := by
    ext p
    simp only [PL, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, primeB_iff, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd),
        Nat.mod_eq_zero_of_dvd hd, hp⟩
    · rintro ⟨_, hd, hp⟩
      exact ⟨hp, Nat.dvd_of_mod_eq_zero hd, hm⟩
  have hnd : (PL m).Nodup := (List.nodup_range).filter _
  unfold esigma esB
  rw [Finsupp.prod, Nat.support_factorization, hPF, List.prod_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpp : p.Prime := by
    simp only [PL, List.mem_filter, Bool.and_eq_true, primeB_iff] at hp
    exact hp.2.2
  simp only [G]
  rw [vp_eq p hpp m m le_rfl]

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c+1 => (esB (esB lo) != 4 * lo || lo == 540) && chk (lo+1) c

lemma chk_sound : ∀ c lo, chk lo c = true → ∀ i < c,
    (esB (esB (lo+i)) != 4 * (lo+i) || lo + i == 540) = true := by
  intro c
  induction c with
  | zero => intro lo _ i hi; omega
  | succ c ih =>
    intro lo h i hi
    simp only [chk, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (lo+1) h.2 i (by omega)
      rwa [show lo + 1 + i = lo + (i + 1) by omega] at this

set_option maxHeartbeats 4000000 in
theorem key : ∀ m : ℕ, 540 ≤ m → m ≤ 840 → esigma (esigma m) = 4 * m → IsZumkeller m := by
  have hc : chk 540 301 = true := by decide +kernel
  intro m h1 h2 he
  have h := chk_sound 301 540 hc (m - 540) (by omega)
  rw [show 540 + (m - 540) = m by omega] at h
  have hm0 : m ≠ 0 := by omega
  have he0 : esigma m ≠ 0 := by
    intro h0; rw [h0] at he; simp [esigma] at he; omega
  rw [esigma_eq m hm0] at he he0
  rw [esigma_eq _ he0] at he
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd he h
  · subst h
    refine ⟨{540, 270, 30}, ?_, ?_⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      rcases hd with rfl | rfl | rfl <;> norm_num
    · decide +kernel
end OMA.A328133Low

theorem OMA.solution : OMA.R_oeis_a328133_R1_H2_R1.H1 := OMA.A328133Low.key
