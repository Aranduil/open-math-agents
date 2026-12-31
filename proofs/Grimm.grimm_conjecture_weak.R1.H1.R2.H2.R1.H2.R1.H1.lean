import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Grimm.grimm_conjecture_weak.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R2.H2.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/Grimm.grimm_conjecture_weak.R1.H1.R2.H2.R1.H1.lean
-- Credit: @para1lel

private def stripOne (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % p == 0 then stripOne p fuel (m / p) else m

private lemma stripOne_spec (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel m, 0 < m → m ≤ fuel →
      stripOne p fuel m ∣ m ∧ 0 < stripOne p fuel m ∧ ¬ p ∣ stripOne p fuel m := by
  intro fuel
  induction fuel with
  | zero => intro m hm hle; omega
  | succ fuel ih =>
    intro m hm hle
    simp only [stripOne]
    by_cases hdiv : (m % p == 0) = true
    · rw [if_pos hdiv]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hlt : m / p < m := Nat.div_lt_self hm (by omega)
      have hrec := ih (m / p) hpos (by omega)
      exact ⟨dvd_trans hrec.1 (Nat.div_dvd_of_dvd hdvd), hrec.2.1, hrec.2.2⟩
    · rw [if_neg hdiv]
      have hndvd : ¬ p ∣ m := fun hd => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      exact ⟨dvd_rfl, hm, hndvd⟩

private def stripPrimes : List ℕ → ℕ → ℕ
  | [], m => m
  | p :: ps, m => stripPrimes ps (stripOne p m m)

private lemma stripPrimes_spec :
    ∀ ps m, (∀ p ∈ ps, 2 ≤ p) → 0 < m →
      stripPrimes ps m ∣ m ∧ 0 < stripPrimes ps m ∧ ∀ p ∈ ps, ¬ p ∣ stripPrimes ps m
  | [], m, _, hm => ⟨dvd_rfl, hm, by simp⟩
  | p :: ps, m, hge, hm => by
    simp only [stripPrimes]
    have hp2 : 2 ≤ p := hge p (List.mem_cons_self ..)
    have h1 := stripOne_spec p hp2 m m hm le_rfl
    have hrec := stripPrimes_spec ps (stripOne p m m)
      (fun q hq => hge q (List.mem_cons_of_mem p hq)) h1.2.1
    refine ⟨dvd_trans hrec.1 h1.1, hrec.2.1, ?_⟩
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact fun hd => h1.2.2 (dvd_trans hd hrec.1)
    · exact hrec.2.2 q hq'

private def isSmooth18 (m : ℕ) : Bool :=
  stripPrimes [2, 3, 5, 7, 11, 13, 17] m == 1

private lemma prime_lt18_mem :
    ∀ q ∈ List.range 18, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
  decide +kernel

private lemma mem_smooth_imp_isSmooth18 (m b : ℕ) (hb : b ≤ 18)
    (hm : m ∈ Nat.smoothNumbers b) : isSmooth18 m = true := by
  rw [Nat.mem_smoothNumbers] at hm
  have hge : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), 2 ≤ p := by decide
  have hsp := stripPrimes_spec [2, 3, 5, 7, 11, 13, 17] m hge (Nat.pos_of_ne_zero hm.1)
  set r := stripPrimes [2, 3, 5, 7, 11, 13, 17] m
  have hr1 : r = 1 := by
    by_contra hne
    set q := r.minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqr : q ∣ r := Nat.minFac_dvd r
    have hqm : q ∣ m := dvd_trans hqr hsp.1
    have hqb : q < b := hm.2 q ((Nat.mem_primeFactorsList hm.1).mpr ⟨hq, hqm⟩)
    have hq_in : q ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) :=
      prime_lt18_mem q (List.mem_range.mpr (by omega)) hq
    exact hsp.2.2 q hq_in hqr
  unfold isSmooth18
  exact beq_iff_eq.mpr hr1

private def smoothCount (n k : ℕ) : ℕ :=
  ((List.range k).filter fun j => isSmooth18 (n + j)).length

private lemma card_smooth_le (n k : ℕ) (hk : k ≤ 17) :
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      smoothCount n k := by
  have hsub1 :
      Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1)) ⊆
        Finset.univ.filter (fun j : Fin k => isSmooth18 (n + j) = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact mem_smooth_imp_isSmooth18 (n + j) (k + 1) (by omega) hj
  have h1 := Finset.card_le_card hsub1
  set F := Finset.univ.filter (fun j : Fin k => isSmooth18 (n + j) = true)
  set L := (List.range k).filter fun j => isSmooth18 (n + j)
  have hsub2 : F.map Fin.valEmbedding ⊆ L.toFinset := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨j.isLt, hj⟩
  have h2 : F.card ≤ L.toFinset.card := by
    rw [← Finset.card_map Fin.valEmbedding]
    exact Finset.card_le_card hsub2
  exact le_trans (le_trans h1 h2) (List.toFinset_card_le L)

private def primes601 : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
   499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

private lemma primes601_prime : ∀ p ∈ primes601, p.Prime := by decide +kernel

private def compStarts : List ℕ :=
  [318, 319, 320, 321, 322, 323, 338, 339, 410, 411, 422, 423, 468, 469, 470, 471,
   510, 511, 512, 513, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 548, 549,
   578, 579]

private lemma mem_compStarts_or_prime_in_8 :
    ∀ d ∈ List.range 300,
      301 + d ∈ compStarts ∨
      (primes601.any fun p => decide (301 + d ≤ p) && decide (p < 301 + d + 8)) = true := by
  decide +kernel

private lemma has_prime_in_18 :
    ∀ n ∈ compStarts,
      (primes601.any fun p => decide (n ≤ p) && decide (p < n + 18)) = true := by
  decide +kernel

private def piSmall (k : ℕ) : ℕ :=
  if k < 11 then 4 else if k < 13 then 5 else if k < 17 then 6 else 7

private lemma piSmall_le_primeCounting (k : ℕ) (hk8 : 8 ≤ k) (hk17 : k ≤ 17) :
    piSmall k ≤ Nat.primeCounting k := by
  interval_cases k <;> decide +kernel

private lemma smooth_le_piSmall :
    ∀ n ∈ compStarts, ∀ dk ∈ List.range 10,
      smoothCount n (8 + dk) ≤ piSmall (8 + dk) := by
  decide +kernel

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n k hn_gt hn_le hk8 _ _ _ _ _ _ _ hcomp
  have hn_mem : n ∈ compStarts := by
    have hdisj := mem_compStarts_or_prime_in_8 (n - 301) (List.mem_range.mpr (by omega))
    have hadd : 301 + (n - 301) = n := by omega
    rw [hadd] at hdisj
    rcases hdisj with hmem | hany
    · exact hmem
    · exfalso
      rw [List.any_eq_true] at hany
      rcases hany with ⟨p, hp_mem, hp_cond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
      have hnotp := (hcomp ⟨p - n, by omega⟩).2
      have haddp : n + (p - n) = p := by omega
      rw [haddp] at hnotp
      exact hnotp (primes601_prime p hp_mem)
  have hk17 : k ≤ 17 := by
    by_contra hk18
    have hany := has_prime_in_18 n hn_mem
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    have hnotp := (hcomp ⟨p - n, by omega⟩).2
    have haddp : n + (p - n) = p := by omega
    rw [haddp] at hnotp
    exact hnotp (primes601_prime p hp_mem)
  have h1 := card_smooth_le n k hk17
  have h2 := smooth_le_piSmall n hn_mem (k - 8) (List.mem_range.mpr (by omega))
  have haddk : 8 + (k - 8) = k := by omega
  rw [haddk] at h2
  have h3 := piSmall_le_primeCounting k hk8 hk17
  omega
