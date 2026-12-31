-- Credit: @ApolloLaboratory
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
  (zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
  (dvd_pow_add_one sieve_triple_unlisted)

theorem pne {p q e x : ℕ} {a : ZMod p} (he : (p - 1) / q = e := by norm_num)
    (h2 : a ^ e = ((x : ℕ) : ZMod p) := by (push_cast; reduce_mod_char)) (hx : x % p ≠ 1 % p := by norm_num) :
    a ^ ((p - 1) / q) ≠ 1 := by
  rw [he, h2]; exact zmod_ne_one hx

private theorem prime_69625553 : Nat.Prime 69625553 := by
  refine lucas_primality 69625553 (3 : ZMod 69625553) ?_ (fun q hq hd => ?_)
  · rw [show 69625553 - 1 = 69625552 from by norm_num]; reduce_mod_char
  · have e : 69625553 - 1 = [2 ^ 4, 1499 ^ 1, 2903 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 34812776) (x := 69625552)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 46448) (x := 50815647)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 23984) (x := 12463361)

private theorem prime_565448994286883713 : Nat.Prime 565448994286883713 := by
  refine lucas_primality 565448994286883713 (7 : ZMod 565448994286883713) ?_ (fun q hq hd => ?_)
  · rw [show 565448994286883713 - 1 = 565448994286883712 from by norm_num]; reduce_mod_char
  · have e : 565448994286883713 - 1 = [2 ^ 7, 3 ^ 5, 261101 ^ 1, 69625553 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 2 = 282724497143441856 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 282724497143441856 =
          ((565448994286883712 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 3 = 188482998095627904 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 188482998095627904 =
          ((138332154473830663 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 261101 = 2165633200512 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 2165633200512 =
          ((136302683832398018 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_69625553).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 69625553 = 8121285504 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 8121285504 =
          ((273645115400140310 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS _ _ _ _ _ _ _ _ _ _ hSmall _ _ _ hm hwEx _ _ hP8 _
  obtain ⟨w, _, _, hw_hi, hS_eq⟩ := hwEx
  have hdP : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans hm
  have hne : n.factorization 274177 % (2 * 8) ≠ 8 :=
    sieve_triple_unlisted (d := 8) hn hS hSmall hw_hi hS_eq (by norm_num) hdP
      prime_565448994286883713 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
      (r := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact False.elim (hne hP8)
