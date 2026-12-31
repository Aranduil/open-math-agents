import OMAReductions.R_mo_152946_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_152946_R2_H2_R1_H1

open OMA.S_mo_152946 (f)
open scoped BigOperators

private theorem f_zero : f 0 = 1 := by
  simp [f]

private theorem f_one : f 1 = 1 := by
  simp [f]

private theorem f_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) : f (a * b) = f a * f b := by
  unfold f
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hpnb : p ∉ b.primeFactors := Finset.disjoint_left.mp hab.disjoint_primeFactors hp
    have hbz : b.factorization p = 0 := by
      rw [← Nat.support_factorization] at hpnb
      exact Finsupp.notMem_support_iff.mp hpnb
    rw [Nat.factorization_mul_apply_of_coprime hab, hbz, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hpna : p ∉ a.primeFactors := Finset.disjoint_right.mp hab.disjoint_primeFactors hp
    have haz : a.factorization p = 0 := by
      rw [← Nat.support_factorization] at hpna
      exact Finsupp.notMem_support_iff.mp hpna
    rw [Nat.factorization_mul_apply_of_coprime hab, haz, zero_add]

private theorem f_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    f (p ^ k) = if k = 0 then 1 else k * p ^ (k - 1) := by
  cases k with
  | zero =>
      simpa using f_one
  | succ k =>
      unfold f
      rw [Nat.primeFactors_pow_succ, hp.primeFactors, Finset.prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same]
      simp

private theorem f_prod_pow {L : List ℕ} (hprime : ∀ p ∈ L, p.Prime) (hnodup : L.Nodup)
    (e : ℕ → ℕ) :
    f ((L.map (fun p => p ^ e p)).prod) =
      (L.map (fun p => if e p == 0 then 1 else e p * p ^ (e p - 1))).prod := by
  induction L with
  | nil =>
      simp [f_one]
  | cons p L' ih =>
      have hp : p.Prime := hprime p List.mem_cons_self
      have hprime' : ∀ q ∈ L', q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
      obtain ⟨hpnot, hnodup'⟩ := List.nodup_cons.mp hnodup
      have hcop : (p ^ e p).Coprime ((L'.map (fun q => q ^ e q)).prod) := by
        rw [Nat.coprime_list_prod_right_iff]
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have hne : p ≠ q := fun h => hpnot (h ▸ hq)
        exact ((Nat.coprime_primes hp (hprime' q hq)).mpr hne).pow (e p) (e q)
      simp only [List.map_cons, List.prod_cons]
      rw [f_mul_of_coprime hcop, f_prime_pow hp (e p), ih hprime' hnodup']
      by_cases h0 : e p = 0 <;> simp [h0]

private def noDivFrom : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, d, p => (p % d != 0) && noDivFrom k (d + 1) p

private theorem noDivFrom_sound :
    ∀ k d p : ℕ, noDivFrom k d p = true → ∀ m : ℕ, d ≤ m → m < d + k → ¬ (m ∣ p)
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, d, p, h, m, h1, h2 => by
      simp only [noDivFrom, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      by_cases hmd : m = d
      · subst hmd
        intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivFrom_sound k (d + 1) p h.2 m (by omega) (by omega)

private def isPrimeB (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivFrom (p - 2) 2 p

private theorem isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true] at h
  have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h.1
  refine Nat.prime_def_lt'.mpr ⟨hp2, ?_⟩
  intro m hm2 hmp
  exact noDivFrom_sound (p - 2) 2 p h.2 m hm2 (by omega)

private def notMemB : ℕ → List ℕ → Bool
  | _, [] => true
  | x, y :: ys => (x != y) && notMemB x ys

private theorem notMemB_sound {x : ℕ} : ∀ {L : List ℕ}, notMemB x L = true → x ∉ L
  | [], _ => List.not_mem_nil
  | y :: ys, h => by
      simp only [notMemB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [List.mem_cons, not_or]
      exact ⟨h.1, notMemB_sound h.2⟩

private def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => notMemB x xs && nodupB xs

private theorem nodupB_sound : ∀ {L : List ℕ}, nodupB L = true → L.Nodup
  | [], _ => by simp
  | x :: xs, h => by
      simp only [nodupB, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨notMemB_sound h.1, nodupB_sound h.2⟩

private def memB : ℕ → List ℕ → Bool
  | _, [] => false
  | x, y :: ys => (x == y) || memB x ys

private theorem memB_sound {x : ℕ} : ∀ {L : List ℕ}, memB x L = true → x ∈ L
  | [], h => by simp [memB] at h
  | y :: ys, h => by
      simp only [memB, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (memB_sound h')

private def allB (g : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => g x && allB g xs

private theorem allB_sound {g : ℕ → Bool} :
    ∀ {L : List ℕ}, allB g L = true → ∀ x ∈ L, g x = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
      simp only [allB, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact allB_sound h.2 x hx'

private def rangeFrom : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, k + 1 => a :: rangeFrom (a + 1) k

private theorem mem_rangeFrom :
    ∀ k a x : ℕ, a ≤ x → x < a + k → x ∈ rangeFrom a k
  | 0, _, _, h1, h2 => by omega
  | k + 1, a, x, h1, h2 => by
      by_cases hax : x = a
      · subst hax
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_rangeFrom k (a + 1) x (by omega) (by omega))

private def primes62 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def valFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, m => if m % p == 0 then 1 + valFuel fuel p (m / p) else 0

private def chunk0 : List ℕ := rangeFrom 0 60
private def chunk1 : List ℕ := rangeFrom 60 60
private def chunk2 : List ℕ := rangeFrom 120 60
private def chunk3 : List ℕ := rangeFrom 180 60
private def chunk4 : List ℕ := rangeFrom 240 61
private def chunk5 : List ℕ := [324, 405, 432, 448, 480, 864, 1024, 2160, 5120]

private def ulist : List ℕ :=
  chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ chunk5))))

private def rebuildVal (m : ℕ) : ℕ :=
  (primes62.map (fun p => p ^ valFuel 13 p m)).prod

private def stepVal (m : ℕ) : ℕ :=
  (primes62.map (fun p =>
    let k := valFuel 13 p m
    if k == 0 then 1 else k * p ^ (k - 1))).prod

private def checkOne (m : ℕ) : Bool :=
  Nat.ble m 5120 &&
    if m == 0 then memB 1 ulist
    else (rebuildVal m == m) && memB (stepVal m) ulist

private theorem check_primes : allB isPrimeB primes62 = true := by decide +kernel
private theorem check_nodup : nodupB primes62 = true := by decide +kernel
private theorem check_c0 : allB checkOne chunk0 = true := by decide +kernel
private theorem check_c1 : allB checkOne chunk1 = true := by decide +kernel
private theorem check_c2 : allB checkOne chunk2 = true := by decide +kernel
private theorem check_c3 : allB checkOne chunk3 = true := by decide +kernel
private theorem check_c4 : allB checkOne chunk4 = true := by decide +kernel
private theorem check_c5 : allB checkOne chunk5 = true := by decide +kernel

private theorem checkOne_of_mem {m : ℕ} (hm : m ∈ ulist) : checkOne m = true := by
  simp only [ulist, List.mem_append] at hm
  rcases hm with h | h | h | h | h | h
  · exact allB_sound check_c0 m h
  · exact allB_sound check_c1 m h
  · exact allB_sound check_c2 m h
  · exact allB_sound check_c3 m h
  · exact allB_sound check_c4 m h
  · exact allB_sound check_c5 m h

private theorem le_and_step_of_mem {m : ℕ} (hm : m ∈ ulist) :
    m ≤ 5120 ∧ f m ∈ ulist := by
  have hc := checkOne_of_mem hm
  simp only [checkOne, Bool.and_eq_true] at hc
  refine ⟨Nat.le_of_ble_eq_true hc.1, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    simp only [beq_self_eq_true, ↓reduceIte] at hc
    rw [f_zero]
    exact memB_sound hc.2
  · have hne : (m == 0) = false := beq_false_of_ne hm0
    rw [hne] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
    have hprimes : ∀ p ∈ primes62, p.Prime :=
      fun p hp => isPrimeB_sound (allB_sound check_primes p hp)
    have hnodup : primes62.Nodup := nodupB_sound check_nodup
    have hfeq : f (rebuildVal m) = stepVal m :=
      f_prod_pow hprimes hnodup (fun p => valFuel 13 p m)
    rw [hc.2.1] at hfeq
    rw [hfeq]
    exact memB_sound hc.2.2

private theorem mem_ulist_of_le_300 {n : ℕ} (hn : n ≤ 300) : n ∈ ulist := by
  simp only [ulist, List.mem_append]
  by_cases h0 : n < 60
  · exact Or.inl (mem_rangeFrom 60 0 n (Nat.zero_le n) h0)
  · by_cases h1 : n < 120
    · exact Or.inr (Or.inl (mem_rangeFrom 60 60 n (by omega) h1))
    · by_cases h2 : n < 180
      · exact Or.inr (Or.inr (Or.inl (mem_rangeFrom 60 120 n (by omega) h2)))
      · by_cases h3 : n < 240
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_rangeFrom 60 180 n (by omega) h3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_rangeFrom 61 240 n (by omega) (by omega))))))

private theorem iter_mem_ulist {n : ℕ} (hn : n ∈ ulist) : ∀ k : ℕ, f^[k] n ∈ ulist
  | 0 => hn
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (le_and_step_of_mem (iter_mem_ulist hn k)).2

theorem prove_target : OMA.R_mo_152946_R2_H2_R1.H1 := by
  intro n hn _
  refine ⟨Finset.range 5121, ?_⟩
  intro k p hp
  have hmem : f^[k] n ∈ ulist := iter_mem_ulist (mem_ulist_of_le_300 hn) k
  have hle : f^[k] n ≤ 5120 := (le_and_step_of_mem hmem).1
  have hple : p ≤ f^[k] n := Nat.le_of_mem_primeFactors hp
  exact Finset.mem_range.mpr (by omega)

end OMA.P_mo_152946_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_152946_R2_H2_R1.H1 := by
  exact OMA.P_mo_152946_R2_H2_R1_H1.prove_target
