import OMAStatements.S_oeis_a399797_c2
import Mathlib

/-!
For the first conjecture in OEIS A399797 by Chen Honghao.
Any bad tail has a minimum p that begins a prime chain of length at least nine.
Periods and distinct starts are treated separately, using a density bound for visits.
-/

namespace OMA.R_oeis_a399797_c2_R1
open OMA.S_oeis_a399797_c2

private theorem fold_spec (n : ℕ) (l : List ℕ)
    (hl : ∀ i ∈ l, 0 < i) (a b : ℕ) (hab : a*b = n) :
    let r := l.foldl (fun best d => if n % d = 0 then min best (d + n / d) else best) (a+b)
    (∃ x y, x*y = n ∧ r = x+y) ∧ r ≤ a+b ∧
      ∀ i ∈ l, n % i = 0 → r ≤ i + n/i := by
  induction l generalizing a b with
  | nil => exact ⟨⟨a,b,hab,rfl⟩,le_rfl,by simp⟩
  | cons d l ih =>
    have h := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hd
    · have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      rcases le_total (a+b) (d+n/d) with hle|hle
      · rw [min_eq_left hle]
        obtain ⟨e,hl',hf⟩ := h a b hab
        refine ⟨e,hl',?_⟩
        rintro i (rfl|hi) hdiv
        · exact hl'.trans hle
        · exact hf i hi hdiv
      · rw [min_eq_right hle]
        obtain ⟨e,hl',hf⟩ := h d (n/d) hmul
        refine ⟨e,hl'.trans hle,?_⟩
        rintro i (rfl|hi) hdiv
        · exact hl'
        · exact hf i hi hdiv
    · obtain ⟨e,hl',hf⟩ := h a b hab
      refine ⟨e,hl',?_⟩
      rintro i (rfl|hi) hdiv
      · contradiction
      · exact hf i hi hdiv

theorem pair_spec (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    (∃ x y, 2 ≤ x ∧ 2 ≤ y ∧ x*y = n ∧ step 2 n = x+y) ∧
    ∀ a b, a*b = n → step 2 n ≤ a+b := by
  have pos : ∀ a b : ℕ, a*b = n → 0 < a ∧ 0 < b := by
    intro a b h
    constructor
    · by_contra! ha
      rw [show a = 0 by omega, zero_mul] at h
      omega
    · by_contra! hb
      rw [show b = 0 by omega, mul_zero] at h
      omega
  have h := fold_spec n (List.range' 1 n)
    (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hi
      omega) n 1 (mul_one n)
  rw [step, if_neg hc]
  obtain ⟨⟨x,y,hxy,he⟩,_,hs⟩ := h
  have bound : ∀ a b, a*b = n → minFactorSum n ≤ a+b := by
    intro a b hab
    obtain ⟨ha,hb⟩ := pos a b hab
    have han : a ≤ n := by nlinarith
    have hmem : a ∈ List.range' 1 n := List.mem_range'.mpr ⟨a-1,by omega,by omega⟩
    have hb' : n / a = b := by rw [← hab, Nat.mul_div_cancel_left _ ha]
    simpa only [minFactorSum, hb'] using hs a hmem (Nat.mod_eq_zero_of_dvd ⟨b,hab.symm⟩)
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all only [zero_mul,one_mul] <;> omega
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all only [mul_zero,mul_one] <;> omega
  have hle : x+y ≤ a+b := he.ge.trans (bound a b hab)
  have hlt : x+y ≤ n := by nlinarith [Nat.mul_le_mul_right b ha2, Nat.mul_le_mul_left a hb2]
  obtain ⟨hx,hy⟩ := pos x y hxy
  refine ⟨⟨x,y,?_,?_,hxy,he⟩,bound⟩
  · by_contra! h
    obtain rfl : x = 1 := by omega
    rw [one_mul] at hxy
    omega
  · by_contra! h
    obtain rfl : y = 1 := by omega
    rw [mul_one] at hxy
    omega

theorem pair_mod (x y : ℕ) (h : x*y % 24 = 23) : (x+y) % 24 = 0 := by
  have small : ∀ i j : Fin 24, i.val*j.val % 24 = 23 → (i.val+j.val) % 24 = 0 := by
    decide +kernel
  rw [Nat.mul_mod] at h
  rw [Nat.add_mod]
  exact small ⟨_,Nat.mod_lt x (by decide : 0 < 24)⟩ ⟨_,Nat.mod_lt y (by decide : 0 < 24)⟩ h

theorem desc_comp (n : ℕ) (hn : 5 ≤ n) (hc : ¬ n.Prime) :
    4 ≤ step 2 n ∧ step 2 n < n := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := (pair_spec n (by omega) hc).1
  rcases eq_or_lt_of_le hx with e|e
  · subst x
    omega
  · constructor
    · omega
    · have h₁ := Nat.mul_le_mul_right y (show 3 ≤ x by omega)
      have h₂ := Nat.mul_le_mul_left x hy
      nlinarith

private theorem scale_bound {x y b : ℕ} (hx : b ≤ x) (hy : b ≤ y) :
    b*(x+y) ≤ x*y+b*b := by
  nlinarith [Nat.mul_le_mul_left (x-b) hy, Nat.sub_mul x b y, Nat.sub_mul x b b,
    Nat.mul_le_mul_right y hx,Nat.mul_le_mul_right b hx]

theorem compressed (q b d : ℕ) (hq : 5 ≤ q) (hc : ¬ q.Prime)
    (small : ∀ i, 2 ≤ i → i ∣ q → b ≤ i) (hd : 2 ≤ d)
    (hdiv : d ∣ step 2 q) (big : d < step 2 q) :
    4 ≤ step 2 (step 2 q) ∧
    b*d*step 2 (step 2 q) ≤ q + b*b + b*d*d := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := (pair_spec q (by omega) hc).1
  have he' : b*step 2 q ≤ q + b*b := by
    rw [he, ← hxy]
    exact scale_bound (small x hx ⟨y,hxy.symm⟩) (small y hy ⟨x,hxy.symm.trans (Nat.mul_comm x y)⟩)
  have hc' := Nat.not_prime_of_dvd_of_lt hdiv hd big
  obtain ⟨z,hz⟩ := hdiv
  have h := (pair_spec (step 2 q) (by omega) hc')
  obtain ⟨u,v,hu,hv,_,huv⟩ := h.1
  have hle := Nat.mul_le_mul_left (b*d) (h.2 d z hz.symm)
  constructor
  · omega
  · rw [hz] at he'
    nlinarith only [hle,he']

private theorem avoid (q d : ℕ) (h : q.Prime) (hd : 2 ≤ d) (hlt : d < q) :
    ¬ d ∣ q := fun hh => (Nat.not_prime_of_dvd_of_lt hh hd hlt) h

theorem travel {p q k : ℕ} (H : ∀ i ≤ k+1, p ≤ (step 2)^[i] q) (h : q.Prime) :
    ∀ i ≤ k, p ≤ (step 2)^[i] (2*q+1) := by
  intro i hi
  have he : step 2 q = 2*q+1 := by rw [step, if_pos h]
  rw [← he, ← Function.iterate_succ_apply]
  exact H _ (by omega)

private theorem forced {p q b d : ℕ} (hp : 30 ≤ p)
    (H : ∀ i ≤ 2, p ≤ (step 2)^[i] q) (hd : 2 ≤ d) (hdp : d < p)
    (small : ∀ i, 2 ≤ i → i ∣ q → b ≤ i)
    (modu : ∀ x y, x*y = q → d ∣ x+y)
    (bound : q + b*b + b*d*d < b*d*p) : q.Prime := by
  by_contra hc
  have hq : 5 ≤ q := le_trans (by omega : 5 ≤ p) (H 0 (by decide))
  obtain ⟨x,y,_,_,hxy,he⟩ := (pair_spec q (by omega) hc).1
  have hdiv : d ∣ step 2 q := by rw [he]; exact modu x y hxy
  have big : d < step 2 q := lt_of_lt_of_le hdp (H 1 (by decide))
  have he' := (compressed q b d hq hc small hd hdiv big).2
  exact bound.not_ge (le_trans (Nat.mul_le_mul_left (b*d)
    (show p ≤ step 2 (step 2 q) from H 2 (by decide))) he')

private theorem odd_pair {q : ℕ} (hq : ¬ 2 ∣ q) (x y : ℕ) (hxy : x*y = q) :
    2 ∣ x+y := by
  have hx : ¬ 2 ∣ x := fun h => hq (hxy ▸ dvd_mul_of_dvd_left h y)
  have hy : ¬ 2 ∣ y := fun h => hq (hxy ▸ dvd_mul_of_dvd_right h x)
  omega

theorem next4 {p a q : ℕ} (hp : 30 ≤ p) (ha : 30 ≤ a)
    (h : q = 16*a+15) (h₀ : a.Prime) (h₁ : (2*a+1).Prime)
    (_h₂ : (4*a+3).Prime) (_h₃ : (8*a+7).Prime)
    (H : ∀ i ≤ 2, p ≤ (step 2)^[i] q) (bound : q+6457 < 264*p) : q.Prime := by
  have h3 := avoid _ 3 h₀ (by decide) (by omega)
  have h3' := avoid _ 3 h₁ (by decide) (by omega)
  have h5 := avoid _ 5 h₀ (by decide) (by omega)
  have h7 := avoid _ 7 h₁ (by decide) (by omega)
  have ha3 : a%3 = 2 := by
    have := Nat.mod_lt a (by decide : 0 < 3)
    interval_cases r : a%3 <;> omega
  have h24 : q % 24 = 23 := by omega
  apply forced (b:=11) (d:=24) hp H (by decide) (by omega) _ _ bound
  · intro i hi hdiv
    by_contra! hlt
    interval_cases i <;> omega
  · intro x y he
    exact Nat.dvd_of_mod_eq_zero (pair_mod x y (by rwa [he]))

private theorem finite_test :
    ∀ j : Fin 50, let p := 30*j.val + 29
      p.Prime → (2*p+1).Prime → (4*p+3).Prime → (8*p+7).Prime → (16*p+15).Prime → (32*p+31).Prime → (64*p+63).Prime → (128*p+127).Prime → False := by
  rintro ⟨j,hj⟩ p h0 h1 h2 h3 h4 h5 h6 h7
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 119) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 119) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 5759) (by decide) (by decide) h6
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 119) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 299) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 5759) (by decide) (by decide) h5
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 209) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 959) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 539) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 299) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 329) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 5759) (by decide) (by decide) h4
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 779) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 1679) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 899) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 959) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 8159) (by decide) (by decide) h4
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 539) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 1139) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1199) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 629) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2639) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 689) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 5759) (by decide) (by decide) h3
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 749) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 779) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 3239) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 1679) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 869) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 899) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1859) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 959) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 989) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 8159) (by decide) (by decide) h3
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 4199) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1079) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2219) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 1139) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1169) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1199) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 19679) (by decide) (by decide) h4
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 2519) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 5159) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2639) (by decide) (by decide) h1
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 1349) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1379) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 22559) (by decide) (by decide) h4
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 5759) (by decide) (by decide) h2
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1469) (by decide) (by decide) h0
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 5999) (by decide) (by decide) h2

theorem chain9 (p L : ℕ) (hp : 30 ≤ p) (hL : 30 ≤ L) (cut : 99*p ≤ 100*L)
    (H0 : ∀ i ≤ 10, L ≤ (step 2)^[i] p) (h0 : p.Prime) :
    1500 ≤ p ∧ (2*p+1).Prime ∧ (4*p+3).Prime ∧ (8*p+7).Prime ∧ (16*p+15).Prime ∧ (32*p+31).Prime ∧ (64*p+63).Prime ∧ (128*p+127).Prime ∧ (256*p+255).Prime := by
  have H1 : ∀ j ≤ 9, L ≤ (step 2)^[j] (2*p+1) := by
    rw [show (2*p+1) = 2*p+1 by ring]
    exact travel H0 h0
  have h1 : (2*p+1).Prime := by
    apply forced (b:=3) (d:=2) hL (fun j hj => H1 j (by omega)) (by decide) (by omega) _ (odd_pair (by omega)) (by omega)
    intro k hk hdiv
    by_contra! hl
    interval_cases k <;> omega
  have H2 : ∀ j ≤ 8, L ≤ (step 2)^[j] (4*p+3) := by
    rw [show (4*p+3) = 2*(2*p+1)+1 by ring]
    exact travel H1 h1
  have h2 : (4*p+3).Prime := by
    have := avoid _ 3 h0 (by decide) (by omega)
    apply forced (b:=5) (d:=2) hL (fun j hj => H2 j (by omega)) (by decide) (by omega) _ (odd_pair (by omega)) (by omega)
    intro k hk hdiv
    by_contra! hl
    interval_cases k <;> omega
  have H3 : ∀ j ≤ 7, L ≤ (step 2)^[j] (8*p+7) := by
    rw [show (8*p+7) = 2*(4*p+3)+1 by ring]
    exact travel H2 h2
  have h3 : (8*p+7).Prime := by
    have := avoid _ 3 h1 (by decide) (by omega)
    apply forced (b:=5) (d:=2) hL (fun j hj => H3 j (by omega)) (by decide) (by omega) _ (odd_pair (by omega)) (by omega)
    intro k hk hdiv
    by_contra! hl
    interval_cases k <;> omega
  have H4 : ∀ j ≤ 6, L ≤ (step 2)^[j] (16*p+15) := by
    rw [show (16*p+15) = 2*(8*p+7)+1 by ring]
    exact travel H3 h3
  have e₂ := avoid _ 2 h0 (by decide) (by omega)
  have e₃ := avoid _ 3 h0 (by decide) (by omega)
  have e₃' := avoid _ 3 h1 (by decide) (by omega)
  have e50 := avoid _ 5 h0 (by decide) (by omega)
  have e51 := avoid _ 5 h1 (by decide) (by omega)
  have e52 := avoid _ 5 h2 (by decide) (by omega)
  have e53 := avoid _ 5 h3 (by decide) (by omega)
  have e : p%30 = 29 := by
    have := Nat.mod_lt p (by decide : 0 < 30)
    interval_cases r : p%30 <;> omega
  have large : 59 ≤ p := by omega
  have h4 : (16*p+15).Prime := by
    apply next4 (a:=p) hL (by omega) (by ring) h0 _ _ _ (fun j hj => H4 j (by omega)) (by omega)
    · rw [show 2*p+1 = (2*p+1) by ring]; exact h1
    · rw [show 4*p+3 = (4*p+3) by ring]; exact h2
    · rw [show 8*p+7 = (8*p+7) by ring]; exact h3
  have H5 : ∀ j ≤ 5, L ≤ (step 2)^[j] (32*p+31) := by
    rw [show (32*p+31) = 2*(16*p+15)+1 by ring]
    exact travel H4 h4
  have h5 : (32*p+31).Prime := by
    apply next4 (a:=(2*p+1)) hL (by omega) (by ring) h1 _ _ _ (fun j hj => H5 j (by omega)) (by omega)
    · rw [show 2*(2*p+1)+1 = (4*p+3) by ring]; exact h2
    · rw [show 4*(2*p+1)+3 = (8*p+7) by ring]; exact h3
    · rw [show 8*(2*p+1)+7 = (16*p+15) by ring]; exact h4
  have H6 : ∀ j ≤ 4, L ≤ (step 2)^[j] (64*p+63) := by
    rw [show (64*p+63) = 2*(32*p+31)+1 by ring]
    exact travel H5 h5
  have h6 : (64*p+63).Prime := by
    apply next4 (a:=(4*p+3)) hL (by omega) (by ring) h2 _ _ _ (fun j hj => H6 j (by omega)) (by omega)
    · rw [show 2*(4*p+3)+1 = (8*p+7) by ring]; exact h3
    · rw [show 4*(4*p+3)+3 = (16*p+15) by ring]; exact h4
    · rw [show 8*(4*p+3)+7 = (32*p+31) by ring]; exact h5
  have H7 : ∀ j ≤ 3, L ≤ (step 2)^[j] (128*p+127) := by
    rw [show (128*p+127) = 2*(64*p+63)+1 by ring]
    exact travel H6 h6
  have h7 : (128*p+127).Prime := by
    apply next4 (a:=(8*p+7)) hL (by omega) (by ring) h3 _ _ _ (fun j hj => H7 j (by omega)) (by omega)
    · rw [show 2*(8*p+7)+1 = (16*p+15) by ring]; exact h4
    · rw [show 4*(8*p+7)+3 = (32*p+31) by ring]; exact h5
    · rw [show 8*(8*p+7)+7 = (64*p+63) by ring]; exact h6
  have H8 : ∀ j ≤ 2, L ≤ (step 2)^[j] (256*p+255) := by
    rw [show (256*p+255) = 2*(128*p+127)+1 by ring]
    exact travel H7 h7
  have huge : 1500 ≤ p := by
    by_contra! h
    let j : Fin 50 := ⟨p/30,by omega⟩
    have hfalse := finite_test j
    dsimp only at hfalse
    rw [show 30*j.val+29 = p by dsimp [j]; omega] at hfalse
    exact hfalse h0 h1 h2 h3 h4 h5 h6 h7
  have h8 : (256*p+255).Prime := by
    apply next4 (a:=(16*p+15)) hL (by omega) (by ring) h4 _ _ _ (fun j hj => H8 j (by omega)) (by omega)
    · rw [show 2*(16*p+15)+1 = (32*p+31) by ring]; exact h5
    · rw [show 4*(16*p+15)+3 = (64*p+63) by ring]; exact h6
    · rw [show 8*(16*p+15)+7 = (128*p+127) by ring]; exact h7
  exact ⟨huge,h1,h2,h3,h4,h5,h6,h7,h8⟩

private theorem under30 (n : ℕ) (hl : 2 ≤ n) (hu : n < 30) :
    ∃ t, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5 := by
  interval_cases n
  · exact ⟨1,Or.inr (by decide +kernel)⟩
  · exact ⟨5,Or.inr (by decide +kernel)⟩
  · exact ⟨0,Or.inl (by decide +kernel)⟩
  · exact ⟨0,Or.inr (by decide +kernel)⟩
  · exact ⟨1,Or.inr (by decide +kernel)⟩
  · exact ⟨4,Or.inr (by decide +kernel)⟩
  · exact ⟨2,Or.inr (by decide +kernel)⟩
  · exact ⟨2,Or.inr (by decide +kernel)⟩
  · exact ⟨5,Or.inr (by decide +kernel)⟩
  · exact ⟨10,Or.inr (by decide +kernel)⟩
  · exact ⟨5,Or.inr (by decide +kernel)⟩
  · exact ⟨7,Or.inr (by decide +kernel)⟩
  · exact ⟨3,Or.inr (by decide +kernel)⟩
  · exact ⟨3,Or.inr (by decide +kernel)⟩
  · exact ⟨3,Or.inr (by decide +kernel)⟩
  · exact ⟨7,Or.inr (by decide +kernel)⟩
  · exact ⟨3,Or.inr (by decide +kernel)⟩
  · exact ⟨5,Or.inr (by decide +kernel)⟩
  · exact ⟨3,Or.inr (by decide +kernel)⟩
  · exact ⟨6,Or.inr (by decide +kernel)⟩
  · exact ⟨8,Or.inr (by decide +kernel)⟩
  · exact ⟨9,Or.inr (by decide +kernel)⟩
  · exact ⟨6,Or.inr (by decide +kernel)⟩
  · exact ⟨6,Or.inr (by decide +kernel)⟩
  · exact ⟨4,Or.inr (by decide +kernel)⟩
  · exact ⟨6,Or.inr (by decide +kernel)⟩
  · exact ⟨11,Or.inr (by decide +kernel)⟩
  · exact ⟨9,Or.inr (by decide +kernel)⟩

private theorem lower (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    2 ≤ (step 2)^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ((step 2)^[t] n).Prime
    · rw [step, if_pos h]
      omega
    · obtain ⟨x,y,hx,hy,_,he⟩ := (pair_spec _ ih h).1
      omega


/-- If there is no 1% decrease in the next ten steps, nine primes are forced. -/
theorem rare (p : ℕ) (hp : 1500 ≤ p)
    (h : ∀ i, 1 ≤ i → i ≤ 10 → 99*p ≤ 100*(step 2)^[i] p) :
    1500 ≤ p ∧ p.Prime ∧ (2*p+1).Prime ∧ (4*p+3).Prime ∧
      (8*p+7).Prime ∧ (16*p+15).Prime ∧ (32*p+31).Prime ∧
      (64*p+63).Prime ∧ (128*p+127).Prime ∧ (256*p+255).Prime := by
  have h0 : p.Prime := by
    by_contra hc
    obtain ⟨x,y,hx,hy,hxy,he⟩ := (pair_spec p (by omega) hc).1
    have := scale_bound hx hy
    rw [hxy,← he] at this
    have h1 : 99*p ≤ 100*step 2 p := h 1 (by decide) (by decide)
    omega
  have H : ∀ i ≤ 10, (99*p+99)/100 ≤ (step 2)^[i] p := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      simp only [Function.iterate_zero_apply]
      omega
    · have := h i (by omega) hi
      omega
  have ht := chain9 p ((99*p+99)/100) (by omega) (by omega) (by omega) H h0
  exact ⟨hp,h0,ht.2⟩

private theorem density (a : ℕ → ℕ) (g : ℕ → Prop) [DecidablePred g]
    (ha : ∀ i, 1500 ≤ a i)
    (low : ∀ i, a 0 ≤ a i)
    (fast : ∀ i, g i → a (i+1) ≤ 3*a i)
    (slow : ∀ i, ¬g i → ∃ j, 1 ≤ j ∧ j ≤ 10 ∧ 100*a (i+j) ≤ 99*a i)
    (k : ℕ) : k ≤ 300*((Finset.range (10*k)).filter g).card := by
  let C := fun t => ((Finset.range t).filter g).card
  have mono : Monotone C := by
    intro i j h
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
  let r : ℚ := 100/99
  have hr : 1 < r := by norm_num [r]
  have hr0 : 0 < r := by linarith
  have hr4 : (4 : ℚ) ≤ r^300 := by
    rw [show r = 1+1/99 by norm_num [r]]
    exact le_trans (by norm_num) (one_add_mul_le_pow (a:=(1:ℚ)/99) (by norm_num) 300)
  have blocks : ∀ m : ℕ, ∃ t ≤ 10*m, (a t : ℚ)*r^m ≤ (a 0 : ℚ)*4^(C t) := by
    intro m
    induction m with
    | zero => exact ⟨0,by simp,by simp [C]⟩
    | succ m ih =>
      obtain ⟨t,ht,hw⟩ := ih
      have hrm : 0 ≤ r^m := by positivity
      by_cases good : g t
      · have hc : C (t+1) = C t + 1 := by
          simp [C,Finset.range_add_one,Finset.filter_insert,good]
        refine ⟨t+1,by omega,?_⟩
        have hle : (a (t+1) : ℚ) ≤ 3*a t := by exact_mod_cast fast t good
        have hle' : (a (t+1) : ℚ)*r ≤ 4*a t := by
          dsimp [r]
          linarith
        rw [hc,pow_succ,pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right hle' hrm,hw]
      · obtain ⟨j,hj,hj',hs⟩ := slow t good
        refine ⟨t+j,by omega,?_⟩
        have hle : (100:ℚ)*a (t+j) ≤ 99*a t := by exact_mod_cast hs
        have hle' : (a (t+j) : ℚ)*r ≤ a t := by dsimp [r]; linarith
        have he : (4:ℚ)^C t ≤ 4^C (t+j) :=
          pow_le_pow_right₀ (by norm_num) (mono (Nat.le_add_right t j))
        rw [pow_succ]
        apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (a 0)))
        nlinarith only [mul_le_mul_of_nonneg_right hle' hrm,hw]
  obtain ⟨t,ht,hw⟩ := blocks k
  have ht' : (a 0 : ℚ) ≤ a t := by exact_mod_cast low t
  have hp : (0 : ℚ) < a 0 := by exact_mod_cast (show 0 < a 0 by have := ha 0; omega)
  have he : r^k ≤ (4:ℚ)^C t := by
    apply le_of_mul_le_mul_left _ hp
    exact (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ r^k)).trans hw
  have hh : r^k ≤ r^(300*C t) := by
    rw [pow_mul]
    exact he.trans (pow_le_pow_left₀ (by norm_num) hr4 _)
  exact (pow_le_pow_iff_right₀ hr |>.mp hh).trans (Nat.mul_le_mul_left _ (mono ht))

/-- No positive-time return to a start of a nine-prime chain above the cutoff. -/
def H1 : Prop :=
  ∀ p : ℕ, (1500 ≤ p ∧ p.Prime ∧ (2*p+1).Prime ∧ (4*p+3).Prime ∧
      (8*p+7).Prime ∧ (16*p+15).Prime ∧ (32*p+31).Prime ∧
      (64*p+63).Prime ∧ (128*p+127).Prime ∧ (256*p+255).Prime) →
    ∀ t : ℕ, 0 < t → (step 2)^[t] p ≠ p

/-- Some prefix of length 10k contains fewer than k/300 distinct
starts of nine-prime chains above the cutoff. Only one such prefix is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ,
    let a := fun i : ℕ => (step 2)^[i] n
    let P := fun p : ℕ => 1500 ≤ p ∧ p.Prime ∧ (2*p+1).Prime ∧ (4*p+3).Prime ∧
      (8*p+7).Prime ∧ (16*p+15).Prime ∧ (32*p+31).Prime ∧
      (64*p+63).Prime ∧ (128*p+127).Prime ∧ (256*p+255).Prime
    300 * (((Finset.range (10*k)).filter (fun i => P (a i))).image a).card < k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399797_c2.main := by
  classical
  intro h₁ h₂ n hn
  by_contra miss
  let Q := fun x => ∃ j : ℕ, (step 2)^[j] n = x
  have hex : ∃ x, Q x := ⟨n,0,rfl⟩
  let p := Nat.find hex
  obtain ⟨u,hu⟩ := Nat.find_spec hex
  change (step 2)^[u] n = p at hu
  have hp : 2 ≤ p := hu ▸ lower n hn u
  let a := fun i : ℕ => (step 2)^[i] p
  have shift : ∀ i j, a (j+i) = (step 2)^[j] (a i) :=
    fun i j => Function.iterate_add_apply _ _ _ _
  have orig (i : ℕ) : (step 2)^[i+u] n = a i := by
    rw [Function.iterate_add_apply,hu]
  have low : ∀ i, p ≤ a i := fun i => Nat.find_min' hex ⟨i+u,orig i⟩
  have h30 : 30 ≤ p := by
    by_contra! hsmall
    obtain ⟨t,ht⟩ := under30 p hp hsmall
    exact miss ⟨t+u, by rw [orig]; exact ht⟩
  have pr : p.Prime := by
    by_contra hc
    exact (desc_comp _ (by omega) hc).2.not_ge (low 1)
  have cut : 1500 ≤ p := (chain9 p p h30 h30 (by omega) (fun i _ => low i) pr).1
  let P := fun p : ℕ => 1500 ≤ p ∧ p.Prime ∧ (2*p+1).Prime ∧ (4*p+3).Prime ∧
      (8*p+7).Prime ∧ (16*p+15).Prime ∧ (32*p+31).Prime ∧
      (64*p+63).Prime ∧ (128*p+127).Prime ∧ (256*p+255).Prime
  let g := fun i => P (a i)
  have ha : ∀ i, 1500 ≤ a i := fun i => cut.trans (low i)
  have fast : ∀ i, g i → a (i+1) ≤ 3*a i := by
    intro i hi
    have hc : (a i).Prime := hi.2.1
    rw [Nat.add_comm i,shift, Function.iterate_one, step, if_pos hc]
    have := ha i
    omega
  have slow : ∀ i, ¬g i → ∃ j, 1 ≤ j ∧ j ≤ 10 ∧ 100*a (i+j) ≤ 99*a i := by
    intro i hi
    by_contra! h
    apply hi
    apply rare _ (ha i)
    intro j h1 h2
    rw [← shift, Nat.add_comm]
    exact (h j h1 h2).le
  obtain ⟨k,hk⟩ := h₂ p hp
  let S := (Finset.range (10*k)).filter g
  change 300 * (S.image a).card < k at hk
  have no : ∀ i ∈ S, ∀ j, i < j → a i ≠ a j := by
    intro i hi j hij e
    apply h₁ (a i) (Finset.mem_filter.mp hi).2 (j-i) (by omega)
    rw [← shift,Nat.sub_add_cancel hij.le,e]
  have hinj : Set.InjOn a S := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (no i hi j h e).elim
    · exact h
    · exact (no j hj i h e.symm).elim
  rw [Finset.card_image_iff.mpr hinj] at hk
  exact hk.not_ge (density a g ha low fast slow k)

end OMA.R_oeis_a399797_c2_R1

