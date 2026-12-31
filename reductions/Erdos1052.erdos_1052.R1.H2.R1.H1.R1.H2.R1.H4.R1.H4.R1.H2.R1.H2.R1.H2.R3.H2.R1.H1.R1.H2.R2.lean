import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2
-- Credit: @kumagi

/-!
# Two finite component obstructions at index 3761

Source: https://www.erdosproblems.com/1052. We use the upstream kernel
balance and the odd-half divisor as in @AlexxRussell's PR #171403.

Adapted from my #404753 on index 2657. Here 673 divides the lower
factor plus one. The smaller divisor 97 could be the exceptional z.

Start with a factor D on the left of the balance. While a prime q other
than 2 and z divides D, cancel the corresponding simple prime on the
right, moving its q+1 into D. This process ends with a number supported
on 2 and z. The selected primes themselves are bounded by the original D
by considering their maximum. In particular no bound on n is needed.

Split 4^3761+1 into 5 and two Aurifeuillean factors. After cancelling
5 and 3, their combined growth is strictly limited by the balance.
Both completions must use z. This leaves a finite obstruction with no
unknown n, binary exponent or repeated-prime exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

/-- Component extraction, proved by descent below. -/
def H1 : Prop := ∀ (z m e K D : ℕ) (P : Finset ℕ), 0 < D →
    D * K * ∏ p ∈ P, (p + 1) = 2 ^ m * z ^ e * ∏ p ∈ P, p →
    z.Prime → (∀ p ∈ P, p.Prime) →
    ∃ (S T : Finset ℕ) (a b : ℕ), Disjoint S T ∧ S ∪ T = P ∧
      D * ∏ p ∈ S, (p + 1) = 2 ^ a * z ^ b * ∏ p ∈ S, p ∧
      2 ^ a * z ^ b * K * ∏ p ∈ T, (p + 1) = 2 ^ m * z ^ e * ∏ p ∈ T, p

theorem extract_component : H1 := by
  intro z m e K D P
  induction P using Finset.strongInductionOn generalizing D with
  | _ P ih =>
    intro hD E hz hP
    by_cases h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ D → q = z
    · obtain ⟨a,b,eq⟩ := two_pow_mul_pow_of_odd_primes_eq hD.ne' h
      refine ⟨∅,P,a,b,by simp,by simp,by simp [eq],?_⟩
      rwa [← eq]
    push Not at h
    obtain ⟨q,hq,h2,hd,hzq⟩ := h
    have hqP : q ∈ P := by
      have hdv := (hd.mul_right K).mul_right (∏ p ∈ P, (p+1))
      rw [E] at hdv
      rcases hq.dvd_mul.mp hdv with h'|h'
      · rcases hq.dvd_mul.mp h' with h''|h''
        · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h''))).elim
        · exact (hzq ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h''))).elim
      obtain ⟨r,hr,hd'⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p)).mp h'
      rw [(Nat.prime_dvd_prime_iff_eq hq (hP r hr)).mp hd']; exact hr
    obtain ⟨k,rfl⟩ := hd
    rw [← mul_prod_erase P (fun p => p + 1) hqP, ← mul_prod_erase P (fun p => p) hqP] at E
    have E' : k * (q+1) * K * ∏ p ∈ P.erase q, (p+1) =
        2 ^ m * z ^ e * ∏ p ∈ P.erase q, p := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      exact (by ac_rfl : _ = q * k * K * ((q+1) * ∏ p ∈ P.erase q, (p+1))).trans
        (E.trans (by ac_rfl))
    obtain ⟨S,T,a,b,st,un,es,et⟩ := ih _ (erase_ssubset hqP) (k*(q+1))
      (Nat.mul_pos (Nat.pos_of_mul_pos_left hD) (by omega)) E' hz
      (fun r hr => hP _ (mem_of_mem_erase hr))
    have hn : q ∉ S ∪ T := by rw [un]; simp
    simp only [mem_union,not_or] at hn
    refine ⟨insert q S,T,a,b,disjoint_insert_left.mpr ⟨hn.2,st⟩,?_,?_,et⟩
    · rw [insert_union,un,insert_erase hqP]
    · rw [prod_insert hn.1,prod_insert hn.1]
      calc
        _ = q * (k * (q+1) * ∏ p ∈ S, (p+1)) := by ac_rfl
        _ = _ := by rw [es]; ac_rfl

lemma prod_pos {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p := Finset.prod_pos fun p h => (hp p h).pos

lemma gain {S : Finset ℕ} {D W : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : D * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p) : D ≤ W := by
  apply Nat.le_of_mul_le_mul_right _ (prod_pos hp)
  rw [← E]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun p _ => Nat.le_succ p))

lemma bounded {S : Finset ℕ} {D W : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hD : 0 < D) (E : D * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p) :
    ∀ q ∈ S, q ≤ D := by
  intro q hq
  let t := S.max' ⟨q,hq⟩
  have ht : t ∈ S := max'_mem _ _
  have tp := (hp _ ht).1
  refine (le_max' _ _ hq).trans ?_
  have dt := (dvd_prod_of_mem (fun p => p) ht).mul_left W
  rw [← E] at dt
  rcases tp.dvd_mul.mp dt with hd|hd
  · exact Nat.le_of_dvd hD hd
  obtain ⟨p,hp',hpt⟩ := (tp.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd
  have hpt' : p ≤ t := le_max' _ _ hp'
  have h2 := (hp p hp').1.odd_of_ne_two (hp p hp').2
  have he : 2 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at h2; omega
  have ht2 := (hp _ ht).2
  have hc : Nat.Coprime t 2 := tp.coprime_iff_not_dvd.mpr
    (fun h => ht2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h))
  have := Nat.le_of_dvd (by omega : 0 < p+1) (hc.mul_dvd_of_dvd_of_dvd hpt he)
  have := tp.two_le
  omega

lemma belongs {W q D : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : D * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p)
    (h : q.Prime) (hd : q ∣ D) (hw : ¬ q ∣ W) : q ∈ S := by
  have hd' := hd.mul_right (∏ p ∈ S, (p+1))
  rw [E] at hd'
  obtain ⟨r,hr,hrq⟩ := (h.prime.dvd_finsetProd_iff (fun p => p)).mp
    ((h.dvd_mul.mp hd').resolve_left hw)
  rw [(Nat.prime_dvd_prime_iff_eq h (hp r hr)).mp hrq]
  exact hr

lemma peel {S : Finset ℕ} {q k W : ℕ} (hq : q ∈ S) (h : q.Prime)
    (E : q * k * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p) :
    k * (q+1) * ∏ p ∈ S.erase q, (p+1) = W * ∏ p ∈ S.erase q, p := by
  rw [← mul_prod_erase S (fun p => p+1) hq,← mul_prod_erase S (fun p => p) hq] at E
  apply Nat.eq_of_mul_eq_mul_left h.pos
  simpa only [mul_assoc,mul_left_comm,mul_comm] using E

lemma big_gain {S : Finset ℕ} {D W t : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : D * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p)
    (ht : t.Prime) (hd : t ∣ D) (hw : ¬ t ∣ W) :
    D * (t+1) ≤ W * t := by
  have hm := belongs hp E ht hd hw
  obtain ⟨k,rfl⟩ := hd
  have hh := gain (fun p h => hp p (mem_of_mem_erase h)) (peel hm ht E)
  rw [mul_assoc, mul_comm W]
  exact Nat.mul_le_mul_left t hh

/-- If X is composite, both factors must grow. If X is prime, after
one step an explicit small prime divisor of X+1 must itself grow. -/
lemma gap {S : Finset ℕ} {X U W : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hx : 1 < X) (hw : Nat.Coprime X W)
    (hr : 673 ∣ X + 1) (hrw : ¬ 673 ∣ W)
    (hrb : U * 673 < (X+1) * 674) (hsq : (U-X)^2 < 4*X)
    (E : X * ∏ p ∈ S, (p+1) = W * ∏ p ∈ S, p) : U < W := by
  have skip (r : ℕ) (pr : r.Prime) (dr : r ∣ X) : ¬ r ∣ W :=
    fun dw => pr.ne_one (Nat.dvd_one.mp (hw.gcd_eq_one ▸ Nat.dvd_gcd dr dw :
      r ∣ (1 : ℕ)))
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show X ≠ 1 by omega)
  have hqS := belongs hp E hq hd (skip _ hq hd)
  obtain ⟨k,rfl⟩ := hd
  have E' := peel hqS hq E
  have hp' : ∀ p ∈ S.erase q, p.Prime := fun p h => hp p (mem_of_mem_erase h)
  by_cases hk : k = 1
  · subst k
    simp only [mul_one,one_mul] at hr hrb E'
    have h := big_gain hp' E' (by norm_num : Nat.Prime 673) hr hrw
    omega
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd hk
  have h := big_gain hp' E' pr (dr.mul_right _) (skip _ pr (dr.mul_left _))
  have rk : r ≤ k := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0 < q*k)) dr
  have hle : (k+1)*(q+1) ≤ W := by
    apply Nat.le_of_mul_le_mul_right _ pr.pos
    nlinarith [Nat.mul_le_mul_right (q+1) rk]
  by_contra! hwu
  have hsum : k + q ≤ U - q*k := by
    have h1 : k+q+q*k ≤ W := by nlinarith
    omega
  have h2 := Nat.pow_le_pow_left hsum 2
  nlinarith [sq_nonneg ((q:ℤ) - k)]

lemma first_growth {S : Finset ℕ} {a b z : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hzs : z ∈ ({23,41,53,97} : Finset ℕ))
    (E : (2^3761 - 2^1881 + 1) * ∏ p ∈ S, (p+1) =
      2^a * z^b * ∏ p ∈ S, p) :
    2^3761 < 2^a * z^b := by
  have h1 : Nat.Coprime (2^3761 - 2^1881 + 1) (2*z) ∧ Nat.Coprime 673 (2*z) := by
    simp only [mem_insert,mem_singleton] at hzs
    rcases hzs with rfl|rfl|rfl|rfl <;> decide +kernel
  have liftC {x : ℕ} (h : Nat.Coprime x (2*z)) : Nat.Coprime x (2^a * z^b) :=
    ((Nat.coprime_mul_iff_right.mp h).1.pow_right a).mul_right
      ((Nat.coprime_mul_iff_right.mp h).2.pow_right b)
  exact gap hp (by decide +kernel) (liftC h1.1) (by decide +kernel)
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 673)).mp (liftC h1.2))
    (by decide +kernel) (by decide +kernel) E

/-- A finite sufficient obstruction. The sets are bounded by the displayed
constants and all four exponents are bounded by the product inequality.
We do not claim the finite test has been carried out. -/
def H2 : Prop :=
  let X : ℕ := 2^3761 - 2^1881 + 1
  let Y : ℕ := (2^3761 + 2^1881 + 1) / 5
  ∀ z ∈ ({23,41,53,97} : Finset ℕ), ∀ (S T : Finset ℕ), Disjoint S T →
    (∀ p ∈ S, p ≤ X) → (∀ p ∈ T, p ≤ Y) →
    (∀ p ∈ S ∪ T, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ≠ 3 ∧ p ≠ 5 ∧
      ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1) →
    ∀ a b c d : ℕ, 0 < b → 0 < d →
    2^3761 < 2^a * z^b → 2^3758 < 2^c * z^d →
    (2^a * z^b) * (2^c * z^d) ≤ 2^7520 →
    X * ∏ p ∈ S, (p+1) = 2^a * z^b * ∏ p ∈ S, p →
    Y * ∏ p ∈ T, (p+1) = 2^c * z^d * ∏ p ∈ T, p → False

lemma budget {u v m t Z N B : ℕ} (hc : 2*N ≤ (B+1)*8)
    (ht : 2^m + 1 = N*t)
    (h : v * (u * (8*t*(1+Z))) ≤ 2^(m+1)*Z) : u*v ≤ B := by
  by_contra! hh
  have step : 2*N ≤ v*u*8 := by
    rw [mul_comm v u]
    exact hc.trans (Nat.mul_le_mul_right 8 hh)
  have hi : 2^(m+1)*Z < 2*(2^m+1)*(1+Z) := by
    rw [pow_succ]
    generalize 2^m = r
    nlinarith only [Nat.zero_le r,Nat.zero_le Z]
  apply (not_le_of_gt hi)
  calc
    _ = 2*N*t*(1+Z) := by rw [ht]; ac_rfl
    _ ≤ v*u*8*t*(1+Z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)
    _ = v * (u * (8*t*(1+Z))) := by ac_rfl
    _ ≤ _ := h

lemma positive_cost {a b i j z V : ℕ}
    (hx : 2^i < 2^a * z^b) (hy : 2^j < V)
    (hb : (2^a*z^b) * V ≤ 2^(i+1+j)) : 0 < b := by
  by_contra! h
  rw [show b = 0 by omega,pow_zero,mul_one] at hx hb
  have ha : i < a := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hx
  have h1 : 2^(i+1) ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
  have h2 := Nat.mul_lt_mul_of_le_of_lt h1 hy (by positivity : 0 < (2:ℕ)^a)
  rw [← pow_add] at h2
  exact (not_lt_of_ge hb) h2

lemma two_components (h₁ : H1) {X Y N B m e z t : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hnz : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m+1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hX : 0 < X) (hY : 0 < Y)
    (ht : 2^m+1 = N*t) (hxy : N = 5*X*Y) (hc : 2*N ≤ (B+1)*8) :
    ∃ (S T : Finset ℕ) (a b c d : ℕ), Disjoint S T ∧
      (∀ p ∈ S, p ≤ X) ∧ (∀ p ∈ T, p ≤ Y) ∧
      (∀ p ∈ S ∪ T, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ≠ 3 ∧ p ≠ 5 ∧
        ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1) ∧
      (2^a * z^b) * (2^c * z^d) ≤ B ∧
      X * ∏ p ∈ S, (p+1) = 2^a * z^b * ∏ p ∈ S, p ∧
      Y * ∏ p ∈ T, (p+1) = 2^c * z^d * ∏ p ∈ T, p := by
  obtain ⟨h3,h5,no5,no3⟩ := setup5 hP hz hz7 E hm
  let R := (P.erase 5).erase 3
  have hR (p : ℕ) (h : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ≠ 3 ∧ p ≠ 5 ∧
      ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 := by
    obtain ⟨h3',h'⟩ := mem_erase.mp h
    obtain ⟨h5',hp⟩ := mem_erase.mp h'
    exact ⟨(hP _ hp).1,(hP _ hp).2,fun eq => hnz (eq ▸ hp),h3',h5',
      fun hdiv => h5' (no3 _ hp hdiv),no5 _ hp⟩
  let K := 8*t*(1+z^e)
  have E₅ : 5 * (X*Y*t*(1+z^e)) * ∏ p ∈ P, (p+1) =
      2^(m+1)*z^e * ∏ p ∈ P, p := by
    rw [← E,ht,hxy]
    ac_rfl
  have E₃ : 3 * (2*(X*Y*t*(1+z^e))) * ∏ p ∈ P.erase 5, (p+1) =
      2^(m+1)*z^e * ∏ p ∈ P.erase 5, p := by
    rw [← peel h5 (by norm_num) E₅]
    rw [show 5+1 = (3:ℕ)*2 by decide]
    ac_rfl
  have E₀ : X * (Y*K) * ∏ p ∈ R, (p+1) =
      2^(m+1)*z^e * ∏ p ∈ R, p := by
    have h3' : 3 ∈ P.erase 5 := mem_erase.mpr ⟨by decide,h3⟩
    rw [← peel h3' Nat.prime_three E₃]
    unfold K
    rw [show (8:ℕ) = 2*(3+1) by decide]
    ac_rfl
  obtain ⟨S,U,a,b,hSU,uSU,es,eu⟩ := h₁ z (m+1) e (Y*K) X R hX E₀ hz
    (fun p h => (hR p h).1)
  have hU : U ⊆ R := uSU ▸ subset_union_right
  rw [show 2^a*z^b*(Y*K) = Y*(2^a*z^b*K) by ac_rfl] at eu
  obtain ⟨T,L,c,d,_,uTL,et,el⟩ := h₁ z (m+1) e (2^a*z^b*K) Y U hY eu hz
    (fun p h => (hR p (hU h)).1)
  have hT : T ⊆ U := uTL ▸ subset_union_left
  have hL : L ⊆ U := uTL ▸ subset_union_right
  have hST : S ∪ T ⊆ R := by rw [← uSU]; exact union_subset_union (Subset.refl _) hT
  have hB := budget hc ht (gain (fun p h => (hR p (hU (hL h))).1) el)
  exact ⟨S,T,a,b,c,d,hSU.mono_right hT,
    bounded (fun p h => ⟨(hR p (hST (mem_union_left T h))).1,(hR p (hST (mem_union_left T h))).2.1⟩) hX es,
    bounded (fun p h => ⟨(hR p (hU (hT h))).1,(hR p (hU (hT h))).2.1⟩) hY et,
    fun p h => hR p (hST h),hB,es,et⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h₁ h₂
  refine ⟨0,?_⟩
  intro n hn z hz hzs hS _ _ _ hm hd
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hz7 : 7 ≤ z := by
    simp only [mem_insert,mem_singleton] at hzs
    omega
  obtain ⟨t,ht⟩ := odd_half_divisor hm hd
  let X : ℕ := 2^3761 - 2^1881 + 1
  let Y : ℕ := (2^3761 + 2^1881 + 1) / 5
  have hxy : 4^3761+1 = 5*X*Y := by unfold X Y; decide +kernel
  have hc : 2*(4^3761+1) ≤ ((2:ℕ)^7520+1)*8 := by decide +kernel
  obtain ⟨S,T,a,b,c,d,st,sx,ty,pr,hB,es,et⟩ := two_components h₁ hz hz7 hP
    (by simp) E hm (by unfold X; decide +kernel : 0 < X)
    (by unfold Y; decide +kernel : 0 < Y) ht hxy hc
  have hx := first_growth (fun p h => (pr p (mem_union_left T h)).1) hzs es
  have hy : 2^3758 < 2^c*z^d :=
    lt_of_lt_of_le (by unfold Y; decide +kernel : 2^3758 < Y)
      (gain (fun p h => (pr p (mem_union_right S h)).1) et)
  have hb := positive_cost hx hy (hB.trans
    (by decide +kernel : (2:ℕ)^7520 ≤ 2^(3761+1+3758)))
  have hd' := positive_cost hy hx ((mul_comm _ _).le.trans (hB.trans
    (by decide +kernel : (2:ℕ)^7520 ≤ 2^(3758+1+3761))))
  exact (h₂ z hzs S T st sx ty pr a b c d hb hd' hx hy hB es et).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R2

