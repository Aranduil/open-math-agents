import OMAReductions.R_oeis_a213537_R2_H1_R1

-- Reduction oeis-a213537.R2.H1.R1.H2.R2 of step oeis-a213537.R2.H1.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a213537_R2_H1_R1_H2_R2

/-!
# A sieve for the Benstock upper bound
Source: https://oeis.org/A213537 and https://oeis.org/A213536.
The lower invariant through jump_odd is from @sunidhiashtekar,
oeis-a213537.R2, PR #220973, after @Mapika. The low and excess
lemmas, the four-step return and the final segment induction are
adapted from @Zihanbubu, PR #391520.
At a contact on the lower line we look back six jumps. This rules
out a full jump as the cause of an exceptional upper excursion.
A forward nine-step test then leaves only certain congruences at
actual proper-divisor jumps.
-/
open OMA.S_oeis_a213537


private theorem step (k : ℕ) : b (k+1) = b k + d k := by
  have h : b k ≤ b (k+1) := by rw [b]; omega
  change b (k+1) = b k + (b (k+1) - b k)
  omega

private theorem as_gcd (k : ℕ) : d k = Nat.gcd (if k % 2 = 0 then k+7 else k+3) (b k) := by
  simp [d,b]; split <;> simp_all
private theorem when_hit {j : ℕ} (hp : j%2=0) (e : b j = 2*j+14) :
    d j=j+7 := by
  rw [as_gcd]
  rw [if_pos hp,e,show 2*j+14 = (j+7)*2 by omega,Nat.gcd_mul_right_right]
private theorem invariant (j : ℕ) : 2*j+14 ≤ b j ∧ b j%2 = j%2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have pos : 0 < (if j % 2 = 0 then j+7 else j+3) := by split <;> omega
    have posd : 0 < d j := (as_gcd j) ▸ Nat.gcd_pos_of_pos_left _ pos
    have od : d j % 2 = 1 := by
      by_contra h
      have dvd : 2 ∣ d j := Nat.dvd_of_mod_eq_zero (by omega)
      by_cases he : j%2=0
      · have hd := ((as_gcd j) ▸ dvd).trans (Nat.gcd_dvd_left ((if j % 2 = 0 then j+7 else j+3)) (b j))
        simp [he] at hd
        omega
      · have hd := ((as_gcd j) ▸ dvd).trans (Nat.gcd_dvd_right ((if j % 2 = 0 then j+7 else j+3)) (b j))
        omega
    by_cases eq : b j=2*j+14
    · have dj := when_hit (by omega) eq
      rw [step,dj,eq]
      omega
    · rw [step]
      omega


private theorem jump_odd (k : ℕ) : d k % 2 = 1 := by
  have h := (invariant k).2
  have h' := (invariant (k+1)).2
  rw [step] at h'
  omega

private lemma low (a x : ℕ) (lt : x < 3*a) :
    x + Nat.gcd a x ≤ 3*a := by
  have h := Nat.le_of_dvd (by omega : 0 < 3*a-x)
    (Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a x) 3)
      (Nat.gcd_dvd_right a x))
  omega

/- If all jumps strictly between j and t are one, the value at j+1 is
2t+15-r, where r=t-j. The jump at j divides that value and the argument
at j. Subtracting twice the argument leaves r+1 or r+9. -/
private lemma back (t j r : ℕ) (ht : 26 ≤ t) (he : t%2=0) (hm : t%3=2)
    (hr : 1 ≤ r) (hr' : r ≤ 6) (hj : j+r=t)
    (hb : b (j+1)+r = 2*t+15) : d j = 1 := by
  have st := step j
  have lo := invariant j
  have odd := jump_odd j
  have small : d j < r+1 := by
    by_contra! h
    have hit := when_hit (j:=j) (by omega) (by omega)
    omega
  have ha : d j ∣ (if j % 2 = 0 then j+7 else j+3) := by rw [as_gcd]; exact Nat.gcd_dvd_left _ _
  have hx : d j ∣ b (j+1) := by
    rw [st]
    exact dvd_add (by rw [as_gcd]; exact Nat.gcd_dvd_right _ _) (dvd_refl _)
  have hd := Nat.dvd_sub hx (dvd_mul_of_dvd_right ha 2)
  by_cases hp : j%2=0
  · rw [if_pos hp,show b (j+1)-2*(j+7) = r+1 by omega] at hd
    generalize d j = g at *
    have hg : g ≤ 6 := by omega
    interval_cases g <;> omega
  · rw [if_neg hp,show b (j+1)-2*(j+3) = r+9 by omega] at hd
    rw [if_neg hp] at ha
    generalize d j = g at *
    have hg : g ≤ 6 := by omega
    interval_cases g <;> omega

theorem exclude (t : ℕ) (ht : 26 ≤ t) (he : t%2=0) (hc : b t=2*t+14) : t%3 ≠ 2 := by
  intro hm
  have last (r : ℕ) (hr : r ≤ 6) : b (t-r)+r = 2*t+14 := by
    induction r with
    | zero => simpa only [Nat.sub_zero, Nat.add_zero] using hc
    | succ r ih =>
      have prev := ih (by omega)
      have st := step (t-(r+1))
      rw [show t-(r+1)+1=t-r by omega] at st
      have unit := back t (t-(r+1)) (r+1) ht he hm (by omega) hr (by omega)
        (by rw [show t-(r+1)+1=t-r by omega]; omega)
      omega
  have h5 := last 5 (by decide)
  have h6 := last 6 le_rfl
  have st := step (t-6)
  rw [show t-6+1=t-5 by omega] at st
  have H : d (t-6) = 1 := by omega
  rw [as_gcd] at H
  have hd : 3 ∣ Nat.gcd ((if (t-6)%2=0 then (t-6)+7 else (t-6)+3)) (b (t-6)) :=
    Nat.dvd_gcd (by split <;> omega) (by omega)
  rw [H] at hd
  omega

theorem six (t : ℕ) (ht : 26 ≤ t) (hc : b t=2*t+14) : 6 ∣ t := by
  have hev : t%2=0 := by
    have h := (invariant t).2
    change b t % 2 = _ at h
    omega
  have hn := exclude t ht hev hc
  by_contra h
  have h3 : t%3=1 := by omega
  have st := step (t-1)
  rw [show t-1+1=t by omega] at st
  have hx := invariant (t-1)
  have ho := jump_odd (t-1)
  change b t=2*t+14 at hc
  have hu : d (t-1)=1 := by omega
  have hd : 3 ∣ d (t-1) := by
    rw [as_gcd]
    exact Nat.dvd_gcd (by split <;> omega) (by omega)
  omega

private lemma excess (a x r : ℕ) (e : x = 3*a + r) : Nat.gcd a x ∣ r := by
  have h' := Nat.dvd_sub (Nat.gcd_dvd_right a x)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a x) 3)
  rwa [show x - 3*a = r by omega] at h'

private lemma four :
  ∀ t : ℕ, 26 ≤ t → t%2 = 0 → b t < 3*(t+7) →
    (∃ s : ℕ, t < s ∧ s ≤ t+4 ∧ s%2 = 0 ∧ b s < 3*(s+7) ∧
      ∀ i : ℕ, t ≤ i → i < s → 2*b i < 7*(i+3)) ∨
    ((t+1)%234 = 177 ∧ b (t+1) = 3*(t+7)) := by
  intro t ht hpar good
  have a1 : b (t+1) ≤ 3*(t+7) := by
    rw [b,if_pos (by omega)]
    exact low _ _ good
  have a2 : b (t+2) = b (t+1) + Nat.gcd (t+4) (b (t+1)) := by
    rw [b,if_neg (by omega)]
  by_cases quick : b (t+2) < 3*(t+2+7)
  · left
    refine ⟨t+2,by omega,by omega,by omega,quick,?_⟩
    intro i hi lt
    rcases (show i=t ∨ i=t+1 by omega) with e|e <;> rw [e] <;> omega
  have p : b (t+1) % 2 = (t+1)%2 := (invariant (t+1)).2
  have top : b (t+1) = 3*(t+7) := by
    by_contra ne
    by_cases l : b (t+1) < 3*(t+4)
    · have := low _ _ l
      omega
    have pos : 0 < b (t+1)-3*(t+4) := by omega
    have := Nat.le_of_dvd pos (excess (t+4) (b (t+1)) _ (by omega))
    omega
  have div9 := excess (t+4) (b (t+1)) 9 (by omega)
  have nine : Nat.gcd (t+4) (b (t+1)) = 9 := by
    by_contra h
    have le := Nat.le_of_dvd (by decide : 0 < 9) div9
    have := Nat.le_of_dvd (by omega : 0 < 9 - Nat.gcd (t+4) (b (t+1)))
      (Nat.dvd_sub div9 (dvd_refl _))
    omega
  have n9 : 9 ∣ t+4 := by
    rw [← nine]
    exact Nat.gcd_dvd_left _ _
  have d3 := excess (t+9) (b (t+2)) 3 (by omega)
  have one : Nat.gcd (t+9) (b (t+2)) = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d3 with h|h
    · exact h
    · have h' := Nat.gcd_dvd_left (t+9) (b (t+2))
      rw [h] at h'
      omega
  have a3 : b (t+3) = b (t+2) + 1 := by
    rw [b,if_pos (by omega)]
    exact congrArg (b (t+2) + ·) one
  have d13 := excess (t+6) (b (t+3)) 13 (by omega)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp d13 with h|h
  · have a4 : b (t+4) = b (t+3) + 1 := by
      rw [b,if_neg (by omega)]
      exact congrArg (b (t+3) + ·) h
    left
    refine ⟨t+4,by omega,by omega,by omega,by omega,?_⟩
    intro i hi lt
    rcases (show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 by omega) with e|e|e|e <;> rw [e] <;> omega
  · have h' := Nat.gcd_dvd_left (t+6) (b (t+3))
    rw [h] at h'
    right
    exact ⟨by omega,top⟩


private lemma jump_at (i : ℕ) :
    b (i+1) = b i + Nat.gcd (if i%2=0 then i+7 else i+3) (b i) := by
  have h := step i
  rw [as_gcd] at h
  exact h

private lemma gcd_one {a x r : ℕ} (hx : x = 3*a + r) (h : Nat.gcd a r = 1) :
    Nat.gcd a x = 1 := by
  have g := Nat.dvd_gcd (Nat.gcd_dvd_left a x) (excess a x r hx)
  rw [h] at g
  exact Nat.eq_one_of_dvd_one g

private lemma gcd_small {a x r : ℕ} (hx : x = 3*a + r) (h : r ∣ a) :
    Nat.gcd a x = r := by
  apply Nat.dvd_antisymm (excess a x r hx)
  rw [hx]
  exact Nat.dvd_gcd h (dvd_add (dvd_mul_of_dvd_right h 3) (dvd_refl _))

lemma nine (k : ℕ) (hk : k%234 = 177) (top : b k = 3*(k+6))
    (h11 : ¬ 11 ∣ k+10) (h7 : ¬ 7 ∣ k+7) (h7' : ¬ 7 ∣ k+12)
    (h17 : ¬ 17 ∣ k+9) : b (k+9) < 3*(k+9+7) := by
  have e1 : b (k+1) = 3*k+27 := by
    have h : Nat.gcd (k+3) (b k) = 9 := by
      exact gcd_small (by omega) (by omega)
    have hh := jump_at k
    rw [if_neg (by omega),h] at hh
    exact hh.trans (by omega)
  have e2 : b (k+2) = 3*k+28 := by
    have h : Nat.gcd (k+8) (b (k+1)) = 1 := by
      have hc : (k+8).Coprime 3 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 3 ∣ k+8 := by omega
        exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=3) (by omega) hc
    have hh := jump_at (k+1)
    rw [if_pos (by omega),show (k+1)+7=k+8 by omega,h] at hh
    exact hh.trans (by omega)
  have e3 : b (k+3) = 3*k+41 := by
    have h : Nat.gcd (k+5) (b (k+2)) = 13 := by
      exact gcd_small (by omega) (by omega)
    have hh := jump_at (k+2)
    rw [if_neg (by omega),show (k+2)+3=k+5 by omega,h] at hh
    exact hh.trans (by omega)
  have e4 : b (k+4) = 3*k+42 := by
    have h : Nat.gcd (k+10) (b (k+3)) = 1 := by
      have hc : (k+10).Coprime 11 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 11 ∣ k+10 := by omega
        exact (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=11) (by omega) hc
    have hh := jump_at (k+3)
    rw [if_pos (by omega),show (k+3)+7=k+10 by omega,h] at hh
    exact hh.trans (by omega)
  have e5 : b (k+5) = 3*k+43 := by
    have h : Nat.gcd (k+7) (b (k+4)) = 1 := by
      have hc : (k+7).Coprime 21 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 21 ∣ k+7 := by omega
        rw [show 21=3*7 by decide,Nat.coprime_mul_iff_left,
          Nat.prime_three.coprime_iff_not_dvd,(by decide : Nat.Prime 7).coprime_iff_not_dvd]
        omega
      exact gcd_one (r:=21) (by omega) hc
    have hh := jump_at (k+4)
    rw [if_neg (by omega),show (k+4)+3=k+7 by omega,h] at hh
    exact hh.trans (by omega)
  have e6 : b (k+6) = 3*k+44 := by
    have h : Nat.gcd (k+12) (b (k+5)) = 1 := by
      have hc : (k+12).Coprime 7 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 7 ∣ k+12 := by omega
        exact (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=7) (by omega) hc
    have hh := jump_at (k+5)
    rw [if_pos (by omega),show (k+5)+7=k+12 by omega,h] at hh
    exact hh.trans (by omega)
  have e7 : b (k+7) = 3*k+45 := by
    have h : Nat.gcd (k+9) (b (k+6)) = 1 := by
      have hc : (k+9).Coprime 17 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 17 ∣ k+9 := by omega
        exact (by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=17) (by omega) hc
    have hh := jump_at (k+6)
    rw [if_neg (by omega),show (k+6)+3=k+9 by omega,h] at hh
    exact hh.trans (by omega)
  have e8 : b (k+8) = 3*k+46 := by
    have h : Nat.gcd (k+14) (b (k+7)) = 1 := by
      have hc : (k+14).Coprime 3 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 3 ∣ k+14 := by omega
        exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=3) (by omega) hc
    have hh := jump_at (k+7)
    rw [if_pos (by omega),show (k+7)+7=k+14 by omega,h] at hh
    exact hh.trans (by omega)
  have e9 : b (k+9) = 3*k+47 := by
    have h : Nat.gcd (k+11) (b (k+8)) = 1 := by
      have hc : (k+11).Coprime 13 := by
        rw [Nat.coprime_comm]
        have hnot : ¬ 13 ∣ k+11 := by omega
        exact (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hnot
      exact gcd_one (r:=13) (by omega) hc
    have hh := jump_at (k+8)
    rw [if_neg (by omega),show (k+8)+3=k+11 by omega,h] at hh
    exact hh.trans (by omega)
  omega

/- A full jump would require a contact at k-1. The congruence condition
and the six-step argument exclude this, so k+6 has an odd cofactor ≥ 3. -/
lemma proper (k : ℕ) (hk : k%234 = 177) (top : b k = 3*(k+6)) :
    ∃ u : ℕ, 3 ≤ u ∧ u%2 = 1 ∧ k+6 = u*d (k-1) := by
  have hd : d (k-1) ∣ k+6 := by
    rw [as_gcd,if_pos (by omega),show k-1+7=k+6 by omega]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨u,hu⟩ := hd
  have hu1 : u ≠ 1 := by
    intro he
    rw [he,mul_one] at hu
    have h := step (k-1)
    rw [show k-1+1=k by omega] at h
    have := six (k-1) (by omega) (by omega)
    omega
  have hodd : u%2=1 := by
    have hm := congrArg (fun x : ℕ => x%2) hu
    change (k+6)%2 = (d (k-1)*u)%2 at hm
    rw [Nat.mul_mod, jump_odd, one_mul, Nat.mod_mod] at hm
    omega
  exact ⟨u,by omega,hodd,hu.trans (Nat.mul_comm _ _)⟩

open Finset

/- At the remaining starts the return test is an interval of small total
excess. The first case admits a jump of eleven at offset three. The
second has a unit jump there and one of the later congruences. -/
def H1 : Prop :=
  ∀ k u : ℕ, k%234 = 177 → 11 ∣ k+10 → 3 ≤ u → u%2=1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    ∃ r : ℕ, r%2=1 ∧ 6*r+24 ≤ k ∧
      (∑ i ∈ range r, (d (k+i) - 1)) ≤ 2*r+2

def H2 : Prop :=
  ∀ k u : ℕ, k%234 = 177 → ¬ 11 ∣ k+10 →
    (7 ∣ k+7 ∨ 7 ∣ k+12 ∨ 17 ∣ k+9) → 3 ≤ u → u%2=1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    ∃ r : ℕ, r%2=1 ∧ 6*r+24 ≤ k ∧
      (∑ i ∈ range r, (d (k+i) - 1)) ≤ 2*r+2

private lemma travel (k r : ℕ) :
    b (k+r) = b k + r + ∑ i ∈ range r, (d (k+i) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ← Nat.add_assoc, step, ih]
    have := jump_odd (k+r)
    omega

lemma returnTime (h1 : H1) (h2 : H2) (k : ℕ) (hk : k%234 = 177)
    (top : b k = 3*(k+6)) :
    ∃ r : ℕ, r%2=1 ∧ 6*r+24 ≤ k ∧ b (k+r) < 3*(k+r+7) := by
  obtain ⟨u,hu,ho,hu'⟩ := proper k hk top
  have finish : (∃ r : ℕ, r%2=1 ∧ 6*r+24 ≤ k ∧
      (∑ i ∈ range r, (d (k+i) - 1)) ≤ 2*r+2) →
      ∃ r : ℕ, r%2=1 ∧ 6*r+24 ≤ k ∧ b (k+r) < 3*(k+r+7) := by
    rintro ⟨r,hr,lim,h⟩
    exact ⟨r,hr,lim,by have := travel k r; omega⟩
  by_cases h11 : 11 ∣ k+10
  · exact finish (h1 k u hk h11 hu ho hu' top)
  by_cases hex : 7 ∣ k+7 ∨ 7 ∣ k+12 ∨ 17 ∣ k+9
  · exact finish (h2 k u hk h11 hex hu ho hu' top)
  exact ⟨9,by decide,by omega,nine k hk top h11 (by tauto) (by tauto) (by tauto)⟩

private lemma segment (h1 : H1) (h2 : H2) (t : ℕ)
    (ht : 26 ≤ t) (he : t%2=0) (hb : b t < 3*(t+7)) :
    ∃ s : ℕ, t < s ∧ s%2=0 ∧ b s < 3*(s+7) ∧
      ∀ i : ℕ, t ≤ i → i < s → 2*b i < 7*(i+3) := by
  rcases four t ht he hb with ⟨s,lt,_,ev,ret,safe⟩ | ⟨idx,e⟩
  · exact ⟨s,lt,ev,ret,safe⟩
  obtain ⟨r,hr,cap,lowr⟩ := returnTime h1 h2 (t+1) idx (by simpa using e)
  have mono : Monotone b := monotone_nat_of_le_succ (fun n => by
    conv => rhs; rw [b]
    exact Nat.le_add_right _ _)
  refine ⟨t+1+r,by omega,by omega,lowr,?_⟩
  intro i hi h
  by_cases e' : i = t
  · subst i
    omega
  have := mono h.le
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a213537_R2_H1_R1.H2 := by
  intro short reset n hn
  by_cases small : n < 26
  · interval_cases n <;> decide +kernel
  have reach (m t : ℕ) (dist : n-t = m) (ht : 26 ≤ t) (htn : t ≤ n)
      (he : t%2 = 0) (hb : b t < 3*(t+7)) : 2*b n < 7*(n+3) := by
    induction m using Nat.strong_induction_on generalizing t with
    | h m ih =>
      obtain ⟨s,lt,ev,ret,safe⟩ := segment short reset t ht he hb
      by_cases h : n < s
      · exact safe n htn h
      · exact ih (n-s) (by omega) s rfl (by omega) (by omega) ev ret
  exact reach (n-26) 26 rfl le_rfl (by omega) rfl (by decide +kernel)

end OMA.R_oeis_a213537_R2_H1_R1_H2_R2
