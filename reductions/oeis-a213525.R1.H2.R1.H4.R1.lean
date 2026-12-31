import OMAReductions.R_oeis_a213525_R1_H2_R1

/-!
# A213525: arithmetic test on a band of lower levels
Source: https://oeis.org/A213525
Credit: @retiredrats
The level parameterization and sign choice are from @pankajarm in
https://lefttosolve.com/r/103745 .

Use the exact arithmetic criterion for Eisenstein norms near the top.
Deep levels keep the positivity constraints. The proof of H1 also gives
a construction of representable inputs with arbitrarily many failed
levels preceding the first solution (see the theorem delay).
-/
namespace OMA.R_oeis_a213525_R1_H2_R1_H4_R1
open OMA.S_oeis_a213525

def H1 : Prop :=
  ∀ m : ℕ, (∃ v w : ℤ, (m:ℤ) = v^2+v*w+w^2) ↔
    ∃ d t : ℕ, 0 < t ∧ m = d^2*t ∧ (∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2)

def H2 : Prop :=
  ∀ n : ℕ, 1274522 < n → n < 4194304 →
    ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c

def H3 : Prop :=
  ∀ n : ℕ, 4194304 ≤ n → ∀ u q : ℤ, 0 ≤ u → 0 ≤ q →
    6*(n:ℤ)+15*u = 7*u^2+14*q → 6*(n:ℤ)+15*(u+7) < 7*(u+7)^2 →
    (¬ ∃ d t : ℕ, 0 < t ∧ q.toNat = d^2*t ∧ (∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2)) →
    (∃ s : ℤ, ∃ d t : ℕ, 0 ≤ s ∧ s < u ∧ 0 < t ∧ (∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2) ∧
      6*(n:ℤ)+15*s = 7*s^2+14*(d:ℤ)^2*t ∧ 4*(d:ℤ)^2*t ≤ s^2) ∨
    (∃ s v w : ℤ, 0 ≤ s ∧ s < u ∧ 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2) ∧
      3 ∣ s-v-2*w ∧ 0 ≤ s+2*v+w ∧ 0 ≤ s-v+w ∧ 0 ≤ s-v-2*w ∧ s^2 < 4*(v^2+v*w+w^2))

private theorem orient (n : ℕ) (s v w : ℤ) (hs : 0 ≤ s)
    (e : 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2)) (b : 4*(v^2+v*w+w^2) ≤ s^2) :
    ∃ x y : ℤ, 6*(n:ℤ)+15*s = 7*s^2+14*(x^2+x*y+y^2) ∧
      3 ∣ s-x-2*y ∧ 0 ≤ s+2*x+y ∧ 0 ≤ s-x+y ∧ 0 ≤ s-x-2*y := by
  have bd (x : ℤ) (h : x^2 ≤ s^2) : -s ≤ x ∧ x ≤ s := by
    constructor
    · by_contra! z
      nlinarith
    · by_contra! z
      nlinarith
  have b₁ := bd (2*v+w) (by nlinarith [sq_nonneg w])
  have b₂ := bd (v-w) (by nlinarith [sq_nonneg (v+w)])
  have b₃ := bd (v+2*w) (by nlinarith [sq_nonneg v])
  have div : 3 ∣ (s-v-2*w)*(s+v+2*w) := by
    have ed : (3:ℤ) ∣ 7*s^2+14*(v^2+v*w+w^2) := ⟨2*n+5*s,by linarith⟩
    obtain ⟨k,ek⟩ := ed
    exact ⟨k-2*s^2-5*v^2-6*v*w-6*w^2,by linarith⟩
  rcases (by norm_num : Prime (3:ℤ)).dvd_mul.mp div with h|h
  · exact ⟨v,w,e,h,by omega,by omega,by omega⟩
  · exact ⟨-v,-w,by simpa using e,by omega,by omega,by omega,by omega⟩

private theorem poly (a : ℕ) : 2*(nonagonal a:ℤ)+5*a = 7*(a:ℤ)^2 := by
  cases a with
  | zero => decide
  | succ a =>
    have h : 2 ∣ (a+1)*(7*(a+1)-5) := by
      obtain ⟨b,hb|hb⟩ := Nat.even_or_odd' a
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (by omega) _
    have e := Nat.mul_div_cancel' h
    have w : 7*(a+1)-5 = 7*a+2 := by omega
    have eq : 2*nonagonal (a+1)=(a+1)*(7*a+2) := by
      unfold nonagonal
      rw [e,w]
    zify at eq
    push_cast
    linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213525_R1_H2_R1.H4 := by
  intro h₁ h₂ h₃ n hn u q hu hq eq last no
  by_cases small : n < 4194304
  · obtain ⟨a,b,c,en⟩ := h₂ n hn small
    let s : ℤ := a+b+c
    let v : ℤ := (a:ℤ)-b
    let w : ℤ := (b:ℤ)-c
    have e : 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2) := by
      rw [en]
      push_cast
      unfold s v w
      linear_combination 3*poly a + 3*poly b + 3*poly c
    have hdiv : 7 ∣ s-u := by omega
    have lt : s < u := by
      by_contra! h
      by_cases he : s=u
      · apply no
        rw [he] at e
        exact ⟨v,w,by linarith⟩
      have le : u+7 ≤ s := by omega
      have b : 0 ≤ v^2+v*w+w^2 := by nlinarith [sq_nonneg (v+w)]
      nlinarith [mul_nonneg (show 0 ≤ s-(u+7) by omega) (show 0 ≤ 7*(s+u+7)-15 by omega)]
    exact ⟨s,v,w,by unfold s;omega,lt,e,by unfold s v w;omega,by unfold s v w;omega,
      by unfold s v w;omega,by unfold s v w;omega⟩
  have no' : ¬ ∃ d t : ℕ, 0 < t ∧ q.toNat = d^2*t ∧
      (∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2) := by
    rw [← h₁]
    rwa [Int.toNat_of_nonneg hq]
  rcases h₃ n (by omega) u q hu hq eq last no' with
    ⟨s,d,t,hs,lt,ht,hp,e,b⟩|⟨s,v,w,hs,lt,e,g,i,j,k,_⟩
  · obtain ⟨v,w,h⟩ := (h₁ (d^2*t)).mpr ⟨d,t,ht,rfl,hp⟩
    push_cast at h
    obtain ⟨x,y,f,r⟩ := orient n s v w hs (by rw [← h];linarith) (by rw [← h];linarith)
    exact ⟨s,x,y,hs,lt,f,r⟩
  · exact ⟨s,v,w,hs,lt,e,g,i,j,k⟩

end OMA.R_oeis_a213525_R1_H2_R1_H4_R1
