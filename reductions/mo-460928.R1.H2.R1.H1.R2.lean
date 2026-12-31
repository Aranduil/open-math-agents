import OMAReductions.R_mo_460928_R1_H2_R1
import Mathlib

/-!
# Recovering the large pair in a fifth-power collision

Source: https://mathoverflow.net/questions/460928
Credit: @retiredrats
Uses the canonical ordering and the mod-30 gap of mo-460928.R1 and
the small-minimum branch of @walterreade's mo-460928.R1.H2.R1.

Set y=b-d, 30q=c+d-a-b and m=a+30q. Then c=m+y. H1 forces
y < 148699 m / 851301 even when c=d. In H2 the first square
recovers b²+d², and the second square recovers b+d. Hence one
need only inspect divisors y of m^5-a^5 in this short range.
H3 is a finite check. H4 retains the unbounded q and uses no
independently quantified large summands b,d.
-/

namespace OMA.R_mo_460928_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → c ≤ d → d < b →
    a^5 + b^5 = c^5 + d^5 → 1000000 * (b-d) < 148699 * c

def H2 : Prop :=
  ∀ a b c d y m : ℕ, a ≤ c → 0 < y → b = d+y → c = m+y →
    a^5 + b^5 = c^5 + d^5 →
    let v := 4*(c^5-a^5)+y^5
    let z := (v / (5*y)).sqrt
    let s := (2*z-y^2).sqrt
    m^5 % y = a^5 % y ∧ v = 5*y*z^2 ∧ 2*z = s^2+y^2 ∧ s = b+d

def H3 : Prop :=
  ∀ a q y : ℕ, 1 ≤ a → a ≤ 300 → 1 ≤ q → q ≤ 8 → 1 ≤ y →
    851301*y < 148699*(a + 30*q) → (a+30*q)^5 % y = a^5 % y →
    let v := 4*((a+30*q+y)^5-a^5)+y^5
    let z := (v / (5*y)).sqrt
    let s := (2*z-y^2).sqrt
    v = 5*y*z^2 → 2*z ≠ s^2+y^2

def H4 : Prop :=
  ∀ a q y : ℕ, 1 ≤ a → a ≤ 300 → 8 < q → 1 ≤ y →
    851301*y < 148699*(a + 30*q) → (a+30*q)^5 % y = a^5 % y →
    let c := a+30*q+y
    let v := 4*(c^5-a^5)+y^5
    let z := (v / (5*y)).sqrt
    let s := (2*z-y^2).sqrt
    v = 5*y*z^2 → 2*z = s^2+y^2 → 2*c+y ≤ s →
    Odd (a+(s+y)/2) → Nat.gcd (Nat.gcd a ((s+y)/2)) (Nat.gcd c ((s-y)/2)) ≠ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_460928_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 a b c d ha300 ha hac hcd hdb _ hsum h30 hprim hodd he
  obtain ⟨q, hq⟩ := h30
  let y := b-d
  have hy : 0 < y := by dsimp [y]; omega
  have hq1 : 1 ≤ q := by omega
  have hb : b = d+y := by dsimp [y]; omega
  have hc : c = a+30*q+y := by omega
  have bound := h1 a b c d ha hcd hdb he
  have hsize : 851301*y < 148699*(a+30*q) := by dsimp [y] at *; omega
  obtain ⟨hm,hv,hz,hs⟩ := h2 a b c d y (a+30*q) (Nat.le_of_lt hac) hy hb hc he
  subst c
  by_cases small : q ≤ 8
  · exact h3 a q y ha ha300 hq1 small hy hsize hm hv hz
  · have tail := h4 a q y ha ha300 (by omega) hy hsize hm hv hz
    rw [hs] at tail
    apply tail (by omega)
    · rwa [show (b+d+y)/2 = b by omega]
    · rwa [show (b+d+y)/2 = b by omega, show (b+d-y)/2 = d by omega]

end OMA.R_mo_460928_R1_H2_R1_H1_R2
