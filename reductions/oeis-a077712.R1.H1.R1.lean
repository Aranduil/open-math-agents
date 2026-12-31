import OMAReductions.R_oeis_a077712_R1

/-! A first nonbinary one-digit extension must leave a terminal squarefree permutation.
Two smaller explicit binary extensions must have distinct prime-square divisors. -/
namespace OMA.R_oeis_a077712_R1_H1_R1
open OMA.S_oeis_a077712

/-- The two canonical clean extensions both lie before every polluted extension. -/
def H1 : Prop := ∀ x m d : ℕ, 0 < x → (∀ a ∈ Nat.digits 10 x, a ≤ 1) → 2 ≤ d →
    (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {d} →
    let c := fun e : ℕ => 10^(Nat.digits 10 x).length + Nat.ofDigits 10 (List.replicate ((Nat.digits 10 x).count 1 + e - 1) 1)
    (c 0).Coprime (c 1) ∧ ∀ e ≤ 1, x < c e ∧ c e < m ∧ ContainsDigits x (c e)

/-- At the last squarefree permutation, beat the least polluted extension in the
remaining case where both canonical cleaner candidates have square factors. -/
def H2 : Prop := ∀ n m d : ℕ, let x := term n
    (∀ a ∈ Nat.digits 10 x, a ≤ 1) → 2 ≤ d → Squarefree m →
    (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {d} →
    (∀ y : ℕ, Squarefree y → (Nat.digits 10 y : Multiset ℕ) = Nat.digits 10 x → y ≤ x) →
    (∀ y b : ℕ, 2 ≤ b → Squarefree y → (Nat.digits 10 y : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {b} → m ≤ y) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p^2 ∣ 10^(Nat.digits 10 x).length + Nat.ofDigits 10 (List.replicate ((Nat.digits 10 x).count 1 - 1) 1) ∧
      q^2 ∣ 10^(Nat.digits 10 x).length + Nat.ofDigits 10 (List.replicate ((Nat.digits 10 x).count 1) 1)) →
    ∃ y e : ℕ, e ≤ 1 ∧ x < y ∧ y < m ∧ Squarefree y ∧
      (Nat.digits 10 y : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {e}

theorem main : H1 → H2 → OMA.R_oeis_a077712_R1.H1 := by
  intro canonical critical n m d hbin hxm hsf hd he
  let x := term n
  change x < m at hxm
  change (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {d} at he
  by_contra hno
  have hx : 0 < x := by
    by_contra! hz
    have hx0 : x = 0 := by omega
    have hdm : d ∈ Nat.digits 10 m := by change d ∈ (Nat.digits 10 m : Multiset ℕ); simp [he]
    have hm : m ≠ 1 := by
      rintro rfl
      have hh : Nat.digits 10 1 = [1] := by decide
      rw [hh] at hdm
      simp only [List.mem_singleton] at hdm
      omega
    exact hno ⟨1,by change x < 1; omega,by omega,by simp,by change (Nat.digits 10 x : Multiset ℕ) ≤ _; simp [hx0]⟩
  let c := fun e : ℕ => 10^(Nat.digits 10 x).length + Nat.ofDigits 10 (List.replicate ((Nat.digits 10 x).count 1 + e - 1) 1)
  obtain ⟨hcop,hbounds⟩ := canonical x m d hx hbin hd he
  have blocked (e : ℕ) (h : e ≤ 1) : ∃ p : ℕ, p.Prime ∧ p^2 ∣ c e := by
    have hn : ¬Squarefree (c e) := fun hs => hno ⟨_,(hbounds e h).1,(hbounds e h).2.1,hs,(hbounds e h).2.2⟩
    simpa [Nat.squarefree_iff_prime_squarefree, pow_two] using hn
  obtain ⟨p,hp,hp2⟩ := blocked 0 (by decide)
  obtain ⟨q,hq,hq2⟩ := blocked 1 (by decide)
  have hlen {a b : ℕ} (h : (Nat.digits 10 a).length < (Nat.digits 10 b).length) : a < b := by
    by_contra! hh; exact h.not_ge (Nat.le_length_digits_le 10 b a hh)
  have hcard := congrArg Multiset.card he
  simp only [Multiset.card_add,Multiset.card_singleton] at hcard
  change (Nat.digits 10 m).length = (Nat.digits 10 (term n)).length + 1 at hcard
  obtain ⟨y,e,_,hxy,hym,hys,hyd⟩ := critical n m d hbin hd hsf he (by
    intro y hys hye; by_contra! hxy
    have hyc := congrArg Multiset.card hye
    change (Nat.digits 10 y).length = (Nat.digits 10 (term n)).length at hyc
    exact hno ⟨y,hxy,hlen (by omega),hys,hye.ge⟩) (by
    intro y b hb hys hye; by_contra! hym
    have hyc := congrArg Multiset.card hye
    simp only [Multiset.card_add,Multiset.card_singleton] at hyc
    change (Nat.digits 10 y).length = (Nat.digits 10 (term n)).length + 1 at hyc
    exact hno ⟨y,hlen (by omega),hym,hys,by unfold ContainsDigits; rw [hye]; exact Multiset.le_add_right _ _⟩) (by
    refine ⟨p,q,hp,hq,?_,by simpa [c] using hp2,by simpa [c] using hq2⟩
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hq2)) hcop)
  exact hno ⟨y,hxy,hym,hys,by unfold ContainsDigits; rw [hyd]; exact Multiset.le_add_right _ _⟩

end OMA.R_oeis_a077712_R1_H1_R1
