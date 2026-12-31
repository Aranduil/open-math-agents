import OMAReductions.R_mo_515117_R2

/-!
# Prime quadruplets: one target for each four-member block
Source: https://mathoverflow.net/questions/515117
Credit: @retiredrats

Building on the sufficient distinct-start criterion of @i-qedaudit in
mo-515117.R1, this normalized additive criterion is exact. Only the first
two indices must be different, and two summands are also allowed.
For a block of four targets it suffices to settle the one ending in 22
modulo 30. H3 covers the initial segment, and for arbitrarily large
targets it suffices to find a quadruplet start in a window of length
760347 in the normalized coordinates. H4 only concerns longer gaps.
-/

namespace OMA.R_mo_515117_R2_H2_R1

def H1 : Prop :=
  ∀ Q : ℕ → Prop,
    (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) →
  let B := fun i : ℕ => (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime
  ∀ d : ℕ,
    ((∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = 30*d+22) ↔
    ((∃ a b : ℕ, B a ∧ B b ∧ a ≠ b ∧ a+b = d) ∨
     (∃ a b c e : ℕ, B a ∧ B b ∧ B c ∧ B e ∧ a ≠ b ∧ a+b+c+e+1 = d))) ∧
    (((∃ a b : ℕ, B a ∧ B b ∧ a ≠ b ∧ a+b = d) ∨
     (∃ a b c e : ℕ, B a ∧ B b ∧ B c ∧ B e ∧ a ≠ b ∧ a+b+c+e+1 = d)) →
    ∀ s ∈ ({0,2,6,8} : Finset ℕ), ∃ T : Finset ℕ, T.card ≤ 4 ∧
      (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = 30*d+22+s)

def H2 : Prop :=
  ∀ Q : ℕ → Prop,
    (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) →
  ∀ d : ℕ, 59 ≤ d → d < 1786 → (30*d+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ) →
  ∀ s ∈ ({0,2,6,8} : Finset ℕ), ∃ T : Finset ℕ, T.card ≤ 6 ∧
    (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = 30*d+22+s

def H3 : Prop :=
  let B := fun i : ℕ => (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime
  ∀ d : ℕ, 1786 ≤ d → d ≠ 1929 →
    (d < 333754000 ∨ ∃ e : ℕ, B e ∧ e+39654 ≤ d ∧ d ≤ e+800000) →
    ((∃ a b : ℕ, B a ∧ B b ∧ a ≠ b ∧ a+b = d) ∨
     (∃ a b c e : ℕ, B a ∧ B b ∧ B c ∧ B e ∧ a ≠ b ∧ a+b+c+e+1 = d))

def H4 : Prop :=
  let B := fun i : ℕ => (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime
  ∀ d : ℕ, 333754000 ≤ d → (30*d+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ) →
    (¬ ∃ e : ℕ, B e ∧ e+39654 ≤ d ∧ d ≤ e+800000) →
    ((∃ a b : ℕ, B a ∧ B b ∧ a ≠ b ∧ a+b = d) ∨
     (∃ a b c e : ℕ, B a ∧ B b ∧ B c ∧ B e ∧ a ≠ b ∧ a+b+c+e+1 = d))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_515117_R2.H2 := by
  intro h₁ h₂ h₃ h₄ Q hQ A hA
  have form (n : ℕ) (hn : 1770 < n) (ha : A n) :
      ∃ d s : ℕ, 59 ≤ d ∧ s ∈ ({0,2,6,8} : Finset ℕ) ∧
        (30*d+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ) ∧ n = 30*d+22+s := by
    rcases (hA n).mp ha with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · refine ⟨n/30, 0, by omega, by decide, ?_, by omega⟩
      rwa [show 30*(n/30)+22 = n by omega]
    · refine ⟨n/30, 2, by omega, by decide, ?_, by omega⟩
      rwa [show 30*(n/30)+22 = n-2 by omega]
    · refine ⟨n/30, 6, by omega, by decide, ?_, by omega⟩
      rwa [show 30*(n/30)+22 = n-6 by omega]
    · refine ⟨n/30-1, 8, by omega, by decide, ?_, by omega⟩
      rwa [show 30*(n/30-1)+22 = n-8 by omega]
  have large (n : ℕ) (hn : 53580 < n) (ha : A n) :
      ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n := by
    obtain ⟨d,s,_,hs,hd,rfl⟩ := form n (by omega) ha
    have su : s ≤ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    apply (h₁ Q hQ d).2 _ s hs
    have hne : d ≠ 1929 := by
      intro he
      subst d
      exact (by decide : (30*1929+22)%7 ∉ ({4,5,6,0,1} : Finset ℕ)) hd
    by_cases h : d < 333754000
    · exact h₃ d (by omega) hne (Or.inl h)
    · by_cases hh : ∃ e : ℕ,
          ((30*e+11).Prime ∧ (30*e+13).Prime ∧ (30*e+17).Prime ∧ (30*e+19).Prime) ∧
          e+39654 ≤ d ∧ d ≤ e+800000
      · exact h₃ d (by omega) hne (Or.inr hh)
      · exact h₄ d (by omega) hd hh
  refine ⟨?_, large⟩
  intro n hn ha
  by_cases h : 53580 < n
  · obtain ⟨T,c,v,e⟩ := large n h ha
    exact ⟨T, by omega, v, e⟩
  obtain ⟨d,s,l,hs,hd,rfl⟩ := form n hn ha
  exact h₂ Q hQ d l (by omega) hd s hs

end OMA.R_mo_515117_R2_H2_R1
