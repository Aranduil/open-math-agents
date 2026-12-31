import OMAReductions.R_oeis_a048820_R1

/-! An eventual separation test on a single binary interval suffices for the five fixed points.
For x=p/q, calculate f(x)=v/2ᵉ by the ordinary Stern–Brocot recursion. The test says
q |v q - p 2ᵉ| ≥ 2ᵉ for sufficiently large q with 27549 < 65536 x < 27550.
Two distinct fixed points would force arbitrarily large rational witnesses in that
interval by one-sided Farey approximation at an attracting side. Compare the sharper
global threshold of Gayfulin and Shulga, Theorem 4, arXiv:1811.10139.
Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R11
open Set OMA.S_oeis_a048820

def H1 : Prop := ∀ Q : ℕ→ℕ→ℕ×ℕ, ((∀ q,Q 0 q=(0,0)) ∧ (∀ p q,0<p → q≤p → Q p q=(1,0)) ∧
      (∀ p q,0<p → p<q → 2*p≤q → let v:=Q p (q-p); Q p q=(v.1,v.2+1)) ∧
      (∀ p q,0<p → p<q → q<2*p → let v:=Q (2*p-q) p; Q p q=(2^v.2+v.1,v.2+1))) →
  ∃ B : ℕ,∀ p q : ℕ,B<q → 27549*q<65536*p → 65536*p<27550*q →
    let z:=Q p q
    2^z.2+q*(p*2^z.2) ≤ q*(z.1*q) ∨ 2^z.2+q*(z.1*q) ≤ q*(p*2^z.2)

def H2 : Prop := ∃ Q : ℕ→ℕ→ℕ×ℕ, ((∀ q,Q 0 q=(0,0)) ∧ (∀ p q,0<p → q≤p → Q p q=(1,0)) ∧
      (∀ p q,0<p → p<q → 2*p≤q → let v:=Q p (q-p); Q p q=(v.1,v.2+1)) ∧
      (∀ p q,0<p → p<q → q<2*p → let v:=Q (2*p-q) p; Q p q=(2^v.2+v.1,v.2+1))) ∧
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
    ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∀ B : ℕ,
    ∃ p q : ℕ,B<q ∧ 27549*q<65536*p ∧ 65536*p<27550*q ∧
    let z:=Q p q
    q*(z.1*q)<2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2)<2^z.2+q*(z.1*q)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro separated witnessed f hf s hs cs t ht ct
  obtain ⟨Q,laws,w⟩:=witnessed
  obtain ⟨B,bound⟩:=separated Q laws
  have no (u v : ℝ) (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
      (fu : f u=(4+u)/(12-5*u)) (fv : f v=(4+v)/(12-5*v)) (lt : u<v) : False := by
    obtain ⟨p,q,high,l,r,lbad,rbad⟩:=w f hf u hu fu v hv fv lt B
    rcases bound p q high l r with h|h
    · exact (not_lt_of_ge h) lbad
    · exact (not_lt_of_ge h) rbad
  rcases lt_trichotomy s t with l|e|r
  · exact (no s t hs ht cs ct l).elim
  · exact e
  · exact (no t s ht hs ct cs r).elim
end OMA.R_oeis_a048820_R1_H3_R11
