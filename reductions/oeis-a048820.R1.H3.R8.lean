import OMAReductions.R_oeis_a048820_R1

/-! Test whether the orbit of each reduced dyadic in the fixed-point interval eventually moves more than one unit of its initial mesh. Under two crossings, a dyadic of least denominator between the resulting fixed points violates that test. Related to the rational-iteration criterion of Gayfulin and Shulga (Acta Arith. 195, 2020). Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R8
open Set OMA.S_oeis_a048820

def H1 : Prop := ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ m k : ℕ,k%2=1 →
    (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) → ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|

def H2 : Prop := ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f →
    ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
    ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t →
    ∃ m k : ℕ,k%2=1 ∧ (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) ∧
      ∀ i : ℕ, |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro escape trapped f hf s hs cs t ht ct
  have no (a b : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
      (ca : f a=(4+a)/(12-5*a)) (cb : f b=(4+b)/(12-5*b)) (lt : a<b) : False := by
    obtain ⟨m,k,odd,mem,stays⟩:=trapped f hf a ha ca b hb cb lt
    obtain ⟨i,out⟩:=escape f hf m k odd mem
    exact (not_lt_of_ge (stays i)) out
  rcases lt_trichotomy s t with lt|eq|gt
  · exact False.elim (no s t hs ht cs ct lt)
  · exact eq
  · exact False.elim (no t s ht hs ct cs gt)
end OMA.R_oeis_a048820_R1_H3_R8
