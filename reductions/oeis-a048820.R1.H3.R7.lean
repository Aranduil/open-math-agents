import OMAReductions.R_oeis_a048820_R1

/-! A fixed six-bit word must be underrepresented at arbitrarily long prefixes of the binary ordinate of a crossing if there are two distinct crossings. The 64 exact Stern–Brocot block gains have product at least 2^400. Based on the crossing formulation of @julianibarz. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R7
open Set OMA.S_oeis_a048820
def H1 : Prop :=
  let blocks : ℕ → ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ rec j => j%64 :: rec (j/64))
  let frequency : ℝ → ℕ → ℕ → ℕ := fun y n i => (blocks (n/6) (⌊(2:ℝ)^n*y⌋₊/2^(n%6))).count i
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ z∈Icc (24/55:ℝ) (7/16),f z=(4+z)/(12-5*z) →
    ∀ i : Fin 64, ∃ base : ℕ,∀ n>base,n/396≤frequency ((4+z)/(12-5*z)) n i

def H2 : Prop :=
  let blocks : ℕ → ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ rec j => j%64 :: rec (j/64))
  let frequency : ℝ → ℕ → ℕ → ℕ := fun y n i => (blocks (n/6) (⌊(2:ℝ)^n*y⌋₊/2^(n%6))).count i
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (0:ℝ) 1,f x=(4+x)/(12-5*x) →
    ∀ y∈Ioo (0:ℝ) 1,f y=(4+y)/(12-5*y) → x<y →
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=(4+z)/(12-5*z) ∧ ∃ i : Fin 64,
      ∀ base : ℕ,∃ n>base,frequency ((4+z)/(12-5*z)) n i<n/396

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro regular obstruction f hf x hx cx y hy cy
  have single (a b : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
      (ca : f a=(4+a)/(12-5*a)) (cb : f b=(4+b)/(12-5*b)) (lt : a<b) : False := by
    obtain ⟨z,hz,eq,i,rarity⟩:=obstruction f hf a ha ca b hb cb lt
    obtain ⟨base,freq⟩:=regular f hf z hz eq i
    obtain ⟨n,hn,low⟩:=rarity base
    exact (not_lt_of_ge (freq n hn)) low
  rcases lt_trichotomy x y with lt|eq|lt
  · exact False.elim (single x y hx hy cx cy lt)
  · exact eq
  · exact False.elim (single y x hy hx cy cx lt)
end OMA.R_oeis_a048820_R1_H3_R7
