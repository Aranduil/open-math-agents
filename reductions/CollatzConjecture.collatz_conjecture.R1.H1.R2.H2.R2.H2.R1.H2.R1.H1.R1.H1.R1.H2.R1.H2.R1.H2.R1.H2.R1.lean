import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n:ℕ), n % 2 = 0 → n % 2 ≠ 0 → 300<n→n%4608∈[1787,1895,2075,2471]→n%73728∉[1787,2075,2471,6683,7079,11687,15899,16295,20219,20903,25115,25511,29435,30119,34043,34331,38651,39335,43259,43547,48551,52763,57083,57767,61799,61979,62375,66983,70907,71195]→n%124416∉[2075,34151,39335,61691,80807,85019,103163,117095]→n%147456∉[6503,98555,108455,121595]→n%294912∉[89339,20507,246119,181607,260123,265127,121703,195611,200615,135419,213755]→n%243≠167→n%1594323≠542705→n%64=39→n%2187∉[239,968]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n:ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 300<n→n%4608∈[1787,1895,2075,2471]→n%73728∉[1787,2075,2471,6683,7079,11687,15899,16295,20219,20903,25115,25511,29435,30119,34043,34331,38651,39335,43259,43547,48551,52763,57083,57767,61799,61979,62375,66983,70907,71195]→n%124416∉[2075,34151,39335,61691,80807,85019,103163,117095]→n%147456∉[6503,98555,108455,121595]→n%294912∉[89339,20507,246119,181607,260123,265127,121703,195611,200615,135419,213755]→n%243≠167→n%1594323≠542705→n%64=39→n%2187∉[239,968]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
