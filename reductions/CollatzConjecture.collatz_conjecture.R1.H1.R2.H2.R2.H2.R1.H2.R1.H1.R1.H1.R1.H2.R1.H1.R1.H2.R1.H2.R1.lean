import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n:ℕ), n % 2 = 0 → n % 2 ≠ 0 → 300<n→n%4608∈[167,347,743,1607]→n%73728∉[347,1607,4955,6215,9383,9563,10823,13991,14171,14567,15431,18779,20039,23387,23783,27995,29255,32423,32999,37211,38471,41639,46427,47687,50855,52295,55643,56903,60251,64859,65255,66119,69287,69863,70727]→n%124416∉[10823,18599,23783,65255,69467,93767,101543,110939]→n%147456∉[24647,32603,42215,133799]→n%294912∉[78503,9959,248999,249575,33863,185063,41819,264263,193703,272219,198887,129191,134375]→n%243≠167→n%1594323≠542705→n%64=39→n%2187∉[239,968]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n:ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 300<n→n%4608∈[167,347,743,1607]→n%73728∉[347,1607,4955,6215,9383,9563,10823,13991,14171,14567,15431,18779,20039,23387,23783,27995,29255,32423,32999,37211,38471,41639,46427,47687,50855,52295,55643,56903,60251,64859,65255,66119,69287,69863,70727]→n%124416∉[10823,18599,23783,65255,69467,93767,101543,110939]→n%147456∉[24647,32603,42215,133799]→n%294912∉[78503,9959,248999,249575,33863,185063,41819,264263,193703,272219,198887,129191,134375]→n%243≠167→n%1594323≠542705→n%64=39→n%2187∉[239,968]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
