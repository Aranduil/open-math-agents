import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n:ℕ), n % 2 = 0 → 300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323≠486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→((131072*n-142459)/177147)%81=3→¬(∃ w:List ℕ,3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=> (e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=(9*((131072*n-142459)/177147)+5)/4;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→((131072*n-142459)/177147)%243=3→¬(∃ j : ℕ, 3 ≤ j ∧ j ≤ 6 ∧ ∃ w : List ℕ, 3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=>(e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=3^j*(((131072*n-142459)/177147)+1)/2^j-1;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n:ℕ), n % 2 ≠ 0 → 300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323≠486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→((131072*n-142459)/177147)%81=3→¬(∃ w:List ℕ,3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=> (e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=(9*((131072*n-142459)/177147)+5)/4;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→((131072*n-142459)/177147)%243=3→¬(∃ j : ℕ, 3 ≤ j ∧ j ≤ 6 ∧ ∃ w : List ℕ, 3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=>(e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=3^j*(((131072*n-142459)/177147)+1)/2^j-1;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
