import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3

/-!
Split H3 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3_H3_R1

open Finset
open Finset
open Erdos1052.AurifeuilleTower
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)
open Finset
open Finset
open Finset Erdos1052.AurifeuilleTower
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower
open Finset
open Finset
open Finset
open Finset
open Finset OMA.LayerBudget
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset Erdos1052.AurifeuilleTower
open Finset Erdos1052.AurifeuilleTower
open Finset Erdos1052.AurifeuilleTower
open Finset
open Finset OMA.LayerBudget
open Finset
open Finset
open Finset Erdos1052.AurifeuilleTower
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset OMA.GaussianGrid
open Finset OMA.GaussianGrid
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset OMA.GaussianPair
open Finset OMA.GaussianPair
open Finset
open Finset

def H1 : Prop :=
  ∀ {p n den C D i j : ℕ}, p ≤ 300 → ∀ {L R : Finset ℕ}, p.Prime → 3≤p → p<100000000000000000 →
    ((n=3 ∧ den=4 ∧ p∉([37,149,257,1171,2341,4703,149839,599359,5162221,9589693] : List ℕ)) ∨ (n=4 ∧ den=8 ∧ p∉([13,53,103,107,109,827,1721,3467,6607,6949,13219,55009,55147,209717,209719,211369,419483,838969,845623,1677727,1690933,1691141,1691243,1745479,1760233,1760309,1760449,3355453,3355853,3355873,3382277,3490957,3520483,3520607,6710887,6711713,6712129,6764981,7040933,13421917,13423451,13424231,13527457,13963853,14081861,26843623,26848513,27054913,28163777,53697079,55855531,56327441,107393851,112668649,225309803,225337267,429551623,429576233,450674591,859150801,1731834941,1802478311,1802698361,3436403357,3604956629,6872825969,13745612603,13746412397,13746412807,115372695029] : List ℕ))) →
    5*p^2<2^(2*Nat.log 2 p+n) → 2^(2*Nat.log 2 p+n)<10*p^2 →
    2^(2*Nat.log 2 p+n)≤10*p*2^Nat.log 2 p →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
    C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
    |(∏q∈L, (1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000 →
    |(∏q∈R, (1+1/(q:ℚ)))-(5/(den:ℚ))*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000 → False

def H2 : Prop :=
  ∀ {p n den C D i j : ℕ}, 300 < p → ∀ {L R : Finset ℕ}, p.Prime → 3≤p → p<100000000000000000 →
    ((n=3 ∧ den=4 ∧ p∉([37,149,257,1171,2341,4703,149839,599359,5162221,9589693] : List ℕ)) ∨ (n=4 ∧ den=8 ∧ p∉([13,53,103,107,109,827,1721,3467,6607,6949,13219,55009,55147,209717,209719,211369,419483,838969,845623,1677727,1690933,1691141,1691243,1745479,1760233,1760309,1760449,3355453,3355853,3355873,3382277,3490957,3520483,3520607,6710887,6711713,6712129,6764981,7040933,13421917,13423451,13424231,13527457,13963853,14081861,26843623,26848513,27054913,28163777,53697079,55855531,56327441,107393851,112668649,225309803,225337267,429551623,429576233,450674591,859150801,1731834941,1802478311,1802698361,3436403357,3604956629,6872825969,13745612603,13746412397,13746412807,115372695029] : List ℕ))) →
    5*p^2<2^(2*Nat.log 2 p+n) → 2^(2*Nat.log 2 p+n)<10*p^2 →
    2^(2*Nat.log 2 p+n)≤10*p*2^Nat.log 2 p →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p) →
    C*(∏q∈L,(q+1))=2^i*p*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*p*(∏q∈R,q) →
    |(∏q∈L, (1+1/(q:ℚ)))-((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000 →
    |(∏q∈R, (1+1/(q:ℚ)))-(5/(den:ℚ))*((p:ℚ)/(2^Nat.log 2 p:ℕ))|≤1/100000000000000000000 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2 p n den C D i j
  by_cases h : p ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R3_H3_R1
