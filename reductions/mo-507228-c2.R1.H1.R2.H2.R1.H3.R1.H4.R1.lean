import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. Seven divisor covers and two ranges of schedules.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H4_R1
open Finset
def H1 : Prop :=
  (let X : ℕ := 212497
   let V : ℕ := 576460752303423488
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 233716851400671639137360109146996736000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))
def H2 : Prop :=
  (let X : ℕ := 12239
   let V : ℕ := 536870912
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 8115168451412209692269448234270720000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 20537
   let V : ℕ := 4294967296
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 14333284537559227508423960517672960000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 29181
   let V : ℕ := 34359738368
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 519370780890381420305244686993326080000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 6577
   let V : ℕ := 67108864
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1014396056426526211533681029283840000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 76541
   let V : ℕ := 17592186044416
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 178422769851706222916581411781817139200000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 781
   let V : ℕ := 131072
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1981242297708059006901720760320000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))
def H3 : Prop := ∀ k n : ℕ, 50 ≤ k → k ≤ 229 → k.factorial ≤ n →
  ((let X : ℕ := 212497
   let V : ℕ := 576460752303423488
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 233716851400671639137360109146996736000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))) → ((let X : ℕ := 12239
   let V : ℕ := 536870912
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 8115168451412209692269448234270720000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 20537
   let V : ℕ := 4294967296
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 14333284537559227508423960517672960000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 29181
   let V : ℕ := 34359738368
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 519370780890381420305244686993326080000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 6577
   let V : ℕ := 67108864
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1014396056426526211533681029283840000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 76541
   let V : ℕ := 17592186044416
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 178422769851706222916581411781817139200000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 781
   let V : ℕ := 131072
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1981242297708059006901720760320000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))) → 
  ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n
def H4 : Prop := ∀ k n : ℕ, 230 ≤ k → k ≤ 300 → k.factorial ≤ n →
  ((let X : ℕ := 212497
   let V : ℕ := 576460752303423488
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 233716851400671639137360109146996736000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))) → ((let X : ℕ := 12239
   let V : ℕ := 536870912
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 8115168451412209692269448234270720000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 20537
   let V : ℕ := 4294967296
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 14333284537559227508423960517672960000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 29181
   let V : ℕ := 34359738368
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 519370780890381420305244686993326080000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 6577
   let V : ℕ := 67108864
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1014396056426526211533681029283840000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 76541
   let V : ℕ := 17592186044416
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 178422769851706222916581411781817139200000000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)) ∧
  (let X : ℕ := 781
   let V : ℕ := 131072
   ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ X*(V*2)*q →
     ∃ d : ℕ, 0 < d ∧ d ∣ 1981242297708059006901720760320000 ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q))) → 
  ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.H4 := by
  intro x y l h k n hl hu hn
  by_cases v : k ≤ 229
  · exact l k n hl v hn x y
  · exact h k n (by omega) hu hn x y
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H4_R1
