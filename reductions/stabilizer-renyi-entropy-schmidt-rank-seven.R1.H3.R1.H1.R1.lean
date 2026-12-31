import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1
import Mathlib

namespace OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ μ : Fin 7 → ℝ, (∀ i, 0 < μ i) →
    (∀ i j, i ≤ j → μ j ≤ μ i) →
    ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y:= U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j:= ∑ y : Fin n → Bool,
      let x:= fun k => xor (y k) (pauliFlips (p k))
      conj (A i y)*(∏ k, pauliPhase (p k) (x k))*conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ):= 2*(2:ℝ)⁻¹^n*∑ p,
      if (∏ i, if (p i).val=2 then (-1:ℝ) else 1)=-1 then f p else 0
    let P p i j:= Complex.normSq (M p i j)
    let D p:= P p 0 1+P p 0 2
    let u:= B fun p => P p 0 1*(1-P p 0 1)
    let v:= B fun p => D p*(1-D p)
    let S:= B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
    let X (e : List (Fin 7)) :=
      let i:= e[0]?.getD 0
      let j:= e[1]?.getD 0
      let k:= e[2]?.getD 0
      let l:= e[3]?.getD 0
      B (fun p => let m:= M p; Complex.normSq (m i j*m k l-m i k*m j l+m i l*m j k))/3
    let I:= (List.sublistsLen 4 ([0,1,2,3,4,5,6] : List (Fin 7))).reverse
    let t:= μ 5*μ 6
    let G i j:= (μ i^2-μ j^2)/t
    let h:= G 0 1
    let k:= G 1 2
    let q:= G 2 3
    let b:= μ 4^2/t
    let s:= max (h*q-17*b*G 5 6) 0
    let a:= μ 3^2/t
    let c:= μ 5^2/t
    let d:= μ 6^2/t
    let r i:= μ i^2
    let Z:= 7*(∑ i, μ i^4)^2-6*(∑ i, μ i^8)+168*(
      r 0*r 1*r 2*r 3+r 0*r 1*r 4*r 5+r 0*r 2*r 4*r 6+r 0*r 3*r 5*r 6+
      r 1*r 2*r 5*r 6+r 1*r 3*r 4*r 6+r 2*r 3*r 4*r 5)
    let p : Fin 7 → ℝ:= ![a+h+k+q,a+k+q,a+q,a,b,c,d]
    let C (l : List (Fin 7)):= (I.filter (fun e => l.all (fun i => e.contains i))).foldl
      (fun z e => z+(e.filter (fun i => !l.contains i)).foldl (fun r i => r*p i)
        (X e - if (e.map Fin.val).foldl Nat.xor 0=0 then (1:ℝ) else 0)) 0
    let F:= 24*(7*C []-s*(C [0,1]+C [0,2])-k*(h+k+q)*C [0,1])
    S ≤ 5+17*v →
    stabilizerPurity (applyLocalUnitary U (fun x y => conj (U x y)) (psiCB n n μ)) -
      Z ≤ t^4*(F-((12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +((h*q)^2+12*s^2)*v))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let X (e : List (Fin 7)) :=
      let i := e[0]?.getD 0
      let j := e[1]?.getD 0
      let k := e[2]?.getD 0
      let l := e[3]?.getD 0
      B (fun p => let m := M p; Complex.normSq (m i j*m k l-m i k*m j l+m i l*m j k))/3
    let I := (List.sublistsLen 4 ([0,1,2,3,4,5,6] : List (Fin 7))).reverse
    let R (a b : List (Fin 7)) := (I.filter (fun e => a.all (fun i => e.contains i) &&
      b.all (fun j => !e.contains j))).foldl (fun r e => r+X e) (0:ℝ)
    (∀ e ∈ I, 0 ≤ X e) ∧
    (∀ i j k, i < j → j < k → R [i,j,k] [] ≤ 1) ∧
    (∀ i j, i < j → R [] [i,j] ≤ 1) ∧
    (∀ i j, i ≠ j → R [i] [j] ≤ 2)

def H3 : Prop :=
  ∀ X : List (Fin 7) → ℝ,
    let I := (List.sublistsLen 4 ([0,1,2,3,4,5,6] : List (Fin 7))).reverse
    let R (a b : List (Fin 7)) := (I.filter (fun e => a.all (fun i => e.contains i) &&
      b.all (fun j => !e.contains j))).foldl (fun r e => r+X e) (0:ℝ)
    ((∀ e ∈ I, 0 ≤ X e) ∧
    (∀ i j k, i < j → j < k → R [i,j,k] [] ≤ 1) ∧
    (∀ i j, i < j → R [] [i,j] ≤ 1) ∧
    (∀ i j, i ≠ j → R [i] [j] ≤ 2)) →
    ∀ h k q a b c d s : ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ q → b ≤ a → c ≤ b → d ≤ c →
    0 ≤ d → c*d = 1 → 0 ≤ s → s ≤ h*q →
    let L i j k := X [0,i,j,k]
    let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
    let V := max (T 1-2) 0
    let W := max (T 1+T 2-4) (V/2)
    let p : Fin 7 → ℝ := ![a+h+k+q,a+k+q,a+q,a,b,c,d]
    let C (l : List (Fin 7)) := (I.filter (fun e => l.all (fun i => e.contains i))).foldl
      (fun z e => z+(e.filter (fun i => !l.contains i)).foldl (fun r i => r*p i)
        (X e - if (e.map Fin.val).foldl Nat.xor 0 = 0 then (1:ℝ) else 0)) 0
    let F := 24*(7*C []-s*(C [0,1]+C [0,2])-k*(h+k+q)*C [0,1])
    F ≤ 144*V*(k*(h+k+q))+(168*h*q-24*s)*W-168*((V+2*W)*b^2+W*b*(h+2*k+3*q))

section
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1.H1 := by
  intro sector occupancy signed n hn μ hp hs U hu
  let A (i : Fin 7) y := U y (binBasis n i)
  let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
    let x := fun k => xor (y k) (pauliFlips (p k))
    conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
  let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
    if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
  let P p i j := Complex.normSq (M p i j)
  let D p := P p 0 1+P p 0 2
  let u := B fun p => P p 0 1*(1-P p 0 1)
  let v := B fun p => D p*(1-D p)
  let S := B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
  let X (e : List (Fin 7)) :=
    let i := e[0]?.getD 0
    let j := e[1]?.getD 0
    let k := e[2]?.getD 0
    let l := e[3]?.getD 0
    B (fun p => let m := M p; Complex.normSq (m i j*m k l-m i k*m j l+m i l*m j k))/3
  let I := (List.sublistsLen 4 ([0,1,2,3,4,5,6] : List (Fin 7))).reverse
  let t := μ 5*μ 6
  let G i j := (μ i^2-μ j^2)/t
  let h := G 0 1
  let k := G 1 2
  let q := G 2 3
  let b := μ 4^2/t
  let s := max (h*q-17*b*G 5 6) 0
  let a := μ 3^2/t
  let c := μ 5^2/t
  let d := μ 6^2/t
  let r i := μ i^2
  let Z := 7*(∑ i, μ i^4)^2-6*(∑ i, μ i^8)+168*(
    r 0*r 1*r 2*r 3+r 0*r 1*r 4*r 5+r 0*r 2*r 4*r 6+r 0*r 3*r 5*r 6+
    r 1*r 2*r 5*r 6+r 1*r 3*r 4*r 6+r 2*r 3*r 4*r 5)
  let L i j k := X [0,i,j,k]
  let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
  let V := max (T 1-2) 0
  let W := max (T 1+T 2-4) (V/2)
  let p : Fin 7 → ℝ := ![a+h+k+q,a+k+q,a+q,a,b,c,d]
  let C (l : List (Fin 7)) := (I.filter (fun e => l.all (fun i => e.contains i))).foldl
    (fun z e => z+(e.filter (fun i => !l.contains i)).foldl (fun r i => r*p i)
      (X e - if (e.map Fin.val).foldl Nat.xor 0 = 0 then (1:ℝ) else 0)) 0
  let F := 24*(7*C []-s*(C [0,1]+C [0,2])-k*(h+k+q)*C [0,1])
  dsimp only
  intro six
  have ht : 0 < t := mul_pos (hp 5) (hp 6)
  have ord (i j : Fin 7) (ij : i ≤ j) : μ j^2/t ≤ μ i^2/t :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hp j).le (hs i j ij) 2) ht.le
  have gap (i j : Fin 7) (ij : i ≤ j) : 0 ≤ G i j :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hp j).le (hs i j ij) 2)) ht.le
  have ha : 0 ≤ h := gap 0 1 (by decide)
  have hc : 0 ≤ q := gap 2 3 (by decide)
  have hb : 0 ≤ b := div_nonneg (sq_nonneg _) ht.le
  have hd : 0 ≤ d := div_nonneg (sq_nonneg _) ht.le
  have cd : c*d = 1 := by
    dsimp only [c,d]
    rw [div_mul_div_comm, ← mul_pow, ← sq]
    exact div_self (pow_ne_zero 2 ht.ne')
  have sh : s ≤ h*q := max_le
    (sub_le_self _ (mul_nonneg (by positivity) (gap 5 6 (by decide)))) (mul_nonneg ha hc)
  have f : F ≤ 144*V*(k*(h+k+q))+(168*h*q-24*s)*W-168*((V+2*W)*b^2+W*b*(h+2*k+3*q)) :=
    signed X (occupancy n hn U hu) h k q a b c d s ha (gap 1 2 (by decide)) hc
      (ord 3 4 (by decide)) (ord 4 5 (by decide)) (ord 5 6 (by decide)) hd cd (le_max_right _ _) sh
  have step := sector n hn μ hp hs U hu six
  apply step.trans
  have cmp : t^4 * (F-((12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +((h*q)^2+12*s^2)*v)) ≤ -t^4 * ((12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +((h*q)^2+12*s^2)*v -(144*V*(k*(h+k+q))+(168*h*q-24*s)*W-168*((V+2*W)*b^2+W*b*(h+2*k+3*q)))) := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [f]) (pow_nonneg ht.le _)
  exact cmp
end

end OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1
