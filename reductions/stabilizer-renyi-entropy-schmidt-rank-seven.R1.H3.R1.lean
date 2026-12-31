import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1
import Mathlib

namespace OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1
open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate

/- 用奇 Pauli 标签构造两个探针。谱归一化后使用 Saturnboots
   《Computational-basis optimality of nonlocal stabilizer entropy
   at Schmidt rank at most eight》§§6–16 的带符号估计。 -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ μ : Fin 7 → ℝ, (∀ i, 0 < μ i) →
    (∀ i j, i ≤ j → μ j ≤ μ i) →
    ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let L i j k := B (fun p => let m := M p; Complex.normSq (m 0 i*m j k-m 0 j*m i k+m 0 k*m i j)) / 3
    let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
    let V := max (T 1-2) 0
    let W := max (T 1+T 2-4) (V/2)
    let P p i j := Complex.normSq (M p i j)
    let D p := P p 0 1+P p 0 2
    let u := B fun p => P p 0 1*(1-P p 0 1)
    let v := B fun p => D p*(1-D p)
    let S := B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
    let t := μ 5*μ 6
    let G i j := (μ i^2-μ j^2)/t
    let h := G 0 1
    let k := G 1 2
    let q := G 2 3
    let b := μ 4^2/t
    let s := max (h*q-17*b*G 5 6) 0
    let r i := μ i^2
    let Z := 7*(∑ i, μ i^4)^2-6*(∑ i, μ i^8)+168*(
      r 0*r 1*r 2*r 3+r 0*r 1*r 4*r 5+r 0*r 2*r 4*r 6+r 0*r 3*r 5*r 6+
      r 1*r 2*r 5*r 6+r 1*r 3*r 4*r 6+r 2*r 3*r 4*r 5)
    S ≤ 5+17*v →
    stabilizerPurity (applyLocalUnitary U (fun x y => conj (U x y)) (psiCB n n μ)) -
      Z ≤ -t^4 * ((12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +((h*q)^2+12*s^2)*v -(144*V*(k*(h+k+q))+(168*h*q-24*s)*W-168*((V+2*W)*b^2+W*b*(h+2*k+3*q))))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsUnitary U →
    let A (i : Fin 7) y := U y (binBasis n i)
    let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
      let x := fun k => xor (y k) (pauliFlips (p k))
      conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
    let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
      if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
    let L i j k := B (fun p => let m := M p; Complex.normSq (m 0 i*m j k-m 0 j*m i k+m 0 k*m i j)) / 3
    let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
    let V := max (T 1-2) 0
    let W := max (T 1+T 2-4) (V/2)
    let P p i j := Complex.normSq (M p i j)
    let D p := P p 0 1+P p 0 2
    let u := B fun p => P p 0 1*(1-P p 0 1)
    let v := B fun p => D p*(1-D p)
    let S := B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
    10*V ≤ 21*u ∧ 15*max W V ≤ 128*v ∧ S ≤ 5+17*v

def H3 : Prop :=
  ∀ h k q b s V W u v : ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ q → 1 ≤ b →
    0 ≤ s → s ≤ h*q → h*q-s ≤ 17*(b^2-1) →
    0 ≤ V → V ≤ 2*W → 10*V ≤ 21*u → 15*max W V ≤ 128*v →
    0 ≤ (12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +((h*q)^2+12*s^2)*v -(144*V*(k*(h+k+q))+(168*h*q-24*s)*W-168*((V+2*W)*b^2+W*b*(h+2*k+3*q)))

section
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1.H3 := by
  intro phys geom bound n hn μ hp hsort _ U hu
  let A (i : Fin 7) y := U y (binBasis n i)
  let M (p : Fin n → Fin 4) i j := ∑ y : Fin n → Bool,
    let x := fun k => xor (y k) (pauliFlips (p k))
    conj (A i y) * (∏ k, pauliPhase (p k) (x k)) * conj (A j x)
  let B (f : (Fin n → Fin 4) → ℝ) := 2*(2:ℝ)⁻¹^n * ∑ p,
    if (∏ i, if (p i).val = 2 then (-1:ℝ) else 1) = -1 then f p else 0
  let L i j k := B (fun p => let m := M p; Complex.normSq (m 0 i*m j k-m 0 j*m i k+m 0 k*m i j)) / 3
  let T j := L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6
  let V := max (T 1-2) 0
  let W := max (T 1+T 2-4) (V/2)
  let P p i j := Complex.normSq (M p i j)
  let D p := P p 0 1+P p 0 2
  let u := B fun p => P p 0 1*(1-P p 0 1)
  let v := B fun p => D p*(1-D p)
  let S := B fun p => D p*∑ i, ∑ j, if i<j ∧ j<6 then P p i j else 0
  let t := μ 5*μ 6
  let G i j := (μ i^2-μ j^2)/t
  let h := G 0 1
  let k := G 1 2
  let q := G 2 3
  let b := μ 4^2/t
  let s := max (h*q-17*b*G 5 6) 0
  let r i := μ i^2
  let Z := 7*(∑ i, μ i^4)^2-6*(∑ i, μ i^8)+168*(
    r 0*r 1*r 2*r 3+r 0*r 1*r 4*r 5+r 0*r 2*r 4*r 6+r 0*r 3*r 5*r 6+
    r 1*r 2*r 5*r 6+r 1*r 3*r 4*r 6+r 2*r 3*r 4*r 5)
  have geom' : 10*V ≤ 21*u ∧ 15*max W V ≤ 128*v ∧ S ≤ 5+17*v := geom n hn U hu
  obtain ⟨p,pr,f⟩ := geom'
  have hm : 0 < μ 5 * μ 6 := mul_pos (hp 5) (hp 6)
  have hle (i j : Fin 7) (h : i ≤ j) : 0 ≤ G i j :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hp j).le (hsort i j h) _)) hm.le
  have a := hle 0 1 (by decide)
  have hb := hle 1 2 (by decide)
  have c := hle 2 3 (by decide)
  have m := hsort 4 5 (by decide)
  have ts := hsort 5 6 (by decide)
  have z : 1 ≤ b := by
    dsimp only [b, t]
    rw [ le_div_iff₀ hm, one_mul, sq]
    exact mul_le_mul m (ts.trans m) (hp 6).le (hp 4).le
  have m5 := hp 5
  have m6 := hp 6
  have w : b * G 5 6 ≤ (b)^2 - 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (sub_nonneg.mpr (pow_le_pow_left₀ (hp 5).le m 2)) (sq_nonneg (μ 4))
    have h2 := mul_le_mul_of_nonneg_right
      (sub_nonneg.mpr (pow_le_pow_left₀ (hp 5).le m 2)) (sq_nonneg (μ 6))
    dsimp only [b,G,t]
    field_simp
    linarith only [h1,h2]
  have sh : s ≤ G 0 1 * G 2 3 :=
    max_le (sub_le_self _ (mul_nonneg (by linarith only [z]) (hle 5 6 (by decide)))) (mul_nonneg a c)
  have sn : 0 ≤ s := le_max_right _ _
  have sg : G 0 1 * G 2 3 - s ≤ 17*((b)^2 - 1) := by
    have h : G 0 1 * G 2 3 - 17 * b * G 5 6 ≤ s := le_max_left _ _
    linarith only [h,w]
  have vx : 0 ≤ V := le_max_right _ _
  have vy : V ≤ 2 * W := by
    have e : V / 2 ≤ W := le_max_right _ _
    linarith only [e]
  have paid := bound h k q b s V W u v a hb c z sn sh sg vx vy p pr
  have est : stabilizerPurity (applyLocalUnitary U (fun x y => conj (U x y)) (psiCB n n μ)) - Z ≤ 0 :=
    (phys n hn μ hp hsort U hu f).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hm.le 4)) paid)
  apply (sub_nonpos.mp est).trans_eq
  dsimp only [Z,r]
  simp [Fin.sum_univ_succ] <;> ring
end

end OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1
