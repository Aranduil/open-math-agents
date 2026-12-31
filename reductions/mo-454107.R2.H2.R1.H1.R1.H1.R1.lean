import OMAReductions.R_mo_454107_R2_H2_R1_H1_R1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1

open scoped BigOperators
open MeasureTheory Complex Real Finset

def H1 : Prop :=
 let b:=√3/2;let R:Finset ℕ:={0,1,3,4,7,9};let N:={n:ℕ//0<n∧n%12∈R};let E:=Complex.exp
 let P (l:ℕ):ℂ:=[5,-1+2*I*b,1+2*I*b,-2,-1/2+I*b,-1-2*I*b,1].getD l 0
 let u (n j:ℕ) (t:ℝ):ℂ:=-2*(π:ℂ)^2*E (-I*π*t*n)*∑ l∈Icc (j+1) 6,((l:ℂ)/6-t)*P l*E (I*π*(l:ℂ)/6*n)
 let v (n j:ℕ) (t:ℝ):ℂ:=2*I*π*E (-I*π*t*n)*∑ l∈Icc (j+1) 6,P l*E (I*π*(l:ℂ)/6*n)
 let D (c d:ℝ) (x:ℕ→ℝ×ℝ) j t:=(c:ℂ)*u 0 j t+(d:ℂ)*v 0 j t+∑' n:N,(((x n.1).1:ℂ)*u n.1 j t+((x n.1).2:ℂ)*v n.1 j t)
 let F (C c d:ℝ) (g:ℝ→ℂ) x:=((C:ℂ)*(P 0*g 0+∑ j∈Icc 1 6,2*P j*g ((j:ℝ)/6))+∑ j∈range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,D c d x j t*g t).re
 let k (s t:ℝ):=(I/((b:ℂ)*((t:ℂ)+I*(2/5:ℂ))))*E (I*π*(-(4/3:ℂ)/((t:ℂ)+I*(2/5:ℂ))-I*(2/5:ℂ))*s)
 let e (s t:ℝ):=E (I*π*t*s);let f1:=F (-13/1000) 1 (11/25);let f2:=F (17/1000) 0 (-46/125)
 let G1 x y s:=f1 (e s) x+f2 (k s) y;let G2 x y s:=f2 (e s) y+f1 (k s) x
 let Q n:ℝ:=π^2/3*[1,4-4*b,0,4-4*b,1,0,0,4+4*b,0,4+4*b].getD (n%12) 0
 let q n:ℝ:=π/18*[-14*b,3+2*b,0,-3-2*b,14*b,0,0,2*b-3,0,3-2*b].getD (n%12) 0
 let S (f:ℝ→ℝ) c:=∑' n:N,if n.1≤100 then |f n.1/Q n.1|+|(deriv f n.1-q n.1*f n.1)/Q n.1+(if c&&n.1==1 then 1 else 0)| else 0
 let d (x y:ℕ→ℝ×ℝ):=∑' n:N,(|(x n.1).1-(y n.1).1|+|(x n.1).2-(y n.1).2|)
 ∃ x y:ℕ→ℝ×ℝ,Summable (fun n=>|(x n).1|+|(x n).2|)∧Summable (fun n=>|(y n).1|+|(y n).2|)∧
 (∀ n:ℕ,0<n→n%12∈R→G1 x y n=0∧(n≠1→deriv (G1 x y) n=0)∧G2 x y n=0∧deriv (G2 x y) n=0)∧
 ∀ a b:ℕ→ℝ×ℝ,(∀ n>100,a n=0∧b n=0)→d a 0<85/100→d b 0<85/100→S (G1 a b) true<11/10^8→S (G2 a b) false<11/10^8→
 d x a<3/10^5∧d y b<3/10^5∧|G2 a b 0-G2 x y 0|<1

def H2 : Prop :=
 let b:=√3/2;let R:Finset ℕ:={0,1,3,4,7,9};let N:={n:ℕ//0<n∧n%12∈R};let E:=Complex.exp;let P (l:ℕ):ℂ:=[5,-1+2*I*b,1+2*I*b,-2,-1/2+I*b,-1-2*I*b,1].getD l 0;let u (n j:ℕ) (t:ℝ):ℂ:=-2*(π:ℂ)^2*E (-I*π*t*n)*∑ l∈Icc (j+1) 6,((l:ℂ)/6-t)*P l*E (I*π*(l:ℂ)/6*n);let v (n j:ℕ) (t:ℝ):ℂ:=2*I*π*E (-I*π*t*n)*∑ l∈Icc (j+1) 6,P l*E (I*π*(l:ℂ)/6*n);let D (c d:ℝ) (x:ℕ→ℝ×ℝ) j t:=(c:ℂ)*u 0 j t+(d:ℂ)*v 0 j t+∑' n:N,(((x n.1).1:ℂ)*u n.1 j t+((x n.1).2:ℂ)*v n.1 j t);let F (C c d:ℝ) (g:ℝ→ℂ) x:=((C:ℂ)*(P 0*g 0+∑ j∈Icc 1 6,2*P j*g ((j:ℝ)/6))+∑ j∈range 6,∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,D c d x j t*g t).re;let k (s t:ℝ):=(I/((b:ℂ)*((t:ℂ)+I*(2/5:ℂ))))*E (I*π*(-(4/3:ℂ)/((t:ℂ)+I*(2/5:ℂ))-I*(2/5:ℂ))*s);let e (s t:ℝ):=E (I*π*t*s);let f1:=F (-13/1000) 1 (11/25);let f2:=F (17/1000) 0 (-46/125);let G1 x y s:=f1 (e s) x+f2 (k s) y;let G2 x y s:=f2 (e s) y+f1 (k s) x;let Q n:ℝ:=π^2/3*[1,4-4*b,0,4-4*b,1,0,0,4+4*b,0,4+4*b].getD (n%12) 0;let q n:ℝ:=π/18*[-14*b,3+2*b,0,-3-2*b,14*b,0,0,2*b-3,0,3-2*b].getD (n%12) 0;let S (f:ℝ→ℝ) c:=∑' n:N,if n.1≤100 then |f n.1/Q n.1|+|(deriv f n.1-q n.1*f n.1)/Q n.1+(if c&&n.1==1 then 1 else 0)| else 0;let d (x y:ℕ→ℝ×ℝ):=∑' n:N,(|(x n.1).1-(y n.1).1|+|(x n.1).2-(y n.1).2|);let A:ℕ→ℤ×ℤ×ℤ×ℤ:=fun | 1=>(-670689,-6398629,-250018,4107732)|3=>(93524,564897,-186216,-65205)|4=>(-64147,121133,82883,-327822)|7=>(-1358,-16329,1980,21637)|9=>(-2933,-941,3637,2146)|12=>(3647,-34847,-6005,34369)|13=>(3183,63031,-574,-75237)|15=>(11391,27050,-11312,-34985)|16=>(-5593,13405,5916,-10981)|19=>(55,-1515,-120,1498)|21=>(-210,-634,178,748)|24=>(976,-805,-1038,106)|25=>(-824,7004,1012,-6510)|27=>(612,4536,-429,-4441)|28=>(-473,-108,400,404)|31=>(31,-113,-32,91)|33=>(-5,-106,1,99)|36=>(128,246,-115,-267)|37=>(-177,505,167,-396)|39=>(-22,472,32,-402)|40=>(-18,-166,11,165)|_=>0;let c:ℝ:=10^7;∃ a b:ℕ→ℝ×ℝ,(∀ n>100,a n=0∧b n=0)∧S (G1 a b) true<11/10^8∧S (G2 a b) false<11/10^8∧d a (fun n=>((A n).1/c,(A n).2.1/c))<22/10^6∧d b (fun n=>((A n).2.2.1/c,(A n).2.2.2/c))<22/10^6∧3<G2 a b 0

lemma pList_eq_pMatch (b : ℝ) :
    (fun l : ℕ => ([5, -1 + 2 * I * b, 1 + 2 * I * b, -2, -1 / 2 + I * b, -1 - 2 * I * b, 1] : List ℂ).getD l 0) =
    (fun | 0 => (5 : ℂ) | 1 => -1 + 2 * I * b | 2 => 1 + 2 * I * b | 3 => -2 | 4 => -1 / 2 + I * b | 5 => -1 - 2 * I * b | 6 => 1 | _ => 0) := by
  funext l
  rcases l with _ | _ | _ | _ | _ | _ | _ | l <;> rfl

lemma pos_of_gt3_sub {u v : ℝ} (h3 : 3 < u) (hd : |u - v| < 1) : 0 < v := by
  linarith [(abs_lt.mp hd).2]

lemma norm_of_close
    (u : ℕ → ℝ × ℝ) (w1 w2 : ℕ → ℝ)
    (hu : ∀ n > 100, u n = 0) (hw : ∀ n > 100, w1 n = 0 ∧ w2 n = 0)
    (huv : (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|)) < 22 / 10 ^ 6)
    (hw84 : (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|w1 n.1| + |w2 n.1|)) < 84 / 100) :
    (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|(u n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(u n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|)) < 85 / 100 := by
  let N := {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)}
  have hfinN : {n : N | n.1 ≤ 100}.Finite :=
    (Set.finite_Iic 100).preimage (Subtype.val_injective.injOn)
  have hsum_uv : Summable (fun n : N => |(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|) :=
    summable_of_ne_finset_zero (s := hfinN.toFinset) fun n hn => by
      have hgt := Nat.lt_of_not_le (by simpa using hn)
      simp [hu n.1 hgt, (hw n.1 hgt).1, (hw n.1 hgt).2]
  have hsum_w : Summable (fun n : N => |w1 n.1| + |w2 n.1|) :=
    summable_of_ne_finset_zero (s := hfinN.toFinset) fun n hn => by
      have hgt := Nat.lt_of_not_le (by simpa using hn)
      simp [(hw n.1 hgt).1, (hw n.1 hgt).2]
  have hle : ∀ n : N,
      (|(u n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(u n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|) ≤
      (|(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|) + (|w1 n.1| + |w2 n.1|) := fun n => by
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sub_zero]
    have h1 := abs_sub_le ((u n.1).1) (w1 n.1) 0
    have h2 := abs_sub_le ((u n.1).2) (w2 n.1) 0
    simp only [sub_zero] at h1 h2; linarith
  have hsum_u : Summable (fun n : N => |(u n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(u n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle (hsum_uv.add hsum_w)
  have hts := hsum_u.tsum_le_tsum hle (hsum_uv.add hsum_w)
  rw [hsum_uv.tsum_add hsum_w] at hts
  linarith

lemma tsum_tri
    (u v : ℕ → ℝ × ℝ) (w1 w2 : ℕ → ℝ)
    (hu : Summable (fun n => |(u n).1| + |(u n).2|))
    (hv : ∀ n > 100, v n = 0) (hw : ∀ n > 100, w1 n = 0 ∧ w2 n = 0)
    (huv : (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|(u n.1).1 - (v n.1).1| + |(u n.1).2 - (v n.1).2|)) < 3 / 10 ^ 5)
    (hvw : (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|(v n.1).1 - w1 n.1| + |(v n.1).2 - w2 n.1|)) < 22 / 10 ^ 6) :
    (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)},
      (|(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|)) < 6 / 10 ^ 5 := by
  let N := {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)}
  have hfinN : {n : N | n.1 ≤ 100}.Finite :=
    (Set.finite_Iic 100).preimage (Subtype.val_injective.injOn)
  have hsum_v : Summable (fun n : N => |(v n.1).1| + |(v n.1).2|) :=
    summable_of_ne_finset_zero (s := hfinN.toFinset) fun n hn => by
      simp [hv n.1 (Nat.lt_of_not_le (by simpa using hn))]
  have hsum_u : Summable (fun n : N => |(u n.1).1| + |(u n.1).2|) :=
    hu.comp_injective Subtype.val_injective
  have hsum_uv : Summable (fun n : N => |(u n.1).1 - (v n.1).1| + |(u n.1).2 - (v n.1).2|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      have h1 := abs_sub ((u n.1).1) ((v n.1).1)
      have h2 := abs_sub ((u n.1).2) ((v n.1).2)
      linarith) (hsum_u.add hsum_v)
  have hsum_vw : Summable (fun n : N => |(v n.1).1 - w1 n.1| + |(v n.1).2 - w2 n.1|) :=
    summable_of_ne_finset_zero (s := hfinN.toFinset) fun n hn => by
      have hgt := Nat.lt_of_not_le (by simpa using hn)
      simp [hv n.1 hgt, (hw n.1 hgt).1, (hw n.1 hgt).2]
  have hle : ∀ n : N,
      (|(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|) ≤
      (|(u n.1).1 - (v n.1).1| + |(u n.1).2 - (v n.1).2|) +
      (|(v n.1).1 - w1 n.1| + |(v n.1).2 - w2 n.1|) := fun n => by
    have h1 := abs_sub_le ((u n.1).1) ((v n.1).1) (w1 n.1)
    have h2 := abs_sub_le ((u n.1).2) ((v n.1).2) (w2 n.1)
    linarith
  have hsum_uw : Summable (fun n : N => |(u n.1).1 - w1 n.1| + |(u n.1).2 - w2 n.1|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle (hsum_uv.add hsum_vw)
  have hts := hsum_uw.tsum_le_tsum hle (hsum_uv.add hsum_vw)
  rw [hsum_uv.tsum_add hsum_vw] at hts
  linarith

lemma tsum40_eq (f : ℕ → ℝ) (hf : ∀ n > 40, f n = 0) :
    (∑' n : {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)}, f n.1) =
    ∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)), f k := by
  let N := {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)}
  have hfin40 : {n : N | n.1 ≤ 40}.Finite :=
    (Set.finite_Iic 40).preimage (Subtype.val_injective.injOn)
  rw [tsum_eq_sum (s := hfin40.toFinset) (fun n hn => hf n.1 (Nat.lt_of_not_le (by simpa using hn)))]
  apply Finset.sum_nbij (fun n : N => n.1)
  · intro n hn
    have hle : n.1 ≤ 40 := by simpa using hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), n.2⟩
  · intro n1 _ n2 _ heq; exact Subtype.ext heq
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, hk.2⟩, by simp; omega, rfl⟩
  · intro _ _; rfl

lemma transport_jets_pos (P1 P2 : ℕ → ℂ) (hP : P1 = P2) (x y : ℕ → ℝ × ℝ) :
    (let b : ℝ := √3 / 2
     let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
     let N := {n : ℕ // 0 < n ∧ n % 12 ∈ R}
     let E := Complex.exp
     let u (n j : ℕ) (t : ℝ) : ℂ := -2 * (π : ℂ) ^ 2 * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, ((l : ℂ) / 6 - t) * P1 l * E (I * π * (l : ℂ) / 6 * n)
     let v (n j : ℕ) (t : ℝ) : ℂ := 2 * I * π * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, P1 l * E (I * π * (l : ℂ) / 6 * n)
     let D (c d : ℝ) (x : ℕ → ℝ × ℝ) j t : ℂ := (c : ℂ) * u 0 j t + (d : ℂ) * v 0 j t + ∑' n : N, (((x n.1).1 : ℂ) * u n.1 j t + ((x n.1).2 : ℂ) * v n.1 j t)
     let F (C c d : ℝ) (g : ℝ → ℂ) (x : ℕ → ℝ × ℝ) : ℝ := ((C : ℂ) * (P1 0 * g 0 + ∑ j ∈ Icc 1 6, 2 * P1 j * g ((j : ℝ) / 6)) + ∑ j ∈ range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, D c d x j t * g t).re
     let km (s t : ℝ) : ℂ := (I / ((b : ℂ) * ((t : ℂ) + I * (2 / 5 : ℂ)))) * E (I * π * (-(4 / 3 : ℂ) / ((t : ℂ) + I * (2 / 5 : ℂ)) - I * (2 / 5 : ℂ)) * s)
     let G1 x y (s : ℝ) : ℝ := F (-13 / 1000) 1 (11 / 25) (fun t => E (I * π * t * s)) x + F (17 / 1000) 0 (-46 / 125) (km s) y
     let G2 x y (s : ℝ) : ℝ := F (17 / 1000) 0 (-46 / 125) (fun t => E (I * π * t * s)) y + F (-13 / 1000) 1 (11 / 25) (km s) x
     (∀ n : ℕ, 0 < n → n % 12 ∈ R → G1 x y n = 0 ∧ (n ≠ 1 → deriv (G1 x y) n = 0) ∧ G2 x y n = 0 ∧ deriv (G2 x y) n = 0) ∧ 0 < G2 x y 0) →
    (let b : ℝ := √3 / 2
     let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
     let N := {n : ℕ // 0 < n ∧ n % 12 ∈ R}
     let E := Complex.exp
     let u (n j : ℕ) (t : ℝ) : ℂ := -2 * (π : ℂ) ^ 2 * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, ((l : ℂ) / 6 - t) * P2 l * E (I * π * (l : ℂ) / 6 * n)
     let v (n j : ℕ) (t : ℝ) : ℂ := 2 * I * π * E (-I * π * t * n) * ∑ l ∈ Icc (j + 1) 6, P2 l * E (I * π * (l : ℂ) / 6 * n)
     let D (c d : ℝ) (x : ℕ → ℝ × ℝ) j t : ℂ := (c : ℂ) * u 0 j t + (d : ℂ) * v 0 j t + ∑' n : N, (((x n.1).1 : ℂ) * u n.1 j t + ((x n.1).2 : ℂ) * v n.1 j t)
     let F (C c d : ℝ) (g : ℝ → ℂ) (x : ℕ → ℝ × ℝ) : ℝ := ((C : ℂ) * (P2 0 * g 0 + ∑ j ∈ Icc 1 6, 2 * P2 j * g ((j : ℝ) / 6)) + ∑ j ∈ range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, D c d x j t * g t).re
     let km (s t : ℝ) : ℂ := (I / ((b : ℂ) * ((t : ℂ) + I * (2 / 5 : ℂ)))) * E (I * π * (-(4 / 3 : ℂ) / ((t : ℂ) + I * (2 / 5 : ℂ)) - I * (2 / 5 : ℂ)) * s)
     let G1 x y (s : ℝ) : ℝ := F (-13 / 1000) 1 (11 / 25) (fun t => E (I * π * t * s)) x + F (17 / 1000) 0 (-46 / 125) (km s) y
     let G2 x y (s : ℝ) : ℝ := F (17 / 1000) 0 (-46 / 125) (fun t => E (I * π * t * s)) y + F (-13 / 1000) 1 (11 / 25) (km s) x
     (∀ n : ℕ, 0 < n → n % 12 ∈ R → G1 x y n = 0 ∧ (n ≠ 1 → deriv (G1 x y) n = 0) ∧ G2 x y n = 0 ∧ deriv (G2 x y) n = 0) ∧ 0 < G2 x y 0) := by
  subst hP; exact id

theorem main : H1 → H2 → OMA.R_mo_454107_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨x, y, hx, hy, hjets, hstab⟩
  rcases h2 with ⟨a, b, hsupp, hr1, hr2, haA, hbA, h3⟩
  dsimp only at haA hbA
  let N := {n : ℕ // 0 < n ∧ n % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)}
  let A0 : ℕ → ℤ × ℤ × ℤ × ℤ := fun | 1=>(-670689,-6398629,-250018,4107732)|3=>(93524,564897,-186216,-65205)|4=>(-64147,121133,82883,-327822)|7=>(-1358,-16329,1980,21637)|9=>(-2933,-941,3637,2146)|12=>(3647,-34847,-6005,34369)|13=>(3183,63031,-574,-75237)|15=>(11391,27050,-11312,-34985)|16=>(-5593,13405,5916,-10981)|19=>(55,-1515,-120,1498)|21=>(-210,-634,178,748)|24=>(976,-805,-1038,106)|25=>(-824,7004,1012,-6510)|27=>(612,4536,-429,-4441)|28=>(-473,-108,400,404)|31=>(31,-113,-32,91)|33=>(-5,-106,1,99)|36=>(128,246,-115,-267)|37=>(-177,505,167,-396)|39=>(-22,472,32,-402)|40=>(-18,-166,11,165)|_=>0
  have hA0_gt : ∀ n > 40, A0 n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 41 := ⟨n - 41, by omega⟩; rfl
  have haA0 : (∑' n : N, (|(a n.1).1 - ((A0 n.1).1 : ℝ) / 10 ^ 7| + |(a n.1).2 - ((A0 n.1).2.1 : ℝ) / 10 ^ 7|)) < 22 / 10 ^ 6 := haA
  have hbA0 : (∑' n : N, (|(b n.1).1 - ((A0 n.1).2.2.1 : ℝ) / 10 ^ 7| + |(b n.1).2 - ((A0 n.1).2.2.2 : ℝ) / 10 ^ 7|)) < 22 / 10 ^ 6 := hbA
  have hqA1 : (∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
      ((A0 k).1.natAbs + (A0 k).2.1.natAbs)) < 8400000 := by decide +kernel
  have hqA2 : (∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
      ((A0 k).2.2.1.natAbs + (A0 k).2.2.2.natAbs)) < 8400000 := by decide +kernel
  have habs_int : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
    rcases Int.natAbs_eq z with h | h <;> rw [h] <;> simp
  have ha85 : (∑' n : N, (|(a n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(a n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|)) < 85 / 100 := by
    refine norm_of_close a (fun n => ((A0 n).1 : ℝ) / 10 ^ 7) (fun n => ((A0 n).2.1 : ℝ) / 10 ^ 7)
      (fun n hn => (hsupp n hn).1)
      (fun n hn => by rw [hA0_gt n (by omega)]; exact ⟨by norm_num, by norm_num⟩) haA0 ?_
    rw [tsum40_eq (fun k => |((A0 k).1 : ℝ) / 10 ^ 7| + |((A0 k).2.1 : ℝ) / 10 ^ 7|)
      (fun k hk => by rw [hA0_gt k hk]; norm_num)]
    have hsum : (∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
        (|((A0 k).1 : ℝ) / 10 ^ 7| + |((A0 k).2.1 : ℝ) / 10 ^ 7|)) =
        ((∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
          ((A0 k).1.natAbs + (A0 k).2.1.natAbs) : ℕ) : ℝ) / 10 ^ 7 := by
      rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7), habs_int, habs_int, Nat.cast_add, add_div]
    rw [hsum]
    have hR : ((∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
        ((A0 k).1.natAbs + (A0 k).2.1.natAbs) : ℕ) : ℝ) < 8400000 := by exact_mod_cast hqA1
    linarith
  have hb85 : (∑' n : N, (|(b n.1).1 - ((0 : ℕ → ℝ × ℝ) n.1).1| + |(b n.1).2 - ((0 : ℕ → ℝ × ℝ) n.1).2|)) < 85 / 100 := by
    refine norm_of_close b (fun n => ((A0 n).2.2.1 : ℝ) / 10 ^ 7) (fun n => ((A0 n).2.2.2 : ℝ) / 10 ^ 7)
      (fun n hn => (hsupp n hn).2)
      (fun n hn => by rw [hA0_gt n (by omega)]; exact ⟨by norm_num, by norm_num⟩) hbA0 ?_
    rw [tsum40_eq (fun k => |((A0 k).2.2.1 : ℝ) / 10 ^ 7| + |((A0 k).2.2.2 : ℝ) / 10 ^ 7|)
      (fun k hk => by rw [hA0_gt k hk]; norm_num)]
    have hsum : (∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
        (|((A0 k).2.2.1 : ℝ) / 10 ^ 7| + |((A0 k).2.2.2 : ℝ) / 10 ^ 7|)) =
        ((∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
          ((A0 k).2.2.1.natAbs + (A0 k).2.2.2.natAbs) : ℕ) : ℝ) / 10 ^ 7 := by
      rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7), habs_int, habs_int, Nat.cast_add, add_div]
    rw [hsum]
    have hR : ((∑ k ∈ (Finset.range 41).filter (fun k => 0 < k ∧ k % 12 ∈ ({0, 1, 3, 4, 7, 9} : Finset ℕ)),
        ((A0 k).2.2.1.natAbs + (A0 k).2.2.2.natAbs) : ℕ) : ℝ) < 8400000 := by exact_mod_cast hqA2
    linarith
  obtain ⟨hxa, hyb, hdiff⟩ := hstab a b hsupp ha85 hb85 hr1 hr2
  dsimp only at hxa hyb
  have hxaA : (∑' n : N, (|(x n.1).1 - ((A0 n.1).1 : ℝ) / 10 ^ 7| + |(x n.1).2 - ((A0 n.1).2.1 : ℝ) / 10 ^ 7|)) < 6 / 10 ^ 5 :=
    tsum_tri x a (fun n => ((A0 n).1 : ℝ) / 10 ^ 7) (fun n => ((A0 n).2.1 : ℝ) / 10 ^ 7) hx
      (fun n hn => (hsupp n hn).1)
      (fun n hn => by rw [hA0_gt n (by omega)]; exact ⟨by norm_num, by norm_num⟩) hxa haA0
  have hybA : (∑' n : N, (|(y n.1).1 - ((A0 n.1).2.2.1 : ℝ) / 10 ^ 7| + |(y n.1).2 - ((A0 n.1).2.2.2 : ℝ) / 10 ^ 7|)) < 6 / 10 ^ 5 :=
    tsum_tri y b (fun n => ((A0 n).2.2.1 : ℝ) / 10 ^ 7) (fun n => ((A0 n).2.2.2 : ℝ) / 10 ^ 7) hy
      (fun n hn => (hsupp n hn).2)
      (fun n hn => by rw [hA0_gt n (by omega)]; exact ⟨by norm_num, by norm_num⟩) hyb hbA0
  have hpos0 := pos_of_gt3_sub h3 hdiff
  have htr := transport_jets_pos _ _ (pList_eq_pMatch (√3 / 2)) x y ⟨hjets, hpos0⟩
  exact ⟨x, y, hx, hy, hxaA, hybA, htr.1, htr.2⟩

end OMA.R_mo_454107_R2_H2_R1_H1_R1_H1_R1
