import OMAReductions.R_oeis_a086892_R1_H1_R1

-- Source: https://oeis.org/A086892
-- Ailon and Rudnick's conjecture for (2,3). This refines the Mersenne
-- route of @sramaplescip97-stack and the pair estimate of @MonMothma1ABY.
-- Credit: @jdehorty, Justin Dehorty with OpenAI Codex (reduction).
-- The Number Rosette construction marks the distinct doublings of the
-- Lucas-Lehmer residue modulo 2^n - 1. Adding their positions counts the ones
-- after division by the modulus. Two estimates on partial sums remain open.

/-!
For A086892, refine the cyclic estimates of @MonMothma1ABY.
The order argument follows Mathlib.NumberTheory.LucasLehmer.
Adjoining a square root of three, Frobenius fixes or exchanges
the two inverse roots. Consequently any shared prime divisor has
size at least the full modulus. Nonzero rows have no duplicate
rotations. A telescoping carry identity recovers the Hamming weight
from the sum of the distinct points on the circle. All the new
statistics can be computed by modular squaring.
-/

namespace OMA.R_oeis_a086892_R1_H1_R1_H1_R1

theorem iterate_trace {R : Type*} [CommRing R] {u v : R} (h : u*v=1) (n : ℕ) :
    (fun x : R => x^2-2)^[n] (u+v) = u^(2^n)+v^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ 2 n, pow_mul u, pow_mul v]
    have hv : u^(2^n)*v^(2^n) = 1 := by rw [← mul_pow,h,one_pow]
    change (u^(2^n) + v^(2^n))^2-2 = _
    linear_combination 2*hv

private lemma exact_order {R : Type*} [CommRing R] (odd : (-1:R) ≠ 1)
    {u v : R} (h : u*v=1) {n : ℕ} (zero : (fun x : R => x^2-2)^[n] (u+v)=0) :
    orderOf u = 2^(n+2) := by
  rw [iterate_trace h] at zero
  have half : u^(2^(n+1)) = -1 := by
    have hz := congrArg (fun x : R => u^(2^n)*x) zero
    simp only [mul_add,← mul_pow u v,h,one_pow,mul_zero] at hz
    rw [pow_succ, pow_mul, sq]
    exact eq_neg_of_add_eq_zero_left hz
  have full : u^(2^(n+1+1)) = 1 := by rw [pow_succ 2 (n+1),pow_mul,half]; simp
  exact orderOf_eq_prime_pow (p := 2) (n := n+1) (by rwa [half]) full

private def llNatural (k : ℕ) := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => x^2-2) k

private theorem nextStep (k : ℕ) : llNatural (k+1) = llNatural k ^ 2 - 2 := rfl

private theorem above (k : ℕ) : 4 ≤ llNatural k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := Nat.pow_le_pow_left ih 2
    rw [nextStep]
    omega

private theorem asTrace (K : Type*) [CommRing K] (k : ℕ) :
    (llNatural k : K) = (fun x : K => x^2-2)^[k] 4 := by
  induction k with
  | zero => norm_num [llNatural]
  | succ k ih =>
    have h : 2 ≤ llNatural k ^ 2 := le_trans (by decide : 2 ≤ 4^2)
      (Nat.pow_le_pow_left (above k) 2)
    rw [nextStep,Nat.cast_sub h,Nat.cast_pow,ih,Function.iterate_succ_apply']
    norm_num

-- Frobenius fixes the trace. The two roots are either fixed or exchanged.
private theorem primeSize {q k : ℕ} (pr : q.Prime) (odd : 2 < q)
    (hit : q ∣ llNatural k) : 2^(k+2) ≤ q+1 := by
  let _ : Fact q.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 2)
  let u := 2+a
  let v := 2-a
  have uv : u*v=1 := by dsimp [u,v]; linear_combination -ha
  have tr : u+v=4 := by dsimp [u,v]; ring
  have neg : (-1:K) ≠ 1 := by
    intro e
    have h : (↑(2:ℕ) : K) = 0 := by push_cast; linear_combination -e
    have d := (CharP.cast_eq_zero_iff K q 2).mp h
    exact (not_le_of_gt odd) (Nat.le_of_dvd (by decide) d)
  have zero : (fun x : K => x^2-2)^[k] (u+v)=0 := by
    rw [tr,← asTrace]
    exact (CharP.cast_eq_zero_iff K q _).mpr hit
  have ord := exact_order neg uv zero
  have h : u^q+v^q = 4 := by
    change frobenius K q u + frobenius K q v = _
    rw [← map_add,tr,map_ofNat]
  have unit : u^q*v^q=1 := by rw [← mul_pow,uv,one_pow]
  have roots : (u^q-u)*(u^q-v) = 0 := by
    linear_combination u^q * h - u^q * tr + uv - unit
  rw [← ord]
  rcases mul_eq_zero.mp roots with e|e
  · have f := sub_eq_zero.mp e
    have pow : u^(q-1)=1 := by
      have hu : u^(q-1)*u=u := by rw [← pow_succ,Nat.sub_add_cancel pr.pos,f]
      calc
        u^(q-1) = u^(q-1)*(u*v) := by rw [uv,mul_one]
        _ = 1 := by rw [← mul_assoc,hu,uv]
    exact (orderOf_le_of_pow_eq_one (by omega : 0 < q-1) pow).trans (by omega)
  · have pow : u^(q+1)=1 := by rw [pow_succ,sub_eq_zero.mp e,mul_comm,uv]
    exact orderOf_le_of_pow_eq_one (by omega) pow

private theorem prime_or_coprime {n : ℕ} (hn : 2 ≤ n)
    (nz : ¬ (2^n-1) ∣ llNatural (n-2)) :
    Nat.gcd (2^n-1) (llNatural (n-2)) = 1 := by
  let M := 2^n-1
  let g := Nat.gcd M (llNatural (n-2))
  by_contra ne
  have pr : g.minFac.Prime := Nat.minFac_prime ne
  have d : g.minFac ∣ M := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hit : g.minFac ∣ llNatural (n-2) := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have l : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have odd : 2 < g.minFac := by
    have u := pr.two_le
    by_contra! h
    rw [show g.minFac=2 by omega] at d
    have ev : 2 ∣ 2^n := dvd_pow_self 2 (by omega)
    unfold M at d
    omega
  have b := primeSize pr odd hit
  rw [Nat.sub_add_cancel hn] at b
  have le := Nat.le_of_dvd (by unfold M; omega : 0 < M) d
  have same : g.minFac=M := by unfold M at *; omega
  rw [same] at hit
  exact nz hit

private theorem fullOrbit {n : ℕ} (hn : 2 ≤ n)
    (nz : ¬ (2^n-1) ∣ llNatural (n-2)) :
    Set.InjOn (fun j : ℕ => (2^j * llNatural (n-2)) % (2^n-1)) (Set.Iio n) := by
  have lt {k : ℕ} (h : k ∈ Set.Iio n) : 2^k < 2^n - 1 := by
    have h' : k ≤ n-1 := Nat.le_sub_one_of_lt h
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) h'
    have b : 2 ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n-1 by omega)
    rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega
  intro i hi j hj e
  have z : 2^i ≡ 2^j [MOD 2^n-1] := Nat.ModEq.cancel_right_of_coprime
    (prime_or_coprime hn nz) e
  exact (Nat.pow_right_injective (by decide : 1 < 2)) (z.eq_of_lt_of_lt (lt hi) (lt hj))

open Finset

private def modn (n : ℕ) := 2^n-1
private def bit (n j : ℕ) := (2^(j+1)*llNatural (n-2) / modn n) % 2
private def point (n j : ℕ) := (2^j*llNatural (n-2)) % modn n
private def rosette (n : ℕ) := (range n).image (point n)
private def mass (n : ℕ) := (∑ z ∈ rosette n, z) / modn n

private theorem carry (x m : ℕ) :
    (2*x)%m + m*((2*x/m)%2) = x%m + x%m := by
  have a : 2*x/m/2 = x/m := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm m 2,Nat.mul_div_mul_left _ _ (by decide)]
  have b := Nat.mod_add_div (2*x/m) 2
  rw [a] at b
  have h : (2*x)%m + m*((2*x/m)%2) + 2*(m*(x/m)) = 2*x := by
    calc
      _ = (2*x)%m + m*((2*x/m)%2 + 2*(x/m)) := by ring
      _ = 2*x := by rw [b,Nat.mod_add_div]
  have c := Nat.mod_add_div x m
  omega

private theorem double (n j : ℕ) :
    point n (j+1) + modn n * bit n j = point n j + point n j := by
  unfold point bit
  rw [pow_succ',Nat.mul_assoc]
  exact carry _ _

private theorem telescope (n k : ℕ) :
    point n k + modn n * (∑ j ∈ range k, bit n j) =
    point n 0 + ∑ j ∈ range k, point n j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,Nat.mul_add]
    have h := double n k
    omega

private theorem image_total (n : ℕ) (hn : 2 ≤ n) :
    ∑ z ∈ rosette n, z = ∑ j ∈ range n, point n j := by
  by_cases h : modn n ∣ llNatural (n-2)
  · have e (i : ℕ) : point n i = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _)
    have t : ∑ z ∈ rosette n, z = 0 := by
      apply sum_eq_zero
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact e i
    rw [t]
    simp [e]
  · have inj : Set.InjOn (point n) ↑(range n) := by
      intro i hi j hj eq
      exact fullOrbit hn h (mem_range.mp hi) (mem_range.mp hj) eq
    exact Finset.sum_image inj

private theorem count_ones (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ range n, bit n j) = mass n := by
  have m : 0 < modn n := by
    have t : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    unfold modn
    omega
  have e : point n n = point n 0 := by
    have x : 2^n=1+modn n := by unfold modn at *; omega
    unfold point
    rw [x,Nat.add_mul,one_mul,pow_zero,one_mul,Nat.add_mul_mod_self_left]
  have h := telescope n n
  rw [e] at h
  have total := Nat.add_left_cancel h
  unfold mass
  rw [image_total _ hn,← total,Nat.mul_div_cancel_left _ m]
/-- Iterate within the ring of residues; all stored rows have at most n bits. -/
private noncomputable def smallTrace (n k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (4 % (2^n-1))
    (fun _ x => (x^2 + (2^n-1) - 2) % (2^n-1)) k

private theorem smallTrace_eq (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    smallTrace n k = llNatural k % modn n := by
  have low : 2 ≤ modn n := by
    have t : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    unfold modn
    omega
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [smallTrace,nextStep]
    change smallTrace n k ^ 2 + modn n - 2 ≡ llNatural k ^ 2 - 2 [MOD modn n]
    apply Nat.ModEq.add_right_cancel' 2
    have small : 2 ≤ llNatural k ^ 2 := le_trans (by decide : 2 ≤ (4:ℕ)^2)
      (Nat.pow_le_pow_left (above k) 2)
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel small]
    have e : smallTrace n k ≡ llNatural k [MOD modn n] := by
      rw [ih,Nat.ModEq,Nat.mod_mod]
    have r : modn n ≡ 0 [MOD modn n] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [Nat.add_zero] using (e.pow 2).add r

/-- Sum of the distinct marked positions, divided by the circumference. -/
private noncomputable def weight (n : ℕ) : ℕ :=
  (∑ z ∈ (range n).image (fun j => (2^j * smallTrace n (n-2)) % (2^n-1)), z) / (2^n-1)

private theorem weight_eq (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ range n, bit n j) = weight n := by
  have e : (fun j => 2^j * smallTrace n (n-2) % (2^n-1)) = point n := by
    funext j
    rw [smallTrace_eq n hn,point,modn,Nat.mul_mod_mod]
  rw [count_ones n hn,weight,e]
  rfl

private noncomputable def imbalance (n : ℕ) : ℝ := 1-2*(weight n : ℝ)/n

/-!
In a sparse row the ones occupy at most half the circle. An empty
word belongs to this class. Center both second moments at 1/n and
charge the extra 2/n to the sparse-row sum. The two obligations are
sufficient estimates, without a pointwise concentration assumption.
-/
private noncomputable def centered (n : ℕ) : ℝ := imbalance n ^ 2 - 1/(n:ℝ)

private noncomputable def sig (n i : ℕ) : ℝ := 1-2*(bit n i:ℝ)
private noncomputable def pairs (n : ℕ) : ℝ :=
  ∑ r ∈ (range n).erase 0, ∑ i ∈ range n, sig n i * sig n ((i+r)%n)

private theorem rowValue (n : ℕ) (hn : 2 ≤ n) :
    (pairs n - 2*n) / (n:ℝ)^2 =
      ((if 2*weight n ≤ n then centered n else 0) - 2/(n:ℝ)) +
      (if 2*weight n ≤ n then 0 else centered n) := by
  have eq : (1 - 2*(((∑ j ∈ range n, bit n j) : ℕ) : ℝ)/n)^2 - 3/n =
      (pairs n - 2*n) / (n:ℝ)^2 :=
    (OMA.R_oeis_a086892_R1_H1_R1.correlation_identities n (bit n)
      (fun _ => Nat.mod_lt _ (by decide)) (by omega)).1.trans
      (by unfold pairs; rw [← OMA.R_oeis_a086892_R1_H1_R1.lag_pairs n (sig n)]; rfl)
  rw [← eq,weight_eq n hn]
  unfold centered imbalance
  split <;> ring

def H1 : Prop :=
  let tr := fun n k : ℕ => Nat.rec (motive := fun _ => ℕ) (4 % (2^n-1))
    (fun _ x => (x^2 + (2^n-1) - 2) % (2^n-1)) k
  let weight := fun n : ℕ =>
    (∑ z ∈ (Finset.range n).image (fun j => (2^j * tr n (n-2)) % (2^n-1)), z) / (2^n-1)
  let imbalance := fun n : ℕ => 1-2*(weight n : ℝ)/n
  let centered := fun n : ℕ => imbalance n ^ 2 - 1/(n:ℝ)
  ∀ C : ℝ, ∃ N : ℕ, C < ∑ n ∈ Finset.Icc 49 N with Odd n,
    ((if 2*weight n ≤ n then centered n else 0) - 2/(n:ℝ))

def H2 : Prop :=
  let tr := fun n k : ℕ => Nat.rec (motive := fun _ => ℕ) (4 % (2^n-1))
    (fun _ x => (x^2 + (2^n-1) - 2) % (2^n-1)) k
  let weight := fun n : ℕ =>
    (∑ z ∈ (Finset.range n).image (fun j => (2^j * tr n (n-2)) % (2^n-1)), z) / (2^n-1)
  let imbalance := fun n : ℕ => 1-2*(weight n : ℝ)/n
  let centered := fun n : ℕ => imbalance n ^ 2 - 1/(n:ℝ)
  ∃ B : ℝ, ∀ N : ℕ, -B ≤ ∑ n ∈ Finset.Icc 49 N with Odd n,
    (if 2*weight n ≤ n then 0 else centered n)

theorem main : H1 → H2 → OMA.R_oeis_a086892_R1_H1_R1.H1 := by
  rintro h1 ⟨B,h2⟩ C
  obtain ⟨N,hN⟩ := h1 (C+B)
  refine ⟨N,?_⟩
  change C < ∑ n ∈ Finset.Icc 49 N with Odd n, (pairs n - 2*n)/(n:ℝ)^2
  have g := add_lt_add_of_lt_of_le hN (h2 N)
  rw [← Finset.sum_add_distrib] at g
  have c : C+B+ -B = C := by ring
  rw [c] at g
  refine lt_of_lt_of_eq g ?_
  apply Finset.sum_congr rfl
  intro n hn
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  exact (rowValue n (by omega)).symm

end OMA.R_oeis_a086892_R1_H1_R1_H1_R1
