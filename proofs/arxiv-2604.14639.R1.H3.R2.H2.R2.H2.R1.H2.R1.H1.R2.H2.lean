import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2
namespace LowPower
open ModalBound Finset OMA.S_arxiv_2604_14639

lemma geometric (r : ℕ) (b : ℕ → ℝ) (bp : 0 ≤ b 0)
    (hb : ∀ i < r, 15*b i ≤ b (i+1)) :
    ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*b i ≤ 15/14*∑ i ∈ range (r+1), b i := by
  have t : ∑ i ∈ range (r+1), ((r:ℝ)-i)* (15*b i) ≤
      ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*b i := by
    rw [sum_range_succ, sub_self, zero_mul, add_zero, sum_range_succ' _ r]
    apply le_add_of_le_of_nonneg _ (by simp; positivity)
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    exact mul_le_mul_of_nonneg_left (hb i hi') (sub_nonneg.mpr (by exact_mod_cast hi'.le))
  simp only [sub_mul, add_mul, one_mul, mul_left_comm _ (15:ℝ), sum_sub_distrib, sum_add_distrib,
    ← mul_sum] at t ⊢
  linarith

lemma defect (n i M A : ℝ) (l : ℕ) (hl : 1 ≤ l) (hn : 1 ≤ n)
    (hi : 0 ≤ i) (hi' : i+1 ≤ n) (hm : n ≤ M) (ha : 4 ≤ A) (hs : 25*(M+n) ≤ 11*A*M) :
    let z := i*M/(n*(M+(n-i)))
    1 ≤ n*(1-z^l) ∧ n*(1-z^l) ≤ (11*A/25)*l*(n-i) := by
  intro z
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < M+(n-i) := by linarith
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hi (by linarith)) (by positivity)
  have eq : n*z = i*M/(M+(n-i)) := by dsimp [z]; field_simp
  have up : n*z ≤ i := by rw [eq]; apply (div_le_iff₀ hm0).mpr; nlinarith
  have lo : n-(11*A/25)*(n-i) ≤ n*z := by
    rw [eq]; apply (le_div_iff₀ hm0).mpr
    have t : 0 ≤ n-i := by linarith
    linarith only [mul_le_mul_of_nonneg_right hs t, show 0 ≤ A*(n-i)^2 by
      exact mul_nonneg (by linarith) (sq_nonneg _)]
  have hz1 : z ≤ 1 := le_of_mul_le_mul_left (by linarith : n*z ≤ n*1) hn0
  have ez : z^l ≤ z := by simpa using pow_le_pow_of_le_one hz hz1 hl
  constructor
  · nlinarith
  · linarith only [mul_le_mul_of_nonneg_left (bern z hz l) hn0.le,
      mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) l)]

set_option maxHeartbeats 1000000 in
lemma sharp (m r l : ℕ) (a : ℝ) (ha : 3 ≤ a) (hl : 2 ≤ l)
    (hm : 2*r+1 ≤ m)
    (hbound : 99*(a+1)*((r:ℝ)+1) ≤ 100*a*((m:ℝ)-r)) :
    let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*a^i)^l
    let n := (r:ℝ)+1
    let B := a*((m:ℝ)-r)/n
    1 ≤ n*(N (r+1) / N r - B^l) ∧ n*(N (r+1) / N r - B^l) ≤ (33/70)*l*(a+1) := by
  intro N n B
  let M := (m:ℝ)-r
  let b (i : ℕ) := ((m.choose i:ℝ)*a^i)^l
  let z (i : ℕ) := i*M / (n*(M+(n-i)))
  have hn : 1 ≤ n := by dsimp [n]; simp
  have hn0 : 0 < n := by linarith
  have hm' : n ≤ M := by
    dsimp [n,M]; rw [le_sub_iff_add_le]; exact_mod_cast (by omega : r+1+r ≤ m)
  have ha0 : 0 < a := by linarith
  have hs : 25*(M+n) ≤ 11*(a+1)*M := by
    apply le_of_mul_le_mul_left _ ha0
    change 99*(a+1)*n ≤ 100*a*M at hbound
    have g : 2500*a ≤ 99*(a+1)*(11*(a+1)-25) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right g hn0.le,
      mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 11*(a+1)-25)]
  have hp : 0 < N r := pos_sum m r l a ha0.le
  have bp (i) : 0 ≤ b i := by dsimp [b]; positivity
  have step (i : ℕ) (hi : i ≤ r) :
      (m.choose (i+1):ℝ)*a^(i+1)*((i:ℝ)+1) =
        (m.choose i:ℝ)*a^i*(a*((m:ℝ)-i)) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m i)
    push_cast [Nat.cast_sub (by omega : i ≤ m)] at e
    rw [pow_succ]
    linarith only [congrArg (fun x : ℝ => x*a^i*a) e]
  have grow (i : ℕ) (hi : i < r) : 15*b i ≤ b (i+1) := by
    have h : (39/10)*((m.choose i:ℝ)*a^i) ≤ (m.choose (i+1):ℝ)*a^(i+1) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
      rw [step i hi.le]
      have hmi : (i:ℝ)+1 ≤ (m:ℝ)-i := by
        rw [le_sub_iff_add_le]; exact_mod_cast (by omega : i+1+i ≤ m)
      have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
      have sc : (39/10)*((i:ℝ)+1) ≤ a*((m:ℝ)-i) := by
        linarith only [hbound, mul_le_mul_of_nonneg_left hi' ha0.le, hi', ha,
          mul_le_mul_of_nonneg_right ha (show 0 ≤ (r:ℝ) by positivity)]
      linarith only [mul_le_mul_of_nonneg_left sc
        (by positivity : 0 ≤ (m.choose i:ℝ)*a^i)]
    have h' := pow_le_pow_left₀ (by positivity) h l
    rw [mul_pow] at h'
    have tt : (15:ℝ) ≤ (39/10:ℝ)^l :=
      le_trans (by norm_num : (15:ℝ) ≤ (39/10:ℝ)^2) (pow_le_pow_right₀ (by norm_num) hl)
    exact (mul_le_mul_of_nonneg_right tt (bp i)).trans h'
  have ws : ∑ i ∈ range (r+1), z i ^ l * b i = B^l * ∑ i ∈ range r, b i := by
    rw [sum_range_succ', show z 0 = 0 by simp [z], zero_pow (by omega : l ≠ 0), zero_mul,
      add_zero, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [b]
    rw [← mul_pow, ← mul_pow]
    congr 1
    have e : M+(n-((i+1:ℕ):ℝ)) = (m:ℝ)-i := by dsimp [M,n]; push_cast; ring
    have hi0 : (0:ℝ) < m-i := sub_pos.mpr (by exact_mod_cast (by omega : i < m))
    dsimp [z]
    rw [e,Nat.cast_add,Nat.cast_one]
    change _ = (a*M/n)*_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, show ((i:ℝ)+1)*M*((m.choose (i+1):ℝ)*a^(i+1)) =
        M*((m.choose (i+1):ℝ)*a^(i+1)*((i:ℝ)+1)) by ring, step i hi'.le]
    field_simp
  have last : b (r+1) = B^l * b r := by
    dsimp [b]; rw [← mul_pow B]
    congr 1
    dsimp [B,n]
    rw [div_mul_eq_mul_div, eq_div_iff hn0.ne', step _ le_rfl]; ring
  have eq : ∑ i ∈ range (r+1), n*(1-z i^l)*b i = n*(N (r+1)-B^l*N r) := by
    simp only [mul_assoc, sub_mul, one_mul, ← mul_sum, sum_sub_distrib, ws]
    change n*((∑ i ∈ range (r+1), b i)-B^l*∑ i ∈ range r, b i) =
      n*((∑ i ∈ range (r+1+1), b i)-B^l*∑ i ∈ range (r+1), b i)
    rw [sum_range_succ _ (r+1), last, sum_range_succ]
    ring
  have zi (i) (hi : i ∈ range (r+1)) : 1 ≤ n*(1-z i^l) ∧ n*(1-z i^l) ≤ (11*(a+1)/25)*l*(n-i) :=
    defect n i M (a+1) l (by omega) hn (by positivity)
      (by dsimp [n]; exact_mod_cast (mem_range.mp hi : i+1 ≤ r+1)) hm' (by linarith) hs
  rw [div_sub' hp.ne', mul_comm (N r) (B^l), ← mul_div_assoc, le_div_iff₀ hp, div_le_iff₀ hp, ← eq, one_mul]
  constructor
  · exact sum_le_sum fun i hi => le_mul_of_one_le_left (bp _) (zi i hi).1
  · calc
      _ ≤ ∑ i ∈ range (r+1), (11*(a+1)/25)*l*(n-i)*b i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (zi i hi).2 (bp _)
      _ ≤ _ := by
        simp only [mul_assoc, ← mul_sum]
        change _ ≤ 33/70*((l:ℝ)*((a+1)*∑ i ∈ range (r+1), b i))
        dsimp [n]
        linarith only [mul_le_mul_of_nonneg_left (geometric r b (bp 0) grow)
          (by positivity : 0 ≤ (a+1)*l)]

lemma power2 (A : ℝ) (l : ℕ) (ha : 4 ≤ A) (hl : 2 ≤ l) :
    l*A^2 ≤ 2*A^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ A l]
    push_cast
    have h : (2:ℝ) ≤ l := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right (by nlinarith : (l:ℝ)+1 ≤ l*A) (sq_nonneg A),
      mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ A)]

lemma round_center (A n F R : ℝ) (l : ℕ) (ha : 4 ≤ A) (hl : 2 ≤ l)
    (hn : 1024*A*(l:ℝ)^2 ≤ n) (hF : 0 ≤ F) (hf : n*(1-F) ≤ 3)
    (num : 1 ≤ n*(A^l*R-(A*F)^l) ∧ n*(A^l*R-(A*F)^l) ≤ (33/70)*l*A)
    (den : 4*(32*A^l)*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1) :
    |2*l*A*n*(1-F) - ((l:ℝ)-1)*A| < 2 := by
  have hp : 0 < A := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have pow : A ≤ A^l := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by omega : 1 ≤ l)
  have den' : 128*A*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1 := by
    linarith only [den,mul_le_mul_of_nonneg_right pow (abs_nonneg (2*n*(1-R)-((l:ℝ)-1)))]
  rw [mul_pow] at num
  have z : 0 ≤ n*(R-F^l) := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos hp l)
    linarith only [num.1]
  have z' : A*(n*(R-F^l)) ≤ 33/35 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp l)
    linarith only [power2 A l ha hl,mul_le_mul_of_nonneg_left num.2 hp.le]
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (2*n*(1-R)-((l:ℝ)-1))) hp.le
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (2*n*(1-R)-((l:ℝ)-1))) hp.le
  have hb := mul_le_mul_of_nonneg_left (bern F hF l) hn0.le
  have lb : -2 < 2*l*A*n*(1-F)-((l:ℝ)-1)*A := by
    linarith only [den',h2,mul_le_mul_of_nonneg_left hb hp.le,mul_nonneg hp.le z]
  have he : F ≤ 1 := by
    by_contra! hh
    have t : 0 ≤ 2*(l:ℝ)*A*n*(F-1) := by exact mul_nonneg (by positivity) (by linarith)
    nlinarith only [lb,t,mul_le_mul_of_nonneg_right hl' hp.le,ha]
  have taylor : F^l-1+l*(1-F) ≤ (l:ℝ)^2*(1-F)^2 := by
    linarith only [(euler F hF l).1, mul_le_mul_of_nonneg_left (bern F hF l)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (sub_nonneg.mpr he))]
  have err : 100*A*n*(F^l-1+l*(1-F)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn0
    have h : (n*(1-F))^2 ≤ 3^2 := pow_le_pow_left₀ (mul_nonneg hn0.le (sub_nonneg.mpr he)) hf 2
    linarith only [mul_le_mul_of_nonneg_left taylor (by positivity : 0 ≤ A*n^2),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A*(l:ℝ)^2),hn,hn0]
  exact abs_lt.mpr ⟨lb, by linarith only [den',h1,z',err]⟩

set_option maxHeartbeats 1600000 in
theorem low_large (a l m r : ℕ) (ha : 3 ≤ a) (ho : Odd a) (hl : 2 ≤ l) (hu : l ≤ 6)
    (hr : a ≤ r) (hm : r ≤ (a*m+a+2)/(2*a+1)) (tie : x m l a r = x m l a (r+1))
    (h : 2^30*(a+1)^14 ≤ r+1) : False := by
  rw [Nat.le_div_iff_mul_le (by omega)] at hm
  have h1 : a+1 ≤ (a+1)^14 := Nat.le_self_pow (by decide) _
  have hlarge : a+4 ≤ r := by omega
  have hm' : 2*r+1 ≤ m := by
    by_contra! hc
    nlinarith only [hm,hlarge,hc,ha]
  have hmr : r ≤ m := by omega
  let A : ℝ := a+1
  let n : ℝ := r+1
  let D (k : ℕ) := ∑ i ∈ range (k+1), ((k.choose i:ℝ)*(a:ℝ)^i)^l
  let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*(a:ℝ)^i)^l
  let B := (a:ℝ)*((m:ℝ)-r)/n
  let F := B/A
  let R := D (r+1)/(A^l*D r)
  have ha3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have ha4 : 4 ≤ A := by dsimp [A]; linarith
  have hn0 : 0 < n := by dsimp [n]; positivity
  have hA : 0 < A := by linarith
  have han : A ≤ n := by dsimp [A,n]; exact_mod_cast Nat.add_le_add_right hr 1
  have hf : 0 ≤ F := by
    have : (0:ℝ) ≤ m-r := sub_nonneg.mpr (by exact_mod_cast hmr)
    dsimp [F,B]; positivity
  have eq : A*n*(1-F) = A*n-a*((m:ℝ)-r) := by dsimp [F,B]; field_simp
  have hf' : n*(1-F) ≤ 3 := by
    apply le_of_mul_le_mul_left _ hA
    have hh : (r:ℝ)*(2*a+1) ≤ (a:ℝ)*m+a+2 := by exact_mod_cast hm
    dsimp [A,n] at eq ⊢
    linarith only [hh,eq,ha3]
  have dp (k : ℕ) : 0 < D k := pos_sum k k l a (by positivity)
  have np : 0 < N r := pos_sum m r l a (by positivity)
  change N r / D r = N (r+1) / D (r+1) at tie
  have link : A^l * R = N (r+1)/N r := by
    have e := (div_eq_div_iff (dp r).ne' (dp (r+1)).ne').mp tie
    have dr := dp r
    dsimp [R]
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) np.ne']
    linarith only [congrArg (fun x : ℝ => A^l*x) e]
  have num : 1 ≤ n*(A^l*R-(A*F)^l) ∧ n*(A^l*R-(A*F)^l) ≤ (33/70)*l*A := by
    rw [link, show A*F=B by dsimp [F]; field_simp]
    apply sharp m r l a ha3 hl hm'
    have hn' : 300 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 300 ≤ r+1)
    change 99*A*n ≤ 100*a*((m:ℝ)-r)
    linarith only [eq,mul_le_mul_of_nonneg_left hf' hA.le,mul_le_mul_of_nonneg_left hn' hA.le]
  have den (Q : ℝ) (hq : 0 < Q) (b : 128*A^2*Q^2*(l:ℝ)^4 ≤ n) :
      4*Q*|2*n*(1-R)-((l:ℝ)-1)| ≤ 1 :=
    denominator r l a Q (by linarith) hq (by omega) han b
  have hn : (2:ℝ)^30*A^14 ≤ n := by dsimp [A,n]; exact_mod_cast h
  have hl' : (l:ℝ) ≤ 6 := by exact_mod_cast hu
  have hu' := pow_le_pow_right₀ (by linarith : 1 ≤ A) hu
  have hden := den (32*A^l) (by positivity) (by
    calc
      _ ≤ 128*A^2*(32*A^6)^2*6^4 := by gcongr
      _ ≤ n := by linarith only [hn,show 0≤A^14 by positivity])
  have hn' : 1024*A*(l:ℝ)^2 ≤ n := by
    have h14 : A ≤ A^14 := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 1 ≤ 14)
    calc
      _ ≤ 1024*A^14*6^2 := by gcongr
      _ ≤ n := by linarith only [hn,show 0≤A^14 by positivity]
  have close := round_center A n F R l ha4 hl hn' hf hf' num hden
  have eq' : 2*(l:ℝ)*A*n*(1-F)-((l:ℝ)-1)*A =
      (2*l*(A*n)+A) - (l*A+2*l*(a*((m:ℝ)-r))) := by
    linarith only [congrArg (fun x : ℝ => (l:ℝ)*x) eq]
  have exact_c : 2*l*((a+1)*(r+1))+(a+1) = l*(a+1)+2*l*(a*(m-r)) := by
    rw [eq', abs_lt] at close
    dsimp [A,n] at close
    have e1 : (2:ℝ)*l*((a+1:ℝ)*(r+1))+(a+1:ℝ) < (l*(a+1:ℝ)+2*l*(a*((m-r:ℕ):ℝ)))+2 := by
      rw [Nat.cast_sub hmr]; linarith only [close.1,close.2]
    have en1 : 2*l*((a+1)*(r+1))+(a+1) < l*(a+1)+2*l*(a*(m-r))+2 := by exact_mod_cast e1
    · have e := close.1
      have e' : l*(a+1:ℝ)+2*l*(a*((m-r:ℕ):ℝ)) < (2:ℝ)*l*((a+1:ℝ)*(r+1))+(a+1:ℝ)+2 := by
        rw [Nat.cast_sub hmr]; linarith only [close.1,close.2]
      have en : l*(a+1)+2*l*(a*(m-r)) < 2*l*((a+1)*(r+1))+(a+1)+2 := by exact_mod_cast e'
      have hA2 : 2 ∣ a+1 := by obtain ⟨k,hk⟩ := ho; omega
      have bl : 2 ∣ 2*l*((a+1)*(r+1))+(a+1) :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hA2
      have br : 2 ∣ l*(a+1)+2*l*(a*(m-r)) :=
        dvd_add (dvd_mul_of_dvd_right hA2 _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      omega
  have cc : 2*(l:ℝ)*(A*n)+A = l*A+2*l*(a*((m:ℝ)-r)) := by
    dsimp [A,n]; rw [← Nat.cast_sub hmr]; exact_mod_cast exact_c
  exact center_impossible A n F R l ha4 hn0 hf num.1
    (by linarith only [hden,mul_nonneg (pow_pos hA l).le (abs_nonneg (2*n*(1-R)-((l:ℝ)-1)))])
    (by linarith only [cc,eq'])

end LowPower

namespace PeakSieve
open Finset
-- The cross-product isometry and modular witness method are adapted from xg7,
-- building on the row series of o4. Only finite natural numbers are used.
variable {p a l x y k i : ℕ}

lemma desc_congr (h : x ≡ y [MOD k]) (i : ℕ) :
    x.descFactorial i ≡ y.descFactorial i [MOD k] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have aux (n : ℕ) : n.descFactorial (i+1) + i * n.descFactorial i =
        n * n.descFactorial i := by
      rw [Nat.descFactorial_succ, ← add_mul]
      by_cases e : i ≤ n
      · rw [Nat.sub_add_cancel e]
      · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    apply Nat.ModEq.add_right_cancel (ih.mul_left i)
    rw [aux, aux]
    exact h.mul ih

lemma choose_congr [Fact p.Prime] (h : x ≡ y [MOD p^k]) (i : ℕ) :
    x.choose i ≡ y.choose i [MOD p^(k - padicValNat p i.factorial)] := by
  have d := desc_congr h i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at d
  have aux (u v : ℕ) (uv : u ≤ v) (hv : i.factorial * u ≡ i.factorial * v [MOD p^k]) :
      u ≡ v [MOD p^(k - padicValNat p i.factorial)] := by
    rcases uv.eq_or_lt with e | e
    · rw [e]
    rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ uv), ← Nat.mul_sub,
        padicValNat_dvd_iff_le (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.sub_ne_zero_of_lt e)),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.sub_ne_zero_of_lt e)] at hv
    rw [Nat.modEq_iff_dvd' uv, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt e)]
    omega
  rcases le_total (x.choose i) (y.choose i) with e | e
  · exact aux _ _ e d
  · exact (aux _ _ e d.symm).symm

lemma val_small [hp : Fact p.Prime] (hl : 0 < l) : padicValNat p l < l := by
  have e := (padicValNat_dvd_iff_le (p := p) hl.ne').mpr le_rfl
  exact lt_of_lt_of_le (Nat.lt_pow_self hp.out.one_lt) (Nat.le_of_dvd hl e)
lemma lte_iff [Fact p.Prime] (ho : Odd p) (hl : 0 < l)
    (hx : ¬p ∣ x) (h : x ≡ y [MOD p]) (k : ℕ) :
    x^l ≡ y^l [MOD p^(k + padicValNat p l)] ↔ x ≡ y [MOD p^k] := by
  have aux (u v : ℕ) (hv : ¬ p ∣ v) (e : u ≡ v [MOD p]) (huv : u < v) :
      u^l ≡ v^l [MOD p^(k + padicValNat p l)] ↔ u ≡ v [MOD p^k] := by
    have ep := Nat.pow_lt_pow_left huv hl.ne'
    rw [Nat.modEq_iff_dvd' ep.le, Nat.modEq_iff_dvd' huv.le,
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ep),
      padicValNat.pow_sub_pow ho huv ((Nat.modEq_iff_dvd' huv.le).mp e) hv hl.ne',
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt huv)]
    omega
  rcases lt_trichotomy x y with lt | eq | gt
  · exact aux _ _ (fun hd => hx ((h.dvd_iff dvd_rfl).mpr hd)) h lt
  · subst y; simp [Nat.ModEq]
  · rw [Nat.ModEq.comm, aux _ _ hx h.symm gt, Nat.ModEq.comm]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4096 in
theorem verify (M B : ℕ) (lo : 1 ≤ M) (bl : B ≤ p^M)
    [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (ha' : 0 < a)
    (rows : List (ℕ × List ℕ)) :
    let digit (a l x i : ℕ) : ℕ :=
      (a^l)^i * ((x+1).choose (i+1)^l - x.choose (i+1)^l)

    let _phi (a l x : ℕ) : ℕ := ∑ i ∈ range (x+1), digit a l x i

    let row (a l x : ℕ) : ℕ := ∑ i ∈ range (x+1), (x.choose i * a^i)^l
    let _rest (a l x : ℕ) : ℕ := ∑ i ∈ range x, digit a l x (i+1)
    let bin (x i : ℕ) := x.descFactorial i / i.factorial
    let calcPhi (a l x n : ℕ) : ℕ :=
      ((List.range n).map fun i => (a^l)^i * ((bin (x+1) (i+1))^l - (bin x (i+1))^l)).sum
    let chk (a l p s w : ℕ) : Bool :=
      let n := M+s
      (B ≤ w) && (w < p^M) &&
      (calcPhi a l w (n/l+1) % p^n == 0) &&
      (List.range (M/l+1)).all (fun j => w % (p^((j+1)*l-s)) != (j+1) % (p^((j+1)*l-s)))
    let tableOK (a l p s : ℕ) (ws : List ℕ) : Bool :=
      (p^s ∣ l) && (!(decide (p^(s+1) ∣ l))) &&
      (((ws.length+2 == p) && ((ws.zipIdx 1).all fun z => z.1 % p == z.2)) ||
       (List.range p).all (fun t =>
         ((t+1)^l % p != t^l % p) || ws.any (fun w => w%p == t))) &&
      ws.all (chk a l p s)

    let excluded (a l r : ℕ) : Prop :=
      ¬ row a l r ≡ row a l (r+1) [MOD a^(l*(r+1))]
    ((List.range 5).all fun j =>
      let row := (rows[j]?).getD (0,[])
      tableOK a (j+2) p row.1 row.2) = true →
    ∀ l x, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < B → excluded a l x := by
  intro digit phi row rest bin calcPhi chk tableOK excluded tab
  have row_diff (a l x : ℕ) (hl : 0 < l) :
      row a l (x+1) = row a l x + a^l * phi a l x := by
    have eq : row a l x = ∑ i ∈ range (x+1+1), (x.choose i * a^i)^l := by
      rw [sum_range_succ]
      simp [row, zero_pow hl.ne']
    rw [eq]
    dsimp [row, phi]
    rw [sum_range_succ' _ (x+1), sum_range_succ' _ (x+1), mul_sum, add_right_comm,
      ← sum_add_distrib]
    congr 1
    swap
    · simp
    apply sum_congr rfl
    intro i _
    simp only [digit, mul_pow, pow_succ a, mul_pow, ← pow_mul, mul_comm i l]
    have h := Nat.pow_le_pow_left (Nat.choose_le_succ x (i+1)) l
    conv_lhs => rw [← Nat.sub_add_cancel h]
    ring
  have tail_congr {p a l x y k i : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (h : x ≡ y [MOD p^k]) (hi : 1 ≤ i) :
      digit a l x i ≡ digit a l y i [MOD p^(k + padicValNat p l + 1)] := by
    have hh := ((choose_congr (h.add_right 1) (i+1)).pow l).sub
      (Nat.pow_le_pow_left (Nat.choose_le_succ x (i+1)) l)
      (Nat.pow_le_pow_left (Nat.choose_le_succ y (i+1)) l)
      ((choose_congr h (i+1)).pow l)
    apply (hh.mul_left' ((a^l)^i)).of_dvd
    have h3 : 3 ≤ p := by have := hp.out.two_le; obtain ⟨t, ht⟩ := ho; omega
    have hf := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero i)
    change (p-1) * padicValNat p (i+1).factorial < i+1 at hf
    have hs := val_small (p:=p) hl
    have hm := Nat.mul_le_mul_right (padicValNat p (i+1).factorial) (show 2 ≤ p-1 by omega)
    have hb : padicValNat p (i+1).factorial ≤ i-1 := by omega
    have hc : l + (i-1) ≤ l*i := by nlinarith [Nat.sub_add_cancel hi]
    refine dvd_trans (pow_dvd_pow p (show k + padicValNat p l + 1 ≤
       l*i + (k - padicValNat p (i+1).factorial) by omega)) ?_
    rw [pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd ha _) _) dvd_rfl

  have digit_zero (a l x i : ℕ) (hl : 0 < l) (hx : x < i) : digit a l x i = 0 := by
    simp [digit, Nat.choose_eq_zero_of_lt (show x+1 < i+1 by omega),
      Nat.choose_eq_zero_of_lt (show x < i+1 by omega), zero_pow hl.ne']
  have split_phi (a l x : ℕ) : phi a l x = ((x+1)^l - x^l) + rest a l x := by
    dsimp [phi]
    rw [sum_range_succ', add_comm]
    simp [rest, digit]

  have rest_dvd {p a : ℕ} (ha : p ∣ a) (l x : ℕ) : p^l ∣ rest a l x := by
    apply dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_pow (pow_dvd_pow_of_dvd ha _) (Nat.succ_ne_zero i)) _

  have rest_congr {p a l x y k : ℕ} [Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (h : x ≡ y [MOD p^k]) :
      rest a l x ≡ rest a l y [MOD p^(k + padicValNat p l + 1)] := by
    have aux (z n : ℕ) (hz : z ≤ n) : rest a l z = ∑ i ∈ range n, digit a l z (i+1) := by
      apply sum_subset (range_mono hz)
      intro i _ hi
      simp only [mem_range] at hi
      exact digit_zero _ _ _ _ hl (by omega)
    rw [aux x (max x y) (le_max_left _ _), aux y (max x y) (le_max_right _ _)]
    exact Nat.ModEq.sum fun i _ => tail_congr ho ha hl h (by omega)
  have root_info {p a l x : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) :
      ¬ p ∣ x ∧ ¬ p ∣ x+1 ∧ p^(padicValNat p l+1) ∣ phi a l x := by
    have hs := val_small (p:=p) hl
    have hrst := rest_dvd ha l x
    rw [split_phi] at hr ⊢
    have hle : x^l ≤ (x+1)^l := Nat.pow_le_pow_left (by omega) _
    have hm := (Nat.modEq_iff_dvd' hle).mpr
      ((Nat.dvd_add_left ((dvd_pow dvd_rfl hl.ne').trans hrst)).mp hr)
    have hc : p ∣ x ↔ p ∣ x+1 := by
      exact ⟨fun e => hp.out.dvd_of_dvd_pow ((hm.dvd_iff dvd_rfl).mp (dvd_pow e hl.ne')),
        fun e => hp.out.dvd_of_dvd_pow ((hm.dvd_iff dvd_rfl).mpr (dvd_pow e hl.ne'))⟩
    have hx : ¬ p ∣ x := by
      intro e
      have d := Nat.dvd_sub (hc.mp e) e
      simp [hp.out.not_dvd_one] at d
    have hy := mt hc.mpr hx
    refine ⟨hx, hy, dvd_add ?_ ((pow_dvd_pow _ hs).trans hrst)⟩
    have eq (z : ℕ) (hz : ¬ p ∣ z) : z^(p-1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime hp.out] using
        Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.mpr hz).symm
    have hh := (eq _ hx).trans (eq _ hy).symm
    have hp1 : 0 < p-1 := by have := hp.out.two_le; omega
    have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt hp1 (by omega)
    have hd := (lte_iff ho hl (fun he => hx (hp.out.dvd_of_dvd_pow he)) hh 1).mpr
      (by simpa using hh)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (p-1) l, pow_mul, pow_mul, add_comm 1] at hd
    have hz := lte_iff ho hp1 (fun he => hx (hp.out.dvd_of_dvd_pow he)) hm (padicValNat p l+1)
    rw [padicValNat.eq_zero_of_not_dvd hn, add_zero] at hz
    exact (Nat.modEq_iff_dvd' hle).mp (hz.mp hd)

  have step_iff {p a l x y k : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) (hk : 1 ≤ k) (h : x ≡ y [MOD p^k]) :
      phi a l x ≡ phi a l y [MOD p^(k + padicValNat p l + 1)] ↔
        x ≡ y [MOD p^(k+1)] := by
    obtain ⟨hx,hx',hpx⟩ := root_info ho ha hl hr
    have hm := h.of_dvd (dvd_pow dvd_rfl (by omega : k ≠ 0))
    have hy : ¬p ∣ y := fun e => hx ((hm.dvd_iff dvd_rfl).mpr e)
    have hy' : ¬p ∣ y+1 := fun e => hx' (((hm.add_right 1).dvd_iff dvd_rfl).mpr e)
    have hn : ¬ p ∣ (x+1)*y := fun e => (hp.out.dvd_mul.mp e).elim hx' hy
    have hxy : (x+1)*y ≡ (y+1)*x [MOD p] := by
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm y x]
      exact hm.symm.add_left _
    have he := lte_iff ho hl hn hxy (k+1)
    rw [mul_pow, mul_pow, add_right_comm k, add_mul, add_mul, one_mul, one_mul,
      mul_comm y x] at he
    let q := p^(k + padicValNat p l + 1)
    have mul0 (z : ℕ) (hz : p^(padicValNat p l+1) ∣ z) : z * x^l ≡ z * y^l [MOD q] := by
      apply ((h.pow l).mul_left' z).of_dvd
      dsimp [q]
      rw [show k + padicValNat p l + 1 = (padicValNat p l+1)+k by omega, pow_add]
      exact mul_dvd_mul hz dvd_rfl
    have ht : rest a l x * y^l ≡ rest a l y * x^l [MOD q] := by
      have dv := (pow_dvd_pow _ (val_small (p:=p) hl)).trans (rest_dvd ha l x)
      exact (mul0 _ dv).symm.trans ((rest_congr ho ha hl h).mul_right _)
    have ident (u v : ℕ) :
        phi a l u * v^l + (u^l*v^l) = (u+1)^l * v^l + rest a l u * v^l := by
      rw [split_phi, add_mul, add_right_comm, ← add_mul,
        Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega : u ≤ u+1) l)]
    have cross : phi a l x * y^l ≡ phi a l y * x^l [MOD q] ↔ x ≡ y [MOD p^(k+1)] := by
      have v : x^l*y^l ≡ y^l*x^l [MOD q] := by rw [mul_comm]
      constructor
      · intro e
        have hh := e.add v
        rw [ident, ident] at hh
        exact (Nat.ModEq.add_left_cancel' _ (he.mp (ht.add_right_cancel hh))).symm
      · intro e
        apply v.add_right_cancel
        rw [ident, ident]
        exact (he.mpr (e.symm.add_left _)).add ht
    rw [← cross]
    constructor
    · intro e
      exact (mul0 _ hpx).symm.trans (e.mul_right _)
    · intro e
      exact Nat.ModEq.cancel_right_of_coprime
        (((hp.out.coprime_iff_not_dvd.mpr hx).pow_left _).pow_right _).gcd_eq_one
        ((mul0 _ hpx).trans e)

  have isometry {p a l x y k : ℕ} [Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) (hm : x ≡ y [MOD p]) (hk : 1 ≤ k) :
      phi a l x ≡ phi a l y [MOD p^(k + padicValNat p l)] ↔ x ≡ y [MOD p^k] := by
    induction k, hk using Nat.le_induction with
    | base =>
      have ht := rest_congr ho ha hl (k:=1) (by simpa [Nat.ModEq] using hm)
      have ht' := ht.of_dvd (dvd_pow dvd_rfl (by omega : 1 + padicValNat p l + 1 ≠ 0))
      have he : phi a l x ≡ phi a l y [MOD p] := by
        rw [split_phi, split_phi]
        exact (Nat.ModEq.sub (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
          ((hm.add_right 1).pow l) (hm.pow l)).add ht'
      have hy := (he.dvd_iff dvd_rfl).mp hr
      rw [add_comm, pow_one]
      exact iff_of_true ((root_info ho ha hl hr).2.2.modEq_zero_nat.trans
        (root_info ho ha hl hy).2.2.zero_modEq_nat) hm
    | succ k hk ih =>
      rw [add_right_comm k 1]
      constructor
      · intro e
        have lo := ih.mp (e.of_dvd (pow_dvd_pow _ (by omega)))
        exact (step_iff ho ha hl hr hk lo).mp e
      · intro e
        exact (step_iff ho ha hl hr hk (e.of_dvd (pow_dvd_pow _ (by omega)))).mpr e
  have truncation {p a l x k : ℕ} (n : ℕ) (hl : 0 < l) (ha : p ∣ a) (h : k ≤ l * n) :
      calcPhi a l x n ≡ phi a l x [MOD p^k] := by
    have e : calcPhi a l x n = ∑ i ∈ range n, digit a l x i := by
      clear h
      induction n with
      | zero => simp [calcPhi]
      | succ n ih =>
        rw [sum_range_succ, ← ih]
        simp only [calcPhi,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
        simp only [digit, bin, ← Nat.choose_eq_descFactorial_div_factorial]
    rw [e]
    dsimp [phi]
    rcases le_total n (x+1) with he | he
    · have aux : x+1 = n + (x+1-n) := by omega
      conv_rhs => rw [aux, sum_range_add]
      rw [Nat.ModEq.comm, Nat.ModEq, Nat.add_mod]
      have hd : p^k ∣ ∑ i ∈ range (x+1-n), digit a l x (n+i) := by
        apply dvd_sum
        intro i _
        apply dvd_mul_of_dvd_left
        apply dvd_trans (pow_dvd_pow p (h.trans (Nat.mul_le_mul_left l (Nat.le_add_right n i))))
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd ha l) _
      simp [Nat.mod_eq_zero_of_dvd hd]
    · have hh : ∑ i ∈ range (x+1), digit a l x i = ∑ i ∈ range n, digit a l x i := by
        apply sum_subset (range_mono he)
        intro i _ hi
        simp only [mem_range] at hi
        exact digit_zero _ _ _ _ hl (by omega)
      rw [hh]
  have necessary {a l x : ℕ} (ha : 0 < a) (hl : 0 < l)
      (h : (a : ℤ)^(l*(x+1)) ∣ (row a l (x+1) : ℤ) - (row a l x : ℤ)) :
      a^(l*x) ∣ phi a l x := by
    rw [row_diff _ _ _ hl, Nat.cast_add, add_sub_cancel_left, mul_add, mul_one,
      pow_add, mul_comm ((a:ℤ)^(l*x)), Nat.cast_mul, Nat.cast_pow] at h
    exact_mod_cast ((mul_dvd_mul_iff_left (by positivity : (a:ℤ)^l ≠ 0)).mp h)

  have checked {a l x : ℕ} (ho : Odd p) (ha : p ∣ a)
      (hl : 0 < l) (s : ℕ) (ws : List ℕ) (ht : tableOK a l p s ws = true)
      (hx : 1 ≤ x) (bound : x < B) : ¬ p^(min (l*x) (M+s)) ∣ phi a l x := by
    simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      bne_iff_ne, List.any_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨hs, hs'⟩, cover⟩, ok⟩ := ht
    rw [padicValNat_dvd_iff_le hl.ne'] at hs hs'
    have es : s = padicValNat p l := by omega
    have sl : s < l := es.symm ▸ val_small (p:=p) hl
    intro hd
    have hm : p ∣ phi a l x := (dvd_pow dvd_rfl (by positivity : min (l*x) (M+s) ≠ 0)).trans hd
    have he : (x+1)^l ≡ x^l [MOD p] := by
      rw [split_phi] at hm
      exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : x ≤ x+1) l)).mpr
        ((Nat.dvd_add_left ((dvd_pow dvd_rfl hl.ne').trans (rest_dvd ha l x))).mp hm)).symm
    have hxm : x%p ≡ x [MOD p] := by simp [Nat.ModEq]
    have he' := (((hxm.add_right 1).pow l).trans he).trans (hxm.pow l).symm
    have ex : ∃ w ∈ ws, w%p = x%p := by
      rcases cover with ⟨el, hc⟩ | hc
      · obtain ⟨hx0,hx1,_⟩ := root_info ho ha hl hm
        have h1 : x%p ≠ 0 := fun h => hx0 (Nat.dvd_of_mod_eq_zero h)
        have h2 : x%p+1 ≠ p := by
          intro e
          apply hx1
          exact ((hxm.add_right 1).dvd_iff dvd_rfl).mp (by rw [e])
        have h3 := Nat.mod_lt x hp.out.pos
        have h4 : x%p-1 < ws.length := by omega
        refine ⟨ws[x%p-1], List.getElem_mem h4, ?_⟩
        have hz := List.forall_mem_zipIdx.mp hc (x%p-1) h4
        change ws[x%p-1] % p = 1+(x%p-1) at hz
        omega
      · exact (hc (x%p) (Nat.mod_lt _ hp.out.pos)).resolve_left (fun e => e he')
    obtain ⟨w, hw, ew⟩ := ex
    have check := ok w hw
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, bne_iff_ne] at check
    obtain ⟨⟨⟨low, up⟩, htest⟩, small⟩ := check
    have hdw : p^(M+s) ∣ phi a l w := by
      have hlen : M+s ≤ l*((M+s)/l+1) := by
        have := Nat.mod_add_div (M+s) l
        have := Nat.mod_lt (M+s) hl
        rw [mul_add, mul_one]
        omega
      exact ((truncation (x:=w) _ hl ha hlen).dvd_iff dvd_rfl).mp (Nat.dvd_of_mod_eq_zero htest)
    let k := min M (l*x-s)
    have hk : 1 ≤ k := by
      have : l ≤ l*x := Nat.le_mul_of_pos_right _ hx
      dsimp [k]; omega
    have heq : w ≡ x [MOD p^k] := by
      have hr : p ∣ phi a l w := (dvd_pow dvd_rfl (by omega : M+s ≠ 0)).trans hdw
      apply (isometry ho ha hl hr ew hk).mp
      rw [← es]
      have dx := (pow_dvd_pow p (show k+s ≤ min (l*x) (M+s) by dsimp [k]; omega)).trans hd
      have dw := (pow_dvd_pow p (show k+s ≤ M+s by dsimp [k]; omega)).trans hdw
      exact dw.modEq_zero_nat.trans dx.zero_modEq_nat
    by_cases high : M ≤ l*x-s
    · rw [show k = M from min_eq_left high] at heq
      have e := heq.eq_of_lt_of_lt up (bound.trans_le bl)
      omega
    · have xx : x-1 ≤ M/l := by
        rw [Nat.le_div_iff_mul_le hl, mul_comm, Nat.mul_sub, mul_one]
        omega
      rw [show k = l*x-s from min_eq_right (by omega), mul_comm] at heq
      have hn := small (x-1) (by omega)
      rw [Nat.sub_add_cancel hx] at hn
      exact hn heq

  intro l x hl hu hx hb
  have ok := List.all_eq_true.mp tab (l-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at ok
  intro d
  have d := Nat.modEq_iff_dvd.mp d
  rw [Nat.cast_pow] at d
  exact checked ho ha (by omega : 0 < l) _ _ ok hx hb
    ((pow_dvd_pow p (min_le_left _ _)).trans
      ((pow_dvd_pow_of_dvd ha _).trans (necessary ha' (by omega) d)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight3 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 3^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(3+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 3^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=3) (p:=3) 38 (2^30*(3+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1025658118925550472]), (1, []), (0, [1109160028512946093]), (0, []), (1, [1087780246067067331])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight5 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 5^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(5+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 5^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=5) (p:=5) 30 (2^30*(5+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [640573728562920913712]), (0, []), (0, [441675484284657757096, 220486725950888151562, 192174901856572894778]), (1, []), (0, [887705483299116710937])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight7 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 7^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(7+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 7^(l*(x+1))] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact verify (a:=7) (p:=7) 27 (2^30*(7+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [40786583209664118399184]), (0, [36557758537770641468683, 54908752439624553702790]), (0, [38314347157027401509605]), (0, []), (0, [24236537136226856818882, 62210008057273406744283, 38389511929019768945270, 47363716611949633223073, 11473933810478243925056])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight9 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 9^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(9+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 9^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=9) (p:=3) 50 (2^30*(9+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [262860701497782351498274]), (1, []), (0, [293026320070287831712120]), (0, []), (1, [680649942262141746284872])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight11 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 11^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(11+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 11^(l*(x+1))] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact verify (a:=11) (p:=11) 25 (2^30*(11+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [81353448288831712738329975]), (0, []), (0, [96713527942617350697295489]), (0, [10751928140165428729756620, 75253719133250084216011083, 17124476216861877927519550, 14845974924516780724032228]), (0, [56456547558806188836400649])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight13 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 13^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(13+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 13^(l*(x+1))] := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact verify (a:=13) (p:=13) 24 (2^30*(13+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [500530486493404214825211058]), (0, [134031611538026037074607191, 505851865203656887101297196]), (0, [335554101071833190563646164, 80490020924979387784992429, 49401245555541571327986555]), (0, []), (0, [535198348503741740015552864, 510591402610919746284157865, 138065943780834337104761099, 307338412453932241593028838, 48528520178761014831350180])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight15 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 15^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(15+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 15^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=15) (p:=3) 61 (2^30*(15+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [84810458353238984183917833346]), (1, []), (0, [76595257143932515904192647477]), (0, []), (1, [29629393434975078040325892916])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight17 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 17^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(17+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 17^(l*(x+1))] := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact verify (a:=17) (p:=17) 23 (2^30*(17+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [15398887980241916149848503584]), (0, []), (0, [19555899821517099257223878244, 2829787338705172299246652058, 10292551089656541311053303452]), (0, []), (0, [19790900945631803264737507446])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight19 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 19^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(19+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 19^(l*(x+1))] := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact verify (a:=19) (p:=19) 23 (2^30*(19+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [106877884371695651012810856096]), (0, [188356022172175606092289574456, 151271903843418210076996269006]), (0, [167193136321033527647908769501]), (0, []), (0, [79613043185539303692622357318, 119434300463689714738346427650, 245505349069159033589419004052, 153348468903267156447112525898, 198995647874373705044629597397])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight21 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 21^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(21+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 21^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=21) (p:=3) 60 (2^30*(21+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [34395698934812793187265625490]), (1, []), (0, [8228020705030334489054185687]), (0, []), (1, [37929132082642752937216686190])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight23 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 23^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(23+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 23^(l*(x+1))] := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact verify (a:=23) (p:=23) 22 (2^30*(23+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [365023709286762508038899425245]), (0, []), (0, [224912506512149967318037165640]), (0, []), (0, [903141663993277322393576982627])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight25 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 25^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(25+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 25^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=25) (p:=5) 44 (2^30*(25+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [3800352148330970599844980249062]), (0, []), (0, [1264233211763221837715201227096, 5487234091364365389382243164062, 5394862319434245869036622210403]), (1, []), (0, [1154440225332199387291137695312])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight27 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 27^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(27+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 27^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=27) (p:=3) 63 (2^30*(27+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [827308179515744909529082804192]), (1, []), (0, [365358630893310631261547926384]), (0, []), (1, [339649350190313881569036329974])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight29 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 29^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(29+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 29^(l*(x+1))] := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  exact verify (a:=29) (p:=29) 21 (2^30*(29+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1333227938811693024143880527094]), (0, []), (0, [3626062407079647816968715268281, 1295988979405464850778188192945, 2271922768514155038014310827152]), (0, []), (0, [1836321913008141695884881583627])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight31 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 31^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(31+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 31^(l*(x+1))] := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact verify (a:=31) (p:=31) 21 (2^30*(31+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [9055433390254460166211102286104]), (0, [12562956591686827221523868665249, 7756562027825932705591558921759]), (0, [18032958432957937651020556998357]), (0, [14027071108191789046581568021740, 14943310475397104852696378558284, 4188535765544570335273025202997, 11712522824246268760884690238333]), (0, [19048174632998900703494661653104, 1875625432500976238981561090555, 4675961578833899367480490044401, 11615884389118400650910681572998, 11016717918711423182334043642640])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight33 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 33^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(33+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 33^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=33) (p:=3) 65 (2^30*(33+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [5785703343177009166578431465464]), (1, []), (0, [3409259632414763896400098031077]), (0, []), (1, [3754529796961255977462820050103])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight35 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 35^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(35+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 35^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=35) (p:=5) 45 (2^30*(35+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [25145562251406195262986707960662]), (0, []), (0, [21827908462440972248684900069596, 25546457691508929966061397214062, 14938151274591979638818049379153]), (1, []), (0, [20767135651103495724281925085937])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight37 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 37^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(37+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 37^(l*(x+1))] := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact verify (a:=37) (p:=37) 21 (2^30*(37+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [175438711556423213533197242250609]), (0, [635395668277333860610256673790093, 67316934063777342035929484090584]), (0, [807336054611571512028368109262797, 128316512548987790783862007833135, 480261039725705982465039491358804]), (0, []), (0, [793278479257902186949955978538422, 664608984100315349203648459471056, 333577444198498881724662924840301, 828730399869766335002440942270772, 347803598091744621704587690244931])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight39 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 39^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(39+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 39^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=39) (p:=3) 68 (2^30*(39+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [92115989631346346257858960549846]), (1, []), (0, [207984021480373176628801622333086]), (0, []), (1, [213743376192938239833137865846463])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight41 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 41^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(41+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 41^(l*(x+1))] := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  exact verify (a:=41) (p:=41) 21 (2^30*(41+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1616867250743433758020160200676016]), (0, []), (0, [1098187198112977029340495388341843, 6904394396024971663977762245731705, 6932096929581898811765608694636753]), (0, [3458780914314958482658740975251531, 2564842923254775687298037211588198, 5784182175715048131014955690117146, 5970799079413145002318966180074762]), (0, [549346291626636891710762118440005])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight43 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 43^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(43+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 43^(l*(x+1))] := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  exact verify (a:=43) (p:=43) 21 (2^30*(43+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [13327708436382285380165491768803665]), (0, [13435588511946683104643632696286963, 9982768603325125530077470090579731]), (0, [13559349117145535740023026715303694]), (0, []), (0, [19488444806810534851510704359944378, 8573682482121202007601552693312936, 13715130394139386178782338702935845, 4009702286652750122614990778852566, 19975583205072863435684731702193400])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight45 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 45^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(45+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 45^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=45) (p:=3) 69 (2^30*(45+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [467856431332952702064895609012147]), (1, []), (0, [265326683519964072632919126981682]), (0, []), (1, [476538732485767574165194579773778])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight47 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 47^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(47+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 47^(l*(x+1))] := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  exact verify (a:=47) (p:=47) 20 (2^30*(47+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [2182703518728880301840237989221572]), (0, []), (0, [1935640622626105622968896410544854]), (0, []), (0, [935985418655037502670303477203699])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight49 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 49^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(49+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 49^(l*(x+1))] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact verify (a:=49) (p:=7) 41 (2^30*(49+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [24068610179898378673865276903075523]), (0, [28037527042855952208361420487246035, 23015744823863375920629303240290002]), (0, [13016129258557453996573544716682005]), (0, []), (0, [33744428648153612471651042964151418, 5554486238855149079999259661598390, 14093379687472761632372614731688900, 20828143008346623793036308272234851, 30417021200337737227978821443054295])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight51 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 51^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(51+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 51^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=51) (p:=3) 71 (2^30*(51+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [3052686536879635499315267190139222]), (1, []), (0, [7140544067540463150205681360445758]), (0, []), (1, [5549138834182870658679794504047882])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight53 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 53^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(53+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 53^(l*(x+1))] := by
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact verify (a:=53) (p:=53) 21 (2^30*(53+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [611690147100859807554101494975673976]), (0, []), (0, [120967595815293700835064181991978966, 483357262744130053952399507123193149, 918307164558464591333651185030478915]), (0, []), (0, [143102344441814241715555058797261101])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight55 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 55^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(55+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 55^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=55) (p:=5) 50 (2^30*(55+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [53987941935296812715336339832993587]), (0, []), (0, [18701622069579056463433659680785221, 71518846314330626879753361233667187, 14165256903055875707939251340191653]), (1, []), (0, [34546107385831416236111426302960937])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight57 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 57^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(57+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 57^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=57) (p:=3) 73 (2^30*(57+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [59289064960488141090995863338373222]), (1, []), (0, [43329570666355281893421466130415061]), (0, []), (1, [27633801980774185800806981194850866])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight59 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 59^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(59+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 59^(l*(x+1))] := by
  have : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  exact verify (a:=59) (p:=59) 20 (2^30*(59+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [217325502596846280900391858660442262]), (0, []), (0, [193769896972326753529446023963735782]), (0, []), (0, [78871853715622376308974963896095534])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight61 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 61^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(61+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 61^(l*(x+1))] := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  exact verify (a:=61) (p:=61) 20 (2^30*(61+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [458488659885407455824092234723127657]), (0, [493007914754494583907147572039812886, 154894696047383777961001454151642996]), (0, [366879785315546984462166337007285041, 185005045857703415220399860418197822, 437804734011349291311379124289268370]), (0, [165586434150832339695911286610819343, 108570392414133757311264016910247363, 471883670329416314051189921524715689, 484807871632797651271797320334151387]), (0, [19883819680995157619075820633894926, 465605053527099511545082710159119246, 182610451044958514891801012165749267, 100853854463652568436878107000080926, 50991167832532872238943371814186401])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight63 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 63^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(63+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 63^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=63) (p:=3) 74 (2^30*(63+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [63201627384646133283173829456705346]), (1, []), (0, [54816000206701230632745644469907009]), (0, []), (1, [73715211796007430120912465327910960])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight65 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 65^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(65+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 65^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=65) (p:=5) 51 (2^30*(65+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [153451181381937724009584685776459287]), (0, []), (0, [322393523653233251108240036066666471, 180036708284004792598345733973339062, 397565139383605574297057901097160403]), (1, []), (0, [404095132284816252497410857403523437])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight67 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 67^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(67+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 67^(l*(x+1))] := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  exact verify (a:=67) (p:=67) 20 (2^30*(67+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1656642676377215685969384164928671796]), (0, [650077036360438728919612078187974133, 2867172875056718198997977015196466987]), (0, [2181163722583197657675476919826703775]), (0, []), (0, [2419811217412015037702249266197755629, 1407928258584694176103278967534257175, 370354225820239951228776556240138769, 2189017064021262694302601774328072528, 2251075982941961858509461221812471036])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight69 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 69^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(69+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 69^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=69) (p:=3) 76 (2^30*(69+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1000086693690859365342493312933026190]), (1, []), (0, [1238962077265177346848846966436999683]), (0, []), (1, [1692004393899537845190019347605453941])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight71 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 71^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(71+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 71^(l*(x+1))] := by
  have : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  exact verify (a:=71) (p:=71) 20 (2^30*(71+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1788666427133843827048586776017330053]), (0, []), (0, [541355296424008607576141570194602811]), (0, [2037235362591329435031875296149354432, 4610414891454812995069722122536649781, 2271056530958554839413740473074099779, 6684144855379769833672358800254944925]), (0, [5403631953130367233787909488225528689])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight73 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 73^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(73+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 73^(l*(x+1))] := by
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  exact verify (a:=73) (p:=73) 20 (2^30*(73+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [11872782585407176948818200051502170932]), (0, [7722762641539228074974822005884994331, 9556365358664053469756948837287517197]), (0, [289936753983789941318185121888114161, 15888473304160311140041003759294627778, 12828579970219855081479816218432417482]), (0, []), (0, [11877353409860758220151997452416764582, 796006636988246956368937864934273001, 10464860941457900142367063139456582476, 1657903894145899053064134150170091583, 2406472461804839797688008222266562441])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight75 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 75^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(75+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 75^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=75) (p:=3) 78 (2^30*(75+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [5640793074188772543334656843140684884]), (1, []), (0, [10992981345818564286911163506439129619]), (0, []), (1, [8430341323876081527358331137330710772])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight77 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 77^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(77+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 77^(l*(x+1))] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact verify (a:=77) (p:=7) 44 (2^30*(77+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [13674900853653101384023494910234706774]), (0, [1360847916539740271079296851753116349, 7978159452211846610315116820409777476]), (0, [6746418382386594698058808638857943275]), (0, []), (0, [983100492785761202706085691607105182, 9492779684931358088331989974567276125, 14231501180475140393724499776708329262, 1397164348635003783876189446765268260, 13138516612151097682248691432099619307])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight79 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 79^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(79+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 79^(l*(x+1))] := by
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  exact verify (a:=79) (p:=79) 20 (2^30*(79+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [3756430321781619080030352356126503461]), (0, [37628444096047485862602705877639158799, 51193605911039134520194558996477177735]), (0, [82986637065339796256584257095357883392]), (0, []), (0, [51623236252487064023293376614182017304, 21609930549003079266258705780276413716, 10979701102069858676846941852197897191, 89591548551531120292534390545921903946, 12796709860959788876470911730629494690])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight81 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 81^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(81+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 81^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=81) (p:=3) 77 (2^30*(81+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [4199893161137778090156479009968190323]), (1, []), (0, [5070066893272661032853223899624652325]), (0, []), (1, [5180778120806547845412583858080045910])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight83 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 83^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(83+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 83^(l*(x+1))] := by
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  exact verify (a:=83) (p:=83) 20 (2^30*(83+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [238123440389022675374372448276731071117]), (0, []), (0, [55843496792633864886182576980178565638]), (0, []), (0, [49469380904216965021897366549296290017])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight85 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 85^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(85+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 85^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=85) (p:=5) 54 (2^30*(85+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [45482522211257556364398704565353192287]), (0, []), (0, [5405568012698276162887096588041403971, 16657014259803728586890316945226573437, 17465034364625525269776691166784629153]), (1, []), (0, [40957032922274066018665932617715164062])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight87 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 87^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(87+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 87^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=87) (p:=3) 79 (2^30*(87+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [47714646627390149089193714489424100975]), (1, []), (0, [38682835316229882260344963979376257575]), (0, []), (1, [34377133068742619891033860889789594383])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight89 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 89^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(89+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 89^(l*(x+1))] := by
  have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  exact verify (a:=89) (p:=89) 19 (2^30*(89+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [5728708096064643554663528415773621596]), (0, []), (0, [10399071901289143744622977053107299063, 4022039569728365387963169690325540907, 3170371480408932720318606558640679022]), (0, []), (0, [7776139122786137254587717585725804934])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight91 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 91^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(91+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 91^(l*(x+1))] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact verify (a:=91) (p:=7) 46 (2^30*(91+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [736994562550488185904736863909701187962]), (0, [458503547804652272077033039758875070269, 430420888869900854518698465346405053395]), (0, [269028691158028253563487135573971341600]), (0, []), (0, [57842245113930689477446428459548639070, 81707858681538772877276349790356880139, 231991744921529766046150030964453435930, 647994686125147524454066147193155600179, 12251162950220221246499900737545529330])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight93 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 93^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(93+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 93^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=93) (p:=3) 79 (2^30*(93+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [43979141440704241282608469378346934235]), (1, []), (0, [20241762476545785452937667090059382024]), (0, []), (1, [17813438089991676450777441456279646096])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight95 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 95^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(95+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 95^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=95) (p:=5) 55 (2^30*(95+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [116782572244412406248502160084859590837]), (0, []), (0, [235929775063982840590664705837102435221, 136489077392443538606424123636481417187, 127257690567578515448467789169848535403]), (1, []), (0, [266855994691407763994032030072398507812])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight97 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 97^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(97+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 97^(l*(x+1))] := by
  have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  exact verify (a:=97) (p:=97) 20 (2^30*(97+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [514151972184904761538557330589776803675]), (0, [4722363252055274290814729384345059101811, 4816106628320794639809322176155155357240]), (0, [2200265727004487853668718122117707114341, 4904911431466603633078111033806161101412, 547823416058032980038773525916799175635]), (0, []), (0, [2115445113217955770717325101653994777964, 4163065870336785387262513135481429313822, 2907190305699693870183210031883309416069, 2177488365251317259427065427255681332916, 5326357563325584164491155985962604503859])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight99 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 99^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(99+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 99^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=99) (p:=3) 80 (2^30*(99+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [102951091137583551628045272909938954305]), (1, []), (0, [35495201799894128734146120928046288761]), (0, []), (1, [51558423082595557805717390148088982206])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight101 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 101^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(101+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 101^(l*(x+1))] := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  exact verify (a:=101) (p:=101) 19 (2^30*(101+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [114805995162608246712690630833816511152]), (0, []), (0, [52880454870696015224283165912041098250, 50921976861502726798136716506395963940, 64032417383641177742461264999776357244]), (0, [22917580847871161964892722575015994468, 82562220073175020901247891270747959473, 45451055275648076978743703294851185744, 63344759172429644651702288705958256274]), (0, [92247741942531901213218319802427315385])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight103 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 103^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(103+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 103^(l*(x+1))] := by
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  exact verify (a:=103) (p:=103) 19 (2^30*(103+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [122176714622176347756235812710147619350]), (0, [97286782747325066289714464809604884539, 21098257867506739661076900207545345117]), (0, [106566223259038158675107435978396907471]), (0, []), (0, [24972187314131764656990545336913433142, 48511990962155679508465313392138171329, 94537680739820435672633979494275794664, 36197169367010820751639554072054399941, 156218273301434768053556024288224098242])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight105 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 105^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(105+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 105^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=105) (p:=3) 80 (2^30*(105+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [61017017272195886368352310626933996281]), (1, []), (0, [47826135274570770885582512626230823348]), (0, []), (1, [143029626522971964060511985150048636659])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight107 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 107^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(107+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 107^(l*(x+1))] := by
  have : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  exact verify (a:=107) (p:=107) 19 (2^30*(107+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [335292225605249257361727155922564112748]), (0, []), (0, [144023727369368241209701374925093946176]), (0, []), (0, [214084643456509923147485828375264339777])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight109 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 109^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(109+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 109^(l*(x+1))] := by
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  exact verify (a:=109) (p:=109) 19 (2^30*(109+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [151546726049625719905589726657964907542]), (0, [349873166716413984702168189845167159906, 93660046020051248509911345845766119157]), (0, [126133608866985455424101369666458037556, 304710268091755196758109700011711697538, 260075658881831391598423245385976790821]), (0, []), (0, [461961348477193182878979256664246384530, 298922688963257955661827856377596923116, 125196136709034578381377535584307230433, 327061207044180712667913153250006113212, 368767268170578213245869557816194823537])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight111 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 111^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(111+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 111^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=111) (p:=3) 81 (2^30*(111+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [217625982673370856733019865394738048927]), (1, []), (0, [192591535483310402539080473163708762310]), (0, []), (1, [210258058150069059753409429776502178428])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight113 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 113^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(113+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 113^(l*(x+1))] := by
  have : Fact (Nat.Prime 113) := ⟨by norm_num⟩
  exact verify (a:=113) (p:=113) 19 (2^30*(113+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [79188713198024769085361213552997479266]), (0, []), (0, [209735193953801927716519097585976878016, 346300436010150123938661976987467557746, 889822341179614634491897251425671349703]), (0, []), (0, [168955754364250683466803535103991153267])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight115 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 115^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(115+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 115^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=115) (p:=5) 56 (2^30*(115+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [698523089108765982039242577991031361412]), (0, []), (0, [513087664402643700364752539164776628971, 1112381444781276381774885785727123745312, 1277764794000300411601094111219223160403]), (1, []), (0, [1162081187268939054769571455330449382812])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight117 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 117^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(117+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 117^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=117) (p:=3) 84 (2^30*(117+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [1993449476630767249404219096249751895449]), (1, []), (0, [6742551207622089702410577789985341568255]), (0, []), (1, [8008938070092313765917683885534791676569])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight119 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 119^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(119+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 119^(l*(x+1))] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact verify (a:=119) (p:=7) 47 (2^30*(119+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [4533380916161200777969807148362243543791]), (0, [2720271388017557081904407519320115384401, 4495755605169260734183301655112668012738]), (0, [2079659776087826321603483150747062555977]), (0, []), (0, [820163289630579774175567762634835451320, 2819683622164398143702175378120477292334, 2868135011716133259405533940854238013333, 5025796384230307371032304610258348673165, 1521573267078832563498277123291196003796])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight121 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 121^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(121+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 121^(l*(x+1))] := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact verify (a:=121) (p:=11) 38 (2^30*(121+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [3452012112139058468262583540769818510632]), (0, []), (0, [2837495107261969503445693326003663564983]), (0, [706460669780415190193830960357521260725, 1803083724131832979195688626131970872565, 1234787328631010290902898868912598266301, 890159237844750026458091150525746999740]), (0, [3147211971039552924155380421883770534370])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight123 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 123^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(123+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 123^(l*(x+1))] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact verify (a:=123) (p:=3) 81 (2^30*(123+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [404048065663760163340789896756911234932]), (1, []), (0, [351908824652084858920205911125281374810]), (0, []), (1, [326005648694242475406816270166314127114])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem weight125 :
    let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i * 125^i)^l
    ∀ l x : ℕ, 2 ≤ l → l ≤ 6 → 1 ≤ x → x < 2^30*(125+1)^14 →
      ¬ D l x ≡ D l (x+1) [MOD 125^(l*(x+1))] := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact verify (a:=125) (p:=5) 57 (2^30*(125+1)^14) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    [(0, [6274569629547135171174583927541976929687]), (0, []), (0, [4289881194835365096668380028591979352096, 1424964155265827357776942430064086914062, 371929806806783592567394771589417132278]), (1, []), (0, [6354505917588481884431909444808959960937])]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem small (a l r : ℕ) (ha : 3 ≤ a) (ho : Odd a) (up : a ≤ 125) (hl : 2 ≤ l) (hu : l ≤ 6)
    (hr : 1 ≤ r) (hb : r < 2^30*(a+1)^14) :
    let D (k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
    ¬ D r ≡ D (r+1) [MOD a^(l*(r+1))] := by
  obtain ⟨u,rfl⟩ := ho
  have h₁ : 1 ≤ u := by omega
  have h₂ : u ≤ 62 := by omega
  interval_cases u
  · exact weight3 l r hl hu hr hb
  · exact weight5 l r hl hu hr hb
  · exact weight7 l r hl hu hr hb
  · exact weight9 l r hl hu hr hb
  · exact weight11 l r hl hu hr hb
  · exact weight13 l r hl hu hr hb
  · exact weight15 l r hl hu hr hb
  · exact weight17 l r hl hu hr hb
  · exact weight19 l r hl hu hr hb
  · exact weight21 l r hl hu hr hb
  · exact weight23 l r hl hu hr hb
  · exact weight25 l r hl hu hr hb
  · exact weight27 l r hl hu hr hb
  · exact weight29 l r hl hu hr hb
  · exact weight31 l r hl hu hr hb
  · exact weight33 l r hl hu hr hb
  · exact weight35 l r hl hu hr hb
  · exact weight37 l r hl hu hr hb
  · exact weight39 l r hl hu hr hb
  · exact weight41 l r hl hu hr hb
  · exact weight43 l r hl hu hr hb
  · exact weight45 l r hl hu hr hb
  · exact weight47 l r hl hu hr hb
  · exact weight49 l r hl hu hr hb
  · exact weight51 l r hl hu hr hb
  · exact weight53 l r hl hu hr hb
  · exact weight55 l r hl hu hr hb
  · exact weight57 l r hl hu hr hb
  · exact weight59 l r hl hu hr hb
  · exact weight61 l r hl hu hr hb
  · exact weight63 l r hl hu hr hb
  · exact weight65 l r hl hu hr hb
  · exact weight67 l r hl hu hr hb
  · exact weight69 l r hl hu hr hb
  · exact weight71 l r hl hu hr hb
  · exact weight73 l r hl hu hr hb
  · exact weight75 l r hl hu hr hb
  · exact weight77 l r hl hu hr hb
  · exact weight79 l r hl hu hr hb
  · exact weight81 l r hl hu hr hb
  · exact weight83 l r hl hu hr hb
  · exact weight85 l r hl hu hr hb
  · exact weight87 l r hl hu hr hb
  · exact weight89 l r hl hu hr hb
  · exact weight91 l r hl hu hr hb
  · exact weight93 l r hl hu hr hb
  · exact weight95 l r hl hu hr hb
  · exact weight97 l r hl hu hr hb
  · exact weight99 l r hl hu hr hb
  · exact weight101 l r hl hu hr hb
  · exact weight103 l r hl hu hr hb
  · exact weight105 l r hl hu hr hb
  · exact weight107 l r hl hu hr hb
  · exact weight109 l r hl hu hr hb
  · exact weight111 l r hl hu hr hb
  · exact weight113 l r hl hu hr hb
  · exact weight115 l r hl hu hr hb
  · exact weight117 l r hl hu hr hb
  · exact weight119 l r hl hu hr hb
  · exact weight121 l r hl hu hr hb
  · exact weight123 l r hl hu hr hb
  · exact weight125 l r hl hu hr hb
end PeakSieve

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro a l m r ha hb ho hl hu _ hr _ hm _ tie
  by_cases h : 2^30*(a+1)^14 ≤ r+1
  · exact LowPower.low_large a l m r ha ho hl hu hr hm tie h
  have test := (ModalBound.forced l a m r (by omega) (by omega) (by omega) tie).2.2.2.2
  exact PeakSieve.small a l r ha ho (by obtain ⟨u,e⟩ := ho; omega) hl hu (by omega) (by omega) test
