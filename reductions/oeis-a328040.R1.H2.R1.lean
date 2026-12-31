import OMAReductions.R_oeis_a328040_R1
import Mathlib

-- Reduction oeis-a328040.R1.H2.R1 of step oeis-a328040.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a328040_R1_H2_R1

-- Put m = floor(p/2). For 2 ≤ k ≤ m, use b = p−k with digits
-- 1 and k. The other rotation is f = k(p−k)+1. The count of
-- such prime rotations is a lower bound for the number of bases.
--
-- certified_interval verifies every index from 10001 through
-- 20000 by the kernel. The two rows mod 6 count primes and test
-- k from 2 through 54. Coprimality with the appropriate factorial
-- certifies primality below a square.
--
-- A bounded collection of digit pairs cannot work for all primes.
-- In no_bounded_digits a progression forces a proper divisor
-- obstruction for every unequal positive pair up to a given bound.
--
-- For the remaining range put N = m−1 and index k by i = k−2.
-- The local event u l i says l divides f. H1 concerns only the
-- final incomplete periods of simultaneous events at small primes
-- up to z = floor(sqrt(m)). Complete periods are evaluated by CRT.
-- If M is N times the product of local survival densities, H1
-- leaves at least 3M/4 indices, and zM ≥ 3N independently.
--
-- H2 involves first and second incidence counts at primes in
-- (z,m], summed on the sifted set. The pairs include the diagonal.
-- If v primes hit, the cost is v(4−v). At most three can hit
-- since f < (m+1)². Each remaining composite has a factor at most
-- m, so costs at least three. H2 allows a total cost of 2M.
-- This leaves at least M/12 prime rotations.

open Finset OMA.S_oeis_a328040

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 224743 ≤ p →
    let N := p/2-1
    let z := (p/2).sqrt
    let u := fun l i : ℕ => (i+2)^2 ≡ p*(i+2)+1 [MOD l]
    let S := (Icc 2 z).filter Nat.Prime
    let r := fun l : ℕ => (((range l).filter (u l)).card:ℚ) / l
    let M := (N:ℚ) * ∏ l ∈ S, (1-r l)
    let R := fun (D : Finset ℕ) x => ((range x).filter fun i => ∀ l ∈ D, u l i).card
    (-M)/4 ≤ ∑ D ∈ S.powerset, (-1:ℚ)^D.card *
      ((R D (N%(∏ l ∈ D, l)):ℚ) - (↑(N%(∏ l ∈ D, l):ℕ)) * ∏ l ∈ D, r l)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 224743 ≤ p →
    let N := p/2-1
    let z := (p/2).sqrt
    let u := fun l i : ℕ => (i+2)^2 ≡ p*(i+2)+1 [MOD l]
    let S := (Icc 2 z).filter Nat.Prime
    let r := fun l : ℕ => (((range l).filter (u l)).card:ℚ) / l
    let M := (N:ℚ) * ∏ l ∈ S, (1-r l)
    let G := (range N).filter (fun i => ∀ l ∈ S, ¬u l i)
    let L := (Ioc z (p/2)).filter Nat.Prime
    4*(∑ l ∈ L, ((G.filter (u l)).card:ℚ)) ≤ 2*M +
        ∑ l ∈ L, ∑ t ∈ L, ((G.filter (fun i => u l i ∧ u t i)).card:ℚ)

lemma digits_pair {x y b : ℕ} (hb : 1 < b) (hx : 0 < x) (hxb : x < b) (hyb : y < b) :
    Nat.digits b (y + b*x) = [y,x] := by
  rw [Nat.digits_add b hb y x hyb (.inr hx.ne')]
  rw [Nat.digits_of_lt b x hx.ne' hxb]

lemma two_iff {x y b : ℕ} (hb : 1 < b) (hx : 0 < x) (hxb : x < b) (hyb : y < b) :
    IsGood b (y + b*x) ↔
      (y ≠ 1 ∨ x ≠ 1) ∧ (y + b*x).Prime ∧ (x + b*y).Prime := by
  unfold IsGood
  rw [digits_pair hb hx hxb hyb]
  have rot : ([y,x] : List ℕ).rotate 1 = [x,y] := by
    rw [List.rotate_cons_succ,List.rotate_zero]
    rfl
  simp only [List.length_cons,List.length_nil]
  constructor
  · rintro ⟨_,hne,hpr⟩
    refine ⟨?_,?_,?_⟩
    · by_contra! he
      apply hne
      simp [he.1,he.2]
    · simpa [Nat.ofDigits_cons] using hpr 0 (by decide)
    · simpa [rot,Nat.ofDigits_cons] using hpr 1 (by decide)
  · rintro ⟨hne,hp,hq⟩
    refine ⟨by decide,fun h => ?_,?_⟩
    · rcases hne with hne | hne
      · exact hne (h y (by simp))
      · exact hne (h x (by simp))
    · intro i hi
      interval_cases i
      · simpa [Nat.ofDigits_cons] using hp
      · simpa [rot,Nat.ofDigits_cons] using hq

lemma base_positive {n p b : ℕ} (he : Nat.nth Nat.Prime (n-1) = p)
    (h : b ∈ Ioo 1 p) (hg : IsGood b p) : 0 < a n := by
  classical
  unfold a
  subst p
  exact card_pos.mpr ⟨b,mem_filter.mpr ⟨h,hg⟩⟩

lemma from_k {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hlt : 2*k < p)
    (hq : (k*(p-k)+1).Prime) :
    p-k ∈ Ioo 1 p ∧ IsGood (p-k) p := by
  have hb : 1 < p-k := by omega
  refine ⟨mem_Ioo.mpr ⟨hb,by omega⟩,?_⟩
  have he : k+(p-k)*1 = p := by omega
  have h := (two_iff hb (by decide : 0 < 1) hb (by omega : k < p-k)).mpr
    ⟨Or.inl (by omega),by rw [he]; exact hp, by simpa [Nat.mul_comm,Nat.add_comm] using hq⟩
  rwa [he] at h

lemma from_factor {p d b : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hb : d < b)
    (he : p = b*d+1) (hq : (b+d).Prime) : b ∈ Ioo 1 p ∧ IsGood b p := by
  have hb' : 1 < b := by omega
  have hle : b ≤ b*d := Nat.le_mul_of_pos_right b (by omega)
  refine ⟨mem_Ioo.mpr ⟨hb',by omega⟩,?_⟩
  have h := (two_iff hb' (by omega : 0 < d) hb hb').mpr
    ⟨Or.inr (by omega),by rw [Nat.add_comm,←he]; exact hp, by simpa [Nat.add_comm] using hq⟩
  rwa [Nat.add_comm 1,←he] at h

lemma limits {p i : ℕ} (hp : Odd p) (hi : i < p/2-1) :
    2*(i+2) < p ∧ p/2 < (i+2)*(p-(i+2))+1 ∧
    (i+2)*(p-(i+2))+1 < (p/2+1)^2 := by
  obtain ⟨m,hm⟩ := hp
  have hf : p/2 = m := by omega
  rw [hf] at hi ⊢
  have ha : p-(i+2)+(i+2) = p := by omega
  have hb : (i+2)*(p-(i+2)) + (m-(i+2))^2 =
      m^2 + (i+2) := by
    have h : m-(i+2)+(i+2) = m := by omega
    have h' : p-(i+2) = m+(m-(i+2))+1 := by omega
    rw [h']
    nlinarith
  refine ⟨by omega,?_,?_⟩
  · have hh : m < p-(i+2) := by omega
    have := Nat.le_mul_of_pos_left (p-(i+2)) (by omega : 0 < i+2)
    omega
  · nlinarith [Nat.zero_le ((m-(i+2))^2)]

lemma quad_iff {p i : ℕ} (hi : i+2 ≤ p) (l : ℕ) :
    (i+2)^2 ≡ p*(i+2)+1 [MOD l] ↔ l ∣ (i+2)*(p-(i+2))+1 := by
  have h : (i+2)*(p-(i+2))+1+(i+2)^2 = p*(i+2)+1 := by
    have h' := Nat.sub_add_cancel hi
    nlinarith
  rw [Nat.modEq_iff_dvd' (by omega),← h,Nat.add_sub_cancel]

lemma small_factor {m f : ℕ} (h : 1 < f) (hf : f < (m+1)^2) (hc : ¬f.Prime) :
    ∃ l : ℕ, l.Prime ∧ l ≤ m ∧ l ∣ f := by
  rw [Nat.prime_def_le_sqrt] at hc
  push Not at hc
  obtain ⟨r,hr,hs,hd⟩ := hc h
  have hq : f.sqrt < m+1 := Nat.sqrt_lt.mpr (by rwa [←sq])
  exact ⟨r.minFac,Nat.minFac_prime (by omega),
    (Nat.minFac_le (by omega : 0 < r)).trans (by omega),
    dvd_trans (Nat.minFac_dvd r) hd⟩

lemma count_blocks (f : ℕ → Prop) [DecidablePred f] (n : ℕ) :
    Nat.count f n = Nat.rec (motive:=fun _ => ℕ) 0
      (fun i s => s + if f i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.count_succ,ih]

lemma count_rect (f : ℕ → Prop) [DecidablePred f] (a b : ℕ) :
    Nat.count f (a*b) = Nat.rec (motive:=fun _ => ℕ) 0
      (fun j s => s + Nat.rec (motive:=fun _ => ℕ) 0
        (fun i t => t + if f (a*j+i) then 1 else 0) a) b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ,Nat.count_add,ih,count_blocks]

lemma prime_by_units {x b : ℕ} (hx : 1 < x) (h : x < (b+1)^2)
    (hu : x.gcd (Nat.factorial b) = 1) : x.Prime := by
  by_contra hc
  obtain ⟨l,hp,hl,hd⟩ := small_factor hx h hc
  apply hp.not_dvd_one
  rw [←hu]
  exact Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hl)

lemma no_bad {f : ℕ → Prop} [DecidablePred f] {N i : ℕ}
    (h : Nat.count f N = 0) (hi : i < N) : ¬ f i := by
  rw [Nat.count_eq_card_filter_range,card_eq_zero] at h
  intro he
  have hm : i ∈ (range N).filter f := mem_filter.mpr ⟨mem_range.mpr hi,he⟩
  rw [h] at hm
  exact notMem_empty _ hm

lemma count_window (a b N : ℕ) (hb : b < a) (ha : 1 < a) (he : a+N ≤ (b+1)^2) :
    Nat.count Nat.Prime (a+N) =
      Nat.count Nat.Prime a + Nat.count (fun i => (a+i).gcd b.factorial = 1) N := by
  rw [Nat.count_add]
  congr 1
  apply le_antisymm
  · apply Nat.count_mono_left
    intro k hk h
    change Nat.Prime (a+k) at h
    exact Nat.coprime_iff_gcd_eq_one.mp
      (h.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬a+k ≤ b) (h.dvd_factorial.mp hd)))
  · apply Nat.count_mono_left
    intro k hk h
    exact prime_by_units (b:=b) (by omega) (by omega) h

set_option maxRecDepth 4000 in
lemma small_pi : Nat.count Nat.Prime 331 = 66 := by
  have h := count_window 19 18 312 (by decide) (by decide) (by decide)
  have hi : Nat.count Nat.Prime 19 = 7 := by decide
  have hu : Nat.count (fun i => (19+i).gcd (Nat.factorial 18) = 1) 312 = 59 := by
    rw [count_blocks]
    decide
  rw [hi,hu] at h
  exact h

lemma cutoff_count (hunits : Nat.count (fun i => (331+i).gcd (Nat.factorial 330) = 1)
    104412 = 9934) : Nat.count Nat.Prime 104743 = 10000 := by
  have h := count_window 331 330 104412 (by decide) (by decide) (by decide)
  rw [small_pi,hunits] at h
  exact h

lemma count_step (hcount : Nat.count (fun i => (104743+i).gcd (Nat.factorial 480) = 1)
    120000 = 10000) (hfirst : Nat.count Nat.Prime 104743 = 10000) :
    Nat.count Nat.Prime 224743 = 20000 := by
  have h := count_window 104743 480 120000 (by decide) (by decide) (by decide)
  rw [hfirst,hcount] at h
  exact h

lemma prime_lower {n : ℕ} (hn : 10000 < n)
    (hcap : Nat.count Nat.Prime 104743 ≤ 10000) :
    104743 ≤ Nat.nth Nat.Prime (n-1) := by
  let p := Nat.nth Nat.Prime (n-1)
  have he : Nat.count Nat.Prime p = n-1 := Nat.primeCounting'_nth_eq _
  have hp : p.Prime := Nat.prime_nth_prime _
  by_contra! hl
  have hle : p+1 ≤ 104743 := hl
  have hc := (Nat.count_monotone Nat.Prime hle).trans hcap
  rw [Nat.count_succ,he,if_pos hp] at hc
  omega

lemma prime_upper {n : ℕ} (hn : n ≤ 20000) (hn' : 0 < n)
    (hcount : Nat.count Nat.Prime 224743 = 20000) :
    Nat.nth Nat.Prime (n-1) < 224743 := by
  by_contra! h
  have hh := Nat.count_monotone Nat.Prime h
  have he : Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)) = n-1 :=
    Nat.primeCounting'_nth_eq _
  rw [he,hcount] at hh
  omega

lemma six_count (f : ℕ → Prop) [DecidablePred f]
    (h : ∀ i, f i → i%6 = 0 ∨ i%6 = 4) (N : ℕ) :
    Nat.count f (6*N) =
      Nat.count (fun i => f (6*i)) N + Nat.count (fun i => f (6*i+4)) N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hn₁ : ¬ f (6*n+1) := fun he => by have := h _ he; omega
    have hn₂ : ¬ f (6*n+2) := fun he => by have := h _ he; omega
    have hn₃ : ¬ f (6*n+3) := fun he => by have := h _ he; omega
    have hn₅ : ¬ f (6*n+5) := fun he => by have := h _ he; omega
    rw [Nat.mul_succ]
    rw [Nat.count_succ,Nat.count_succ,Nat.count_succ,Nat.count_succ,
      Nat.count_succ,Nat.count_succ,ih,Nat.count_succ,Nat.count_succ]
    rw [if_neg hn₁,if_neg hn₂,if_neg hn₃,if_neg hn₅]
    omega

lemma six_ok {a b : ℕ} (ha : a%6 = 1) (hb : 3 ≤ b) (i : ℕ) (h : (a+i).gcd (Nat.factorial b) = 1) :
    i%6 = 0 ∨ i%6 = 4 := by
  have hn (l : ℕ) (hl : 1 < l) (hu : l ≤ b) : ¬l ∣ a+i := by
    intro hd
    have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (show 0 < l by omega) hu)
    rw [h] at hdiv
    exact (show l ≠ 1 by omega) (Nat.eq_one_of_dvd_one hdiv)
  have := hn 2 (by decide) (by omega)
  have := hn 3 (by decide) (by omega)
  omega

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5200 in
lemma first_row :
    Nat.count (fun i => (331+6*i).gcd (Nat.factorial 330) = 1) 17402 = 4958 := by
  rw [show 17402 = 128*135+122 by decide,Nat.count_add,count_rect,count_blocks]
  decide

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5200 in
lemma second_row :
    Nat.count (fun i => (331+(6*i+4)).gcd (Nat.factorial 330) = 1) 17402 = 4976 := by
  rw [show 17402 = 128*135+122 by decide,Nat.count_add,count_rect,count_blocks]
  decide

lemma lower_census : Nat.count Nat.Prime 104743 = 10000 := by
  apply cutoff_count
  rw [show 104412 = 6*17402 by decide, six_count _ (six_ok (a:=331) (b:=330) (by decide) (by decide)), first_row, second_row]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
lemma third_row :
    Nat.count (fun i => (104743+6*i).gcd (Nat.factorial 480) = 1) 20000 = 4994 := by
  rw [show 20000 = 125*160 by decide,count_rect]
  decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
lemma fourth_row :
    Nat.count (fun i => (104743+(6*i+4)).gcd (Nat.factorial 480) = 1) 20000 = 5006 := by
  rw [show 20000 = 125*160 by decide,count_rect]
  decide

lemma count_new :
    Nat.count (fun i => (104743+i).gcd (Nat.factorial 480) = 1) 120000 = 10000 := by
  rw [show 120000 = 6*20000 by decide,
    six_count _ (six_ok (a:=104743) (b:=480) (by decide) (by decide)),third_row,fourth_row]

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 16000 in
lemma rotation_0_0 :
    Nat.count (fun i : ℕ =>
    let p := 104743+(6*i)
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 10000 = 0 := by
  rw [show 10000 = 100*100 by decide,count_rect]
  decide

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 16000 in
lemma rotation_0_10000 :
    Nat.count (fun i : ℕ =>
    let p := 104743+(6*(10000+i))
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 10000 = 0 := by
  rw [show 10000 = 100*100 by decide,count_rect]
  decide

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 16000 in
lemma rotation_4_0 :
    Nat.count (fun i : ℕ =>
    let p := 104743+(6*i+4)
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 10000 = 0 := by
  rw [show 10000 = 100*100 by decide,count_rect]
  decide

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 16000 in
lemma rotation_4_10000 :
    Nat.count (fun i : ℕ =>
    let p := 104743+(6*(10000+i)+4)
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 10000 = 0 := by
  rw [show 10000 = 100*100 by decide,count_rect]
  decide

lemma cert_new :
    Nat.count (fun i : ℕ =>
    let p := 104743+i
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 120000 = 0 := by
  rw [show 120000 = 6*20000 by decide]
  rw [six_count _ (fun i hi => six_ok (a:=104743) (b:=480) (by decide) (by decide) i hi.1)]
  rw [show 20000 = 10000+10000 by decide,Nat.count_add,rotation_0_0,rotation_0_10000,
    Nat.count_add,rotation_4_0,rotation_4_10000]

lemma interval_good {p : ℕ} (hp : p.Prime) (hlo : 104743 ≤ p) (hhi : p < 224743)
    (hcert : Nat.count (fun i : ℕ =>
    let p := 104743+i
    p.gcd (Nat.factorial 480) = 1 ∧
      (List.range 53).any (fun j =>
        ((j+2)*(p-(j+2))+1).gcd (Nat.factorial 3500) == 1) = false) 120000 = 0) :
    ∃ b ∈ Ioo 1 p, IsGood b p := by
  have hi : p-104743 < 120000 := by omega
  have h := no_bad hcert hi
  dsimp only at h
  rw [Nat.add_sub_of_le hlo] at h
  have cop : p.gcd (Nat.factorial 480) = 1 :=
    Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr
      (fun hd => (by omega : ¬p ≤ 480) (hp.dvd_factorial.mp hd)))
  obtain ⟨j,hj,hq⟩ := List.any_eq_true.mp
    (Bool.eq_true_of_not_eq_false (fun e => h ⟨cop,e⟩))
  have hlt := List.mem_range.mp hj
  have hl : 1 < (j+2)*(p-(j+2))+1 := by
    have := Nat.mul_pos (show 0 < j+2 by omega) (show 0 < p-(j+2) by omega)
    omega
  have hu : (j+2)*(p-(j+2))+1 < (3500+1)^2 := by
    have := Nat.mul_le_mul (show j+2 ≤ 54 by omega)
      (show p-(j+2) ≤ 224742 by omega)
    norm_num
    omega
  have hprime := prime_by_units hl hu (eq_of_beq hq)
  exact ⟨p-(j+2),from_k hp (by omega) (by omega) hprime⟩

lemma certified_interval {n : ℕ} (hn : 10000 < n) (hhi : n ≤ 20000) : 0 < a n := by
  have hlo := prime_lower hn lower_census.le
  have hup := prime_upper hhi (by omega) (count_step count_new lower_census)
  obtain ⟨b,hb,hg⟩ := interval_good (Nat.prime_nth_prime _) hlo hup cert_new
  exact base_positive rfl hb hg

lemma base_residue {x y K : ℕ} (hx : 1 ≤ x) (hxK : x ≤ K)
    (hy : 1 ≤ y) (hyK : y ≤ K) (hne : x ≠ y) :
    let A := (K*K+K+2).factorial-1
    x < y*(A-y)+x*x ∧ A.Coprime (y*(A-y)+x*x) := by
  intro A
  have hfac := Nat.self_le_factorial (K*K+K+2)
  have hA : A+1 = (K*K+K+2).factorial := by unfold A; omega
  have ha : y < A := by omega
  have hx' : x ≤ x*x := Nat.le_mul_of_pos_right x hx
  have hy' : 0 < y*(A-y) := Nat.mul_pos hy (by omega)
  refine ⟨by omega,?_⟩
  let F := y*(A-y)+x*x
  let d := A.gcd F
  have h1 : d ∣ A := Nat.gcd_dvd_left _ _
  have h2 : d ∣ F := Nat.gcd_dvd_right _ _
  have h3 : d ∣ y*A := dvd_mul_of_dvd_right h1 _
  have he : F + y*y = y*A+x*x := by
    unfold F
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left y ha.le
    omega
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega : 0 < A)
  have hm : d ∣ A+1 := by
    rw [hA]
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := Nat.dvd_sub h3 h2
      have eq : y*A-F = y*y-x*x := by omega
      rw [eq] at hh
      have hd := Nat.le_of_dvd (by apply Nat.sub_pos_of_lt; nlinarith : 0 < y*y-x*x) hh
      have := Nat.mul_le_mul hyK hyK
      exact Nat.dvd_factorial dp (by omega)
    · have hh := Nat.dvd_sub h2 h3
      have eq : F-y*A = x*x-y*y := by omega
      rw [eq] at hh
      have hd := Nat.le_of_dvd (by apply Nat.sub_pos_of_lt; nlinarith : 0 < x*x-y*y) hh
      have := Nat.mul_le_mul hxK hxK
      exact Nat.dvd_factorial dp (by omega)
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_iff_right h1).mpr hm))

lemma fixed_obstruction (K B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ x y b : ℕ, 1 ≤ x → x ≤ K → 1 ≤ y → y ≤ K →
      x ≠ y → p = y+b*x → ¬ (x+b*y).Prime := by
  let A := (K*K+K+2).factorial-1
  let S := ((Icc 1 K) ×ˢ (Icc 1 K)).filter (fun e => e.1 ≠ e.2)
  let F := fun e : ℕ × ℕ => e.2*(A-e.2)+e.1*e.1
  let D := ∏ e ∈ S, F e
  have bounds (e : ℕ × ℕ) (he : e ∈ S) : 0 < F e ∧ A.Coprime (F e) := by
    obtain ⟨h,hne⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hl,hk⟩ := mem_Icc.mp hx
    obtain ⟨hl',hk'⟩ := mem_Icc.mp hy
    obtain ⟨hf,hc⟩ := base_residue hl hk hl' hk' hne
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) hf,hc⟩
  have hD : 0 < D := prod_pos (fun e he => (bounds e he).1)
  have hC : A.Coprime D := Nat.coprime_prod_right_iff.mpr (fun e he => (bounds e he).2)
  obtain ⟨p,hp,hp',hc⟩ := Nat.forall_exists_prime_gt_and_modEq (B+K*D+K) hD.ne' hC
  refine ⟨p,hp',by omega,?_⟩
  intro x y b hx hxK hy hyK hne he hq
  have hs : (x,y) ∈ S := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx,hxK⟩,mem_Icc.mpr ⟨hy,hyK⟩⟩,hne⟩
  have hf : x < F (x,y) := (base_residue hx hxK hy hyK hne).1
  have hd : F (x,y) ∣ D := Finset.dvd_prod_of_mem _ hs
  have hd' : F (x,y) ≤ D := Nat.le_of_dvd hD hd
  have hyA : y ≤ A := by
    unfold A
    have := Nat.self_le_factorial (K*K+K+2)
    omega
  have hmod := ((hc.of_dvd hd).sub_right (show y ≤ p by omega) hyA).mul_left y
  have heq : y*(p-y)+x*x = (x+b*y)*x := by rw [he,Nat.add_sub_cancel_left]; ring
  have hmod' : (x+b*y)*x ≡ F (x,y) [MOD F (x,y)] := by
    rw [← heq]
    exact hmod.add_right (x*x)
  have hdiv : F (x,y) ∣ (x+b*y)*x :=
    Nat.modEq_zero_iff_dvd.mp (hmod'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hlarge : D < x+b*y := by
    by_contra! h
    have hl : b ≤ b*y := Nat.le_mul_of_pos_right b hy
    have := Nat.mul_le_mul (show b ≤ D by omega) hxK
    rw [mul_comm D] at this
    omega
  have hcop : (F (x,y)).Coprime (x+b*y) :=
    (hq.coprime_iff_not_dvd.mpr fun h =>
      (not_le.mpr (hd'.trans_lt hlarge)) (Nat.le_of_dvd (by omega) h)).symm
  exact (not_le.mpr hf) (Nat.le_of_dvd hx (hcop.dvd_of_dvd_mul_left hdiv))

lemma no_bounded_digits (K B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ b ∈ Ioo 1 p, ∀ x y : ℕ,
      0 < x → x < b → y < b → p = y+b*x → IsGood b p → K < x ∨ K < y := by
  obtain ⟨p,hp,hB,ob⟩ := fixed_obstruction K B
  refine ⟨p,hp,hB,?_⟩
  intro b hb x y hx hxb hyb he hg
  obtain ⟨hb,hbp⟩ := mem_Ioo.mp hb
  have hy : 0 < y := by
    by_contra! h
    have hd : b ∣ p := by rw [he,show y=0 by omega,zero_add]; exact dvd_mul_right _ _
    have := (hp.dvd_iff_eq (by omega)).mp hd
    omega
  rw [he] at hg
  obtain ⟨hn,_,hq⟩ := (two_iff hb hx hxb hyb).mp hg
  have hne : x ≠ y := by
    intro hyx
    have hx' : x ≠ 1 := by omega
    have hd : x ∣ p := by rw [he,← hyx]; exact dvd_add dvd_rfl (dvd_mul_left _ _)
    have := (hp.dvd_iff_eq hx').mp hd
    omega
  by_contra! h
  exact ob x y b hx h.1 hy h.2 hne he hq

lemma at_most_three {f m : ℕ} (hf : 0 < f) (h : f < (m+1)^2) :
    ((Ioc m.sqrt m).filter (fun l => l.Prime ∧ l ∣ f)).card ≤ 3 := by
  let V := (Ioc m.sqrt m).filter (fun l => l.Prime ∧ l ∣ f)
  have sub : V ⊆ f.primeFactors := by
    intro l hl
    obtain ⟨_,hp,hd⟩ := mem_filter.mp hl
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,hf.ne'⟩
  have hprod : ∏ l ∈ V, l ∣ f :=
    (Finset.prod_dvd_prod_of_subset V f.primeFactors id sub).trans (Nat.prod_primeFactors_dvd f)
  have lo : (m.sqrt+1) ^ V.card ≤ ∏ l ∈ V, l := by
    rw [← prod_const]
    exact prod_le_prod' (fun l hl => (mem_Ioc.mp (mem_filter.mp hl).1).1)
  by_contra! hn
  have hi : (m.sqrt+1)^4 ≤ f :=
    (Nat.pow_le_pow_right (by omega : 0 < m.sqrt+1) (show 4 ≤ V.card from hn)).trans
      (lo.trans (Nat.le_of_dvd hf hprod))
  have hq : m+1 ≤ (m.sqrt+1)^2 := Nat.lt_succ_sqrt' m
  have hl := Nat.pow_le_pow_left hq 2
  rw [← pow_mul] at hl
  exact (not_le.mpr h) (hl.trans hi)

lemma charge {m f : ℕ} (h : 1 < f) (hf : f < (m+1)^2)
    (hs : ∀ l ∈ (Icc 2 m.sqrt).filter Nat.Prime, ¬ l ∣ f) :
    let v := ((Ioc m.sqrt m).filter (fun l => l.Prime ∧ l ∣ f)).card
    (3:ℚ) ≤ (if f.Prime then 3 else 0) + (v:ℚ)*(4-v) := by
  intro v
  have hle : v ≤ 3 := at_most_three (by omega) hf
  split
  · interval_cases v <;> norm_num
  · rename_i hc
    obtain ⟨l,hp,hm,hd⟩ := small_factor h hf hc
    have hgt : m.sqrt < l := by
      by_contra! hl
      exact hs l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hl⟩,hp⟩) hd
    have hpos : 0 < v := card_pos.mpr
      ⟨l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,hm⟩,hp,hd⟩⟩
    interval_cases v <;> norm_num

lemma count_bases {n p : ℕ} (he : Nat.nth Nat.Prime (n-1) = p)
    (hp : p.Prime) (ho : Odd p) (S : Finset ℕ) (hS : S ⊆ range (p/2-1)) :
    (S.filter (fun i => ((i+2)*(p-(i+2))+1).Prime)).card ≤ a n := by
  classical
  unfold a
  subst p
  refine card_le_card_of_injOn (fun i => Nat.nth Nat.Prime (n-1) - (i+2)) ?_ ?_
  · intro i hi
    obtain ⟨hs,hq⟩ := mem_filter.mp hi
    have hlt := (limits ho (mem_range.mp (hS hs))).1
    exact mem_filter.mpr (from_k hp (by omega) hlt hq)
  · intro i hi j hj hij
    have hi' := mem_range.mp (hS (mem_filter.mp hi).1)
    have hj' := mem_range.mp (hS (mem_filter.mp hj).1)
    dsimp at hij
    omega

lemma rotation_bound {n p : ℕ} (he : Nat.nth Nat.Prime (n-1) = p)
    (hp : p.Prime) (ho : Odd p) :
    let N := p/2-1
    let z := (p/2).sqrt
    let u := fun l i : ℕ => (i+2)^2 ≡ p*(i+2)+1 [MOD l]
    let S := (Icc 2 z).filter Nat.Prime
    let G := (range N).filter (fun i => ∀ l ∈ S, ¬u l i)
    let V := fun i => ((Ioc z (p/2)).filter (fun l => l.Prime ∧ u l i)).card
    3 * (G.card:ℚ) ≤ 3 * (a n:ℚ) + ∑ i ∈ G, (V i:ℚ)*(4-V i) := by
  intro N z u S G V
  let f := fun i : ℕ => (i+2)*(p-(i+2))+1
  have row (i : ℕ) (hi : i ∈ G) :
      (3:ℚ) ≤ (if (f i).Prime then 3 else 0) + (V i:ℚ)*(4-V i) := by
    obtain ⟨hr,hs⟩ := mem_filter.mp hi
    have hi' : i < p/2-1 := mem_range.mp hr
    obtain ⟨hk,hlo,hhi⟩ := limits ho hi'
    have iffdiv (l : ℕ) : u l i ↔ l ∣ f i := quad_iff (by omega) l
    have clean : ∀ l ∈ S, ¬l ∣ f i := fun l hl hd => hs l hl ((iffdiv l).mpr hd)
    have hv : V i = ((Ioc z (p/2)).filter (fun l => l.Prime ∧ l ∣ f i)).card := by
      unfold V
      simp_rw [iffdiv]
    rw [hv]
    exact charge (by unfold f; omega) hhi clean
  have cost := Finset.sum_le_sum row
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (G.card:ℚ),← sum_filter,sum_const,
    nsmul_eq_mul,mul_comm _ (3:ℚ)] at cost
  refine cost.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast count_bases he hp ho G (filter_subset _ _)) (by norm_num)

lemma root_bound {p l : ℕ} (hl : Nat.Prime l) :
    ((range l).filter (fun i => (i+2)^2 ≡ p*(i+2)+1 [MOD l])).card ≤ 2 := by
  let : Fact l.Prime := ⟨hl⟩
  let S := (range l).filter (fun i => (i+2)^2 ≡ p*(i+2)+1 [MOD l])
  have eq (i : ℕ) (hi : i ∈ S) :
      ((i:ZMod l)+2)^2 = p*((i:ZMod l)+2)+1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hi).2
    push_cast at h
    exact h
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    refine (card_le_card (t:={i, ((p:ZMod l)-i-4).val}) ?_).trans card_le_two
    intro j hj
    have hi' := eq i hi
    have hj' := eq j hj
    have hz : ((j:ZMod l)-i)*((j:ZMod l)-((p:ZMod l)-i-4)) = 0 := by
      linear_combination hj' - hi'
    have hjv := ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · refine mem_insert.mpr (Or.inl ?_)
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp h₁)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hi).1)
    · refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
      rw [← sub_eq_zero.mp h₂,hjv]
  · change S.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

lemma root_two {p : ℕ} (hp : Odd p) :
    ((range 2).filter (fun i => (i+2)^2 ≡ p*(i+2)+1 [MOD 2])).card = 0 := by
  obtain ⟨m,rfl⟩ := hp
  apply card_eq_zero.mpr
  ext i
  simp only [mem_filter,mem_range,notMem_empty,iff_false]
  rintro ⟨hi,h⟩
  interval_cases i <;> norm_num [Nat.ModEq,Nat.add_mod,Nat.mul_mod] at h

lemma root_three {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) :
    ((range 3).filter (fun i => (i+2)^2 ≡ p*(i+2)+1 [MOD 3])).card = 0 := by
  have hn : p%3 ≠ 0 := fun he => (show p ≠ 3 by omega)
    ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero he))
  apply card_eq_zero.mpr
  ext i
  simp only [mem_filter,mem_range,notMem_empty,iff_false]
  rintro ⟨hi,hq⟩
  have cases : p%3 = 1 ∨ p%3 = 2 := by omega
  rcases cases with e|e <;> interval_cases i <;>
    norm_num [Nat.ModEq,Nat.add_mod,Nat.mul_mod,e] at hq

lemma density_lower (r : ℕ → ℚ) (h2 : r 2 = 0) (h3 : r 3 = 0)
    (hr : ∀ l : ℕ, l.Prime → (l:ℚ)*r l ≤ 2)
    (z : ℕ) (hz : 3 ≤ z) :
    3 ≤ (z:ℚ) * ∏ l ∈ (Icc 2 z).filter Nat.Prime, (1-r l) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases ht : z = 3
    · subst z
      rw [show (Icc 2 3).filter Nat.Prime = {2,3} by decide]
      norm_num [h2,h3]
    by_cases hp : z.Prime
    · have odd := hp.odd_of_ne_two (by omega)
      have hn : ¬(z-1).Prime := by
        intro hc
        have := hc.odd_of_ne_two (by omega)
        obtain ⟨a,ha⟩ := odd
        obtain ⟨b,hb⟩ := this
        omega
      have hz' : 5 ≤ z := by obtain ⟨a,ha⟩ := odd; omega
      have he : (Icc 2 z).filter Nat.Prime =
          insert z ((Icc 2 (z-2)).filter Nat.Prime) := by
        ext l
        simp only [mem_insert,mem_filter,mem_Icc]
        by_cases h : l = z
        · subst l; simp [hp,show 2 ≤ z by omega]
        by_cases h' : l = z-1
        · subst l; simp [hn,h]
        rw [or_iff_right h]
        exact and_congr_left (fun _ => by omega)
      rw [he,prod_insert (by simp; omega),← mul_assoc]
      have hh := ih (z-2) (by omega) (by omega)
      have ht : (0:ℚ) < ↑(z-2:ℕ) := by exact_mod_cast (by omega : 0 < z-2)
      have he' : (↑(z-2:ℕ):ℚ) ≤ z*(1-r z) := by
        rw [Nat.cast_sub (by omega : 2 ≤ z)]
        push_cast
        linarith [hr z hp]
      exact hh.trans (mul_le_mul_of_nonneg_right he'
        (nonneg_of_mul_nonneg_right (by linarith) ht))
    · have he : (Icc 2 z).filter Nat.Prime = (Icc 2 (z-1)).filter Nat.Prime := by
        ext l
        simp only [mem_filter,mem_Icc]
        by_cases h : l = z
        · subst l; simp [hp]
        exact and_congr_left (fun _ => by omega)
      rw [he]
      have hh := ih (z-1) (by omega) (by omega)
      have ht : (0:ℚ) < ↑(z-1:ℕ) := by exact_mod_cast (by omega : 0 < z-1)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le z 1)
        (nonneg_of_mul_nonneg_right (by linarith) ht))

lemma expected_lower {p z : ℕ} (hp : Nat.Prime p) (hp' : 3 < p) (hz : 3 ≤ z) :
    let u := fun l i : ℕ => (i+2)^2 ≡ p*(i+2)+1 [MOD l]
    let r := fun l : ℕ => (((range l).filter (u l)).card:ℚ) / l
    3 ≤ (z:ℚ) * ∏ l ∈ (Icc 2 z).filter Nat.Prime, (1-r l) := by
  intro u r
  apply density_lower r _ _ _ z hz
  · unfold r u
    rw [root_two (hp.odd_of_ne_two (by omega)),Nat.cast_zero,zero_div]
  · unfold r u
    rw [root_three hp hp',Nat.cast_zero,zero_div]
  · intro l hl
    have hpos : (l:ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    unfold r u
    rw [mul_div_cancel₀ _ hpos]
    exact_mod_cast (root_bound (p:=p) hl)

lemma count_pairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (U V : ℕ → Prop) [DecidablePred U] [DecidablePred V]
    (hu : ∀ i j : ℕ, i ≡ j [MOD a] → (U i ↔ U j))
    (hv : ∀ i j : ℕ, i ≡ j [MOD b] → (V i ↔ V j)) :
    ((range (a*b)).filter (fun i => U i ∧ V i)).card =
      ((range a).filter U).card * ((range b).filter V).card := by
  rw [← card_product]
  apply card_bij (fun i _ => (i%a,i%b))
  · intro i hi
    obtain ⟨_,u,v⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i ha),
      (hu _ _ (Nat.mod_modEq i a)).mpr u⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hb),
      (hv _ _ (Nat.mod_modEq i b)).mpr v⟩⟩
  · intro i hi j hj he
    have h : i ≡ j [MOD a*b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hx,hxu⟩ := mem_filter.mp hx
    obtain ⟨hy,hyv⟩ := mem_filter.mp hy
    let z := Nat.chineseRemainder hcop x y
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hcop x y ha.ne' hb.ne'), (hu _ _ z.property.1).mpr hxu,
      (hv _ _ z.property.2).mpr hyv⟩, ?_⟩
    have hx' : z.val % a = x := Eq.trans z.property.1 (Nat.mod_eq_of_lt (mem_range.mp hx))
    have hy' : z.val % b = y := Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_range.mp hy))
    exact Prod.ext hx' hy'

lemma period_all (u : ℕ → ℕ → Prop)
    (hu : ∀ l i j, i ≡ j [MOD l] → (u l i ↔ u l j))
    (D : Finset ℕ) (i j : ℕ) (he : i ≡ j [MOD ∏ l ∈ D, l]) :
    (∀ l ∈ D, u l i) ↔ (∀ l ∈ D, u l j) := by
  have e (l : ℕ) (hl : l ∈ D) := hu l i j
    (he.of_dvd (Finset.dvd_prod_of_mem (fun x => x) hl))
  exact ⟨fun h l hl => (e l hl).mp (h l hl),fun h l hl => (e l hl).mpr (h l hl)⟩

lemma full_period (u : ℕ → ℕ → Prop) [DecidableRel u]
    (hu : ∀ l i j, i ≡ j [MOD l] → (u l i ↔ u l j))
    (D : Finset ℕ) (hp : ∀ l ∈ D, Nat.Prime l) :
    ((range (∏ l ∈ D, l)).filter fun i => ∀ l ∈ D, u l i).card =
      ∏ l ∈ D, ((range l).filter (u l)).card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert l D hn ih =>
    have hl := hp l (mem_insert_self _ _)
    have hD : ∀ d ∈ D, Nat.Prime d := fun d hd => hp d (mem_insert_of_mem hd)
    have hd : 0 < ∏ r ∈ D, r := prod_pos (fun d h => (hD d h).pos)
    have hc : l.Coprime (∏ d ∈ D, d) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro d h
      exact (Nat.coprime_primes hl (hD d h)).mpr (fun he => hn (he ▸ h))
    rw [prod_insert hn,prod_insert hn,← ih hD]
    have he := count_pairs hl.pos hd hc (u l) (fun i => ∀ d ∈ D, u d i)
      (hu l) (period_all u hu D)
    simpa only [Finset.forall_mem_insert] using he

lemma periodic_count (d N : ℕ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ i j, i ≡ j [MOD d] → (f i ↔ f j)) :
    ((range N).filter f).card =
      N/d * ((range d).filter f).card + ((range (N%d)).filter f).card := by
  have step (q r : ℕ) :
      ((range (d*q+r)).filter f).card =
        q * ((range d).filter f).card + ((range r).filter f).card := by
    induction q with
    | zero => simp
    | succ q ih =>
      have shift (i : ℕ) : f (d+i) ↔ f i := hf _ _ (by simp [Nat.ModEq])
      simp only [Finset.card_filter] at ih ⊢
      rw [Nat.mul_succ,add_comm (d*q) d,add_assoc,sum_range_add]
      have he : (∑ i ∈ range (d*q+r), if f (d+i) then (1:ℕ) else 0) =
          ∑ i ∈ range (d*q+r), if f i then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        simp only [shift]
      rw [he,ih,Nat.succ_mul]
      omega
  have h := step (N/d) (N%d)
  rwa [Nat.div_add_mod] at h

lemma normalized_count (u : ℕ → ℕ → Prop) [DecidableRel u]
    (hu : ∀ l i j, i ≡ j [MOD l] → (u l i ↔ u l j))
    (D : Finset ℕ) (hp : ∀ l ∈ D, Nat.Prime l) (N : ℕ) :
    let d := ∏ l ∈ D, l
    let e := ∏ l ∈ D, (((range l).filter (u l)).card:ℚ) / l
    let R := fun x => ((range x).filter fun i => ∀ l ∈ D, u l i).card
    (R N:ℚ) = N*e + ((R (N%d):ℚ) - (↑(N%d:ℕ))*e) := by
  intro d e R
  have hd : 0 < d := prod_pos (fun l hl => (hp l hl).pos)
  have hde : (d:ℚ)*e = R d := by
    unfold e R d
    rw [prod_div_distrib, full_period u hu D hp, Nat.cast_prod,Nat.cast_prod]
    have hx : (∏ l ∈ D, (l:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr
      (fun l hl => by exact_mod_cast (hp l hl).ne_zero)
    field_simp
  have hq : (N:ℚ) = d * (↑(N/d:ℕ):ℚ) + (↑(N%d:ℕ):ℚ) := by
    exact_mod_cast (Nat.div_add_mod N d).symm
  have hN : R N = N/d * R d + R (N%d) :=
    periodic_count d N _ (period_all u hu D)
  rw [hN,Nat.cast_add,Nat.cast_mul,←hde,hq]
  ring

lemma sieve_expansion (u : ℕ → ℕ → Prop) [DecidableRel u] (S : Finset ℕ) (N : ℕ) :
    (((range N).filter (fun i => ∀ l ∈ S, ¬u l i)).card:ℚ) =
    ∑ D ∈ S.powerset, (-1:ℚ)^D.card *
      (((range N).filter (fun i => ∀ l ∈ D, u l i)).card:ℚ) := by
  have term (i : ℕ) :
      (if ∀ l ∈ S, ¬u l i then (1:ℚ) else 0) =
        ∏ l ∈ S, (1 - if u l i then (1:ℚ) else 0) := by
    split
    · rename_i h
      symm
      exact prod_eq_one (fun l hl => by rw [if_neg (h l hl),sub_zero])
    · rename_i h
      push Not at h
      obtain ⟨l,hl,hh⟩ := h
      exact (prod_eq_zero hl (by simp [hh])).symm
  have aux (D : Finset ℕ) (i : ℕ) :
      (∏ l ∈ D, if u l i then (1:ℚ) else 0) =
        if ∀ l ∈ D, u l i then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one (fun l hl => if_pos (h l hl))
    · rename_i h
      push Not at h
      obtain ⟨l,hl,hh⟩ := h
      exact prod_eq_zero hl (if_neg hh)
  rw [← sum_boole]
  simp_rw [term,Finset.prod_sub (fun _ => (1:ℚ)),prod_const_one,mul_one,aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← Finset.mul_sum, sum_boole]

lemma sieve_identity (u : ℕ → ℕ → Prop) [DecidableRel u]
    (hu : ∀ l i j, i ≡ j [MOD l] → (u l i ↔ u l j))
    (S : Finset ℕ) (hp : ∀ l ∈ S, Nat.Prime l) (N : ℕ) :
    let r := fun l : ℕ => (((range l).filter (u l)).card:ℚ) / l
    let M := (N:ℚ) * ∏ l ∈ S, (1-r l)
    let R := fun (D : Finset ℕ) x => ((range x).filter fun i => ∀ l ∈ D, u l i).card
    (((range N).filter (fun i => ∀ l ∈ S, ¬u l i)).card:ℚ) =
      M + ∑ D ∈ S.powerset, (-1:ℚ)^D.card *
        ((R D (N%(∏ l ∈ D, l)):ℚ) - (↑(N%(∏ l ∈ D, l):ℕ)) * ∏ l ∈ D, r l) := by
  intro r M R
  rw [sieve_expansion]
  unfold M
  rw [Finset.prod_sub (fun _ => (1:ℚ)) r S, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro D hD
  have h : ∀ l ∈ D, Nat.Prime l := fun l hl => hp l (mem_powerset.mp hD hl)
  have he := normalized_count u hu D h N
  change (-1:ℚ)^D.card * (R D N:ℚ) = _
  change (R D N:ℚ) = (N:ℚ)*(∏ l ∈ D, r l) +
    ((R D (N%(∏ l ∈ D, l)):ℚ) - (↑(N%(∏ l ∈ D, l):ℕ)) * ∏ l ∈ D, r l) at he
  rw [he,prod_const_one]
  ring

lemma quad_period (p l i j : ℕ) (he : i ≡ j [MOD l]) :
    ((i+2)^2 ≡ p*(i+2)+1 [MOD l]) ↔ ((j+2)^2 ≡ p*(j+2)+1 [MOD l]) := by
  have h := he.add_right 2
  have h₁ := h.pow 2
  have h₂ := (h.mul_left p).add_right 1
  exact ⟨fun hh => h₁.symm.trans (hh.trans h₂),fun hh => h₁.trans (hh.trans h₂.symm)⟩

lemma double_count (u : ℕ → ℕ → Prop) [DecidableRel u] (G L : Finset ℕ) :
    let v := fun i => (L.filter (fun l => u l i)).card
    (∑ i ∈ G, (v i:ℚ)*(4-v i)) =
      4*(∑ l ∈ L, ((G.filter (u l)).card:ℚ)) -
        ∑ l ∈ L, ∑ t ∈ L, ((G.filter (fun i => u l i ∧ u t i)).card:ℚ) := by
  intro v
  have single : (∑ i ∈ G, (v i:ℚ)) = ∑ l ∈ L, ((G.filter (u l)).card:ℚ) := by
    unfold v
    simp_rw [← sum_boole]
    rw [sum_comm]
  have pair (l : ℕ) :
      (∑ t ∈ L, ((G.filter (fun i => u l i ∧ u t i)).card:ℚ)) =
      ∑ i ∈ G, (if u l i then 1 else 0) * (v i:ℚ) := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : u l i
    · simp [h,v,sum_boole]
    · simp [h]
  have sq : (∑ l ∈ L, ∑ t ∈ L, ((G.filter (fun i => u l i ∧ u t i)).card:ℚ)) =
      ∑ i ∈ G, (v i:ℚ)*v i := by
    simp_rw [pair]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,sum_boole]
  rw [sq,← single,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma incidences (u : ℕ → ℕ → Prop) [DecidableRel u] (G : Finset ℕ) (z m : ℕ)
    (M : ℚ) :
    let L := (Ioc z m).filter Nat.Prime
    let V := fun i => ((Ioc z m).filter (fun l => l.Prime ∧ u l i)).card
    4*(∑ l ∈ L, ((G.filter (u l)).card:ℚ)) ≤ 2*M +
        ∑ l ∈ L, ∑ t ∈ L, ((G.filter (fun i => u l i ∧ u t i)).card:ℚ) →
    (∑ i ∈ G, (V i:ℚ)*(4-V i)) ≤ 2*M := by
  intro L V h
  have hv (i : ℕ) : V i = (L.filter (fun l => u l i)).card := by
    unfold V L
    rw [filter_filter]
  simp_rw [hv]
  exact (double_count u G L).trans_le (sub_le_iff_le_add.mpr h)

lemma quantitative (h₁ : H1) (h₂ : H2) {n p : ℕ} (he : Nat.nth Nat.Prime (n-1) = p)
    (hp : p.Prime) (hbig : 224743 ≤ p) :
    (↑(p/2-1:ℕ):ℚ) ≤ 4 * (↑((p/2).sqrt):ℚ) * a n := by
  let N := p/2-1
  let z := (p/2).sqrt
  let u := fun l i : ℕ => (i+2)^2 ≡ p*(i+2)+1 [MOD l]
  let S := (Icc 2 z).filter Nat.Prime
  let r := fun l : ℕ => (((range l).filter (u l)).card:ℚ) / l
  let M := (N:ℚ) * ∏ l ∈ S, (1-r l)
  let G := (range N).filter (fun i => ∀ l ∈ S, ¬u l i)
  have hz : 3 ≤ z := by
    by_contra! h
    have := Nat.sqrt_lt.mp (show (p/2).sqrt < 3 from h)
    omega
  have hs : ∀ l ∈ S, Nat.Prime l := fun l hl => (mem_filter.mp hl).2
  have reg : ∀ l i j, i ≡ j [MOD l] → (u l i ↔ u l j) := quad_period p
  have hG : 3 * M ≤ 4 * (G.card:ℚ) := by
    have h := h₁ p hp hbig
    have e := sieve_identity u reg S hs N
    dsimp only [M,G,N,z,r,S,u] at *
    linarith only [h,e]
  have ha : M ≤ 12 * (a n:ℚ) := by
    have cost := rotation_bound he hp (hp.odd_of_ne_two (by omega))
    have h := incidences u G z (p/2) M (h₂ p hp hbig)
    dsimp only [M,G,N,z,r,S,u] at *
    linarith only [h,cost,hG]
  have hb : 3 * (N:ℚ) ≤ (z:ℚ) * M := by
    unfold M
    rw [mul_left_comm (z:ℚ),mul_comm 3]
    exact mul_le_mul_of_nonneg_left (expected_lower hp (by omega) hz) (by positivity)
  change (N:ℚ) ≤ 4 * (z:ℚ) * a n
  linarith only [hb,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg z)]

lemma later_prime {n : ℕ} (hn : 20000 < n) : 224743 ≤ Nat.nth Nat.Prime (n-1) := by
  let p := Nat.nth Nat.Prime (n-1)
  have he : Nat.count Nat.Prime p = n-1 := Nat.primeCounting'_nth_eq _
  have hp : p.Prime := Nat.prime_nth_prime _
  by_contra! hl
  have hle : p+1 ≤ 224743 := hl
  have hc := Nat.count_monotone Nat.Prime hle
  rw [Nat.count_succ,he,if_pos hp,count_step count_new lower_census] at hc
  omega

theorem main : H1 → H2 → OMA.R_oeis_a328040_R1.H2 := by
  intro h₁ h₂
  intro n hn
  by_cases hh : n ≤ 20000
  · exact certified_interval hn hh
  let p := Nat.nth Nat.Prime (n-1)
  have hp : 224743 ≤ p := later_prime (by omega : 20000 < n)
  have h := quantitative h₁ h₂ (p:=p) (n:=n) rfl (Nat.prime_nth_prime _) hp
  by_contra! he
  have hz : a n = 0 := by omega
  rw [hz,Nat.cast_zero,mul_zero] at h
  have hh : 0 < p/2-1 := by omega
  exact (not_le.mpr (show (0:ℚ) < ↑(p/2-1:ℕ) by exact_mod_cast hh)) h

end OMA.R_oeis_a328040_R1_H2_R1
