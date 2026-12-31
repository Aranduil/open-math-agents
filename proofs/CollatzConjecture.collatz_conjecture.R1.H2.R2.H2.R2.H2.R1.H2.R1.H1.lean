import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @TheBeems; exact public folded-path and finite descent foundation
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393156
namespace R321LowCone

namespace FoldCore

private def offset : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * offset as

theorem offset_fold (es : List Nat) :
    (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) es)
    = (es.length , (offset es : Int)) := by
  induction es with
  | nil => rfl
  | cons a as ih => simp [offset , ih]

theorem natural_fold (es : List Nat) (x : Nat)
    (h : (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) es).2 =
      ((2 : Int) ^ es.sum - 3 ^ es.length) * x) :
    2 ^ es.sum * x = 3 ^ es.length * x + offset es := by
  rw [offset_fold] at h
  have hh : (offset es : Int) = ((2 : Int) ^ es.sum - 3 ^ es.length) * x := h
  have he : ((2 : Int) ^ es.sum) * (x : Int) = ((3 : Int) ^ es.length) * (x : Int) + (offset es : Int) := by
    rw [Int.sub_mul] at hh
    omega
  have hcast : ((2 ^ es.sum * x : Nat) : Int) = ((3 ^ es.length * x + offset es : Nat) : Int) := by
    simpa [Int.natCast_add , Int.natCast_mul , Int.natCast_pow] using he
  exact Int.ofNat_inj.mp hcast

private inductive OddPath : List Nat → Nat → Nat → Prop
  | nil (x : Nat) (hx : x % 2 = 1) : OddPath [] x x
  | cons (a : Nat) (es : List Nat) (x y z : Nat) (ha : 0 < a) (hx : x % 2 = 1)
      (edge : 2 ^ a * y = 3 * x + 1) (tail : OddPath es y z) : OddPath (a :: es) x z

theorem start_odd {es : List Nat} {x z : Nat} (h : OddPath es x z) : x % 2 = 1 := by
  cases h <;> assumption

theorem end_odd {es : List Nat} {x z : Nat} (h : OddPath es x z) : z % 2 = 1 := by
  induction h with
  | nil x hx => exact hx
  | cons a es x y z ha hx edge tail ih => exact ih

theorem from_natural (es : List Nat) (x z : Nat) (ho : z % 2 = 1)
    (hp : ∀ e ∈ es , 0 < e)
    (he : 2 ^ es.sum * z = 3 ^ es.length * x + offset es) : OddPath es x z := by
  induction es generalizing x with
  | nil =>
    simp [offset] at he
    subst x
    exact .nil z ho
  | cons a es ih =>
    have ha := hp a (by simp)
    have hh : 2 ^ a * (2 ^ es.sum * z) = 3 ^ es.length * (3 * x + 1) + 2 ^ a * offset es := by
      calc
        _ = 2 ^ (a + es.sum) * z := by rw [Nat.pow_add , Nat.mul_assoc]
        _ = 3 ^ (es.length + 1) * x + (3 ^ es.length + 2 ^ a * offset es) := he
        _ = _ := by simp [Nat.pow_succ , Nat.add_mul , Nat.add_assoc , Nat.mul_assoc , Nat.mul_comm]
    have hdiv : 2 ^ a ∣ 3 ^ es.length * (3 * x + 1) := by
      have hd := Nat.dvd_sub (Nat.dvd_mul_right (2 ^ a) (2 ^ es.sum * z)) (Nat.dvd_mul_right (2 ^ a) (offset es))
      rw [hh , Nat.add_sub_cancel] at hd
      exact hd
    obtain ⟨y , hy⟩ := Nat.Coprime.dvd_of_dvd_mul_left ((show Nat.Coprime 2 3 by decide).pow a es.length) hdiv
    have hyEq : 2 ^ a * y = 3 * x + 1 := hy.symm
    have ht : 2 ^ es.sum * z = 3 ^ es.length * y + offset es := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
      rw [hh , hy , Nat.mul_add]
      simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    have hxo : x % 2 = 1 := by
      obtain ⟨k , rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [Nat.pow_succ] at hyEq
      have h2 : 3 * x + 1 = 2 * (2 ^ k * y) := by simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hyEq.symm
      omega
    exact .cons a es x y z ha hxo hyEq (ih y (fun b hb => hp b (List.mem_cons_of_mem _ hb)) ht)

theorem folded_path (bs : List Nat) (x : Nat) (ho : x % 2 = 1) (hp : ∀ b ∈ bs , 1 ≤ b)
    (h : (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 =
      ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x) :
    OddPath (bs ++ [1]) x x := by
  apply from_natural _ x x ho
  · intro b hb
    simp at hb
    rcases hb with hb | rfl
    · exact hp b hb
    · decide
  · apply natural_fold (bs ++ [1]) x
    simpa only [List.sum_append , List.sum_cons , List.sum_nil , List.length_append , List.length_cons , List.length_nil , Nat.add_zero , Nat.zero_add] using h

end FoldCore

namespace CompactCycleBand

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def fixedStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3 * n + 1) / 2

private def slope (p y : ℕ) : ℕ := if y % 2 = 0 then p else 3 * p

theorem shift (p q y : ℕ) : T (y + p * (2 * q)) = T y + slope p y * q := by
  have he : (y + p * (2 * q)) % 2 = y % 2 := by
    rw [show y + p * (2 * q) = y + 2 * (p * q) by ring]
    omega
  rw [T , he , T , slope]
  split_ifs with h
  · rw [show y + p * (2 * q) = y + 2 * (p * q) by ring]
    omega
  · rw [show 3 * (y + p * (2 * q)) + 1 = (3 * y + 1) + 2 * (3 * p * q) by ring]
    omega

private def drop (b : ℕ) : ℕ → ℕ → Bool
  | 0 , _ => false
  | t + 1 , y => if y < b then true else drop b t (T y)

theorem drop_sound (b t y : ℕ) (h : drop b t y = true) : ∃ j , T^[j] y < b := by
  induction t generalizing y with
  | zero => simp [drop] at h
  | succ t ih =>
    simp only [drop] at h
    split at h
    · exact ⟨0 , by simpa using (show y < b by assumption)⟩
    · obtain ⟨j , hj⟩ := ih (T y) h
      exact ⟨j + 1 , by rwa [Function.iterate_succ_apply]⟩

private def terminal (hi b d p y : ℕ) : Option Bool :=
  if hi ≤ b then some true else
  if y < b ∧ p ≤ d then some true else
  if hi ≤ b + d then some (drop b 256 y) else none

private def check (hi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 , b , d , p , y => (terminal hi b d p y).getD false
  | f + 1 , b , d , p , y => match terminal hi b d p y with
    | some v => v
    | none => check hi f b (2 * d) (slope p y) (T y) &&
         check hi f (b + d) (2 * d) (slope p (y + p)) (T (y + p))

theorem terminal_sound {hi b d p y : ℕ} (hd : 0 < d)
    (h : terminal hi b d p y = some true) (q : ℕ) (hq : b + d * q < hi) :
    ∃ j , T^[j] (y + p * q) < b + d * q := by
  unfold terminal at h
  split at h
  · omega
  · split at h
    · rename_i ht
      refine ⟨0 , ?_⟩
      simp only [Function.iterate_zero_apply]
      have hpq := Nat.mul_le_mul_right q ht.2
      omega
    · split at h
      · rename_i hbd
        have h0 : q = 0 := by
          by_contra! hn
          have hh := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hn)
          omega
        subst q
        have hh : drop b 256 y = true := Option.some.inj h
        obtain ⟨j , hj⟩ := drop_sound b 256 y hh
        exact ⟨j , by simpa using hj⟩
      · simp at h

theorem check_sound (hi f b d p y : ℕ) (hd : 0 < d)
    (h : check hi f b d p y = true) : ∀ q , b + d * q < hi →
    ∃ j , T^[j] (y + p * q) < b + d * q := by
  induction f generalizing b d p y with
  | zero =>
    intro q hq
    cases ht : terminal hi b d p y with
    | none => simp [check , ht] at h
    | some v =>
      have hv : v = true := by simpa [check , ht] using h
      exact terminal_sound hd (by rwa [hv] at ht) q hq
  | succ f ih =>
    intro q hq
    cases ht : terminal hi b d p y with
    | some v =>
      have hv : v = true := by simpa [check , ht] using h
      exact terminal_sound hd (by rwa [hv] at ht) q hq
    | none =>
      rw [check , ht , Bool.and_eq_true] at h
      by_cases he : q % 2 = 0
      · have heq : q = 2 * (q / 2) := by omega
        have hb : b + (2 * d) * (q / 2) = b + d * q := by
          rw [show (2 * d) * (q / 2) = d * (2 * (q / 2)) by ring , ← heq]
        obtain ⟨j , hj⟩ := ih b (2 * d) (slope p y) (T y) (by omega) h.1 (q / 2) (by rwa [hb])
        refine ⟨j + 1 , ?_⟩
        rw [Function.iterate_succ_apply , heq , shift]
        simpa only [← hb , ← heq] using hj
      · have heq : q = 2 * (q / 2) + 1 := by omega
        have hb : b + d + (2 * d) * (q / 2) = b + d * q := by
          rw [show b + d + (2 * d) * (q / 2) = b + d * (2 * (q / 2) + 1) by ring , ← heq]
        obtain ⟨j , hj⟩ := ih (b + d) (2 * d) (slope p (y + p)) (T (y + p)) (by omega) h.2 (q / 2) (by rwa [hb])
        refine ⟨j + 1 , ?_⟩
        have harg : y + p * q = y + p + p * (2 * (q / 2)) := by
          calc
            y + p * q = y + p * (2 * (q / 2) + 1) := congrArg (fun z => y + p * z) heq
            _ = _ := by ring
        rw [Function.iterate_succ_apply , harg , shift , ← hb]
        exact hj

theorem transfer (n t : ℕ) : fixedStep^[t] n = T^[t] n ∨ ∃ j ≤ t , fixedStep^[j] n = 1 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rcases ih with he | ⟨j , hj , he⟩
    · by_cases h1 : fixedStep^[t] n = 1
      · exact Or.inr ⟨t , by omega , h1⟩
      · left
        rw [Function.iterate_succ_apply' , Function.iterate_succ_apply' , ← he]
        simp [fixedStep , T , h1]
    · exact Or.inr ⟨j , by omega , he⟩

theorem block_descent (lo hi : ℕ) (h : check hi 20 lo 1 1 lo = true) (n : ℕ)
    (hl : lo ≤ n) (hh : n < hi) (hn : 1 < n) : ∃ j , fixedStep^[j] n < n := by
  obtain ⟨t , ht⟩ := check_sound hi 20 lo 1 1 lo (by decide) h (n - lo) (by simp ; omega)
  have hEq : lo + 1 * (n - lo) = n := by simp ; omega
  rw [hEq] at ht
  rcases transfer n t with he | ⟨j , _ , he⟩
  · exact ⟨t , by rwa [he]⟩
  · exact ⟨j , he.trans_lt hn⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c1 : check 262144 20 131072 1 1 131072 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c2 : check 393216 20 262144 1 1 262144 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c3 : check 524288 20 393216 1 1 393216 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c4 : check 655360 20 524288 1 1 524288 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c5 : check 786432 20 655360 1 1 655360 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c6 : check 917504 20 786432 1 1 786432 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c7 : check 1048576 20 917504 1 1 917504 = true := by decide +kernel

theorem band : ∀ n : ℕ , 131072 ≤ n → n < 1048576 → ∃ j , fixedStep^[j] n < n := by
  intro n hlo hhi
  by_cases h1 : n < 262144
  · exact block_descent _ _ c1 n hlo h1 (by omega)
  by_cases h2 : n < 393216
  · exact block_descent _ _ c2 n (by omega) h2 (by omega)
  by_cases h3 : n < 524288
  · exact block_descent _ _ c3 n (by omega) h3 (by omega)
  by_cases h4 : n < 655360
  · exact block_descent _ _ c4 n (by omega) h4 (by omega)
  by_cases h5 : n < 786432
  · exact block_descent _ _ c5 n (by omega) h5 (by omega)
  by_cases h6 : n < 917504
  · exact block_descent _ _ c6 n (by omega) h6 (by omega)
  exact block_descent _ _ c7 n (by omega) hhi (by omega)

end CompactCycleBand

private def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iter f n (f x)

private def fixedStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2

theorem iter_add (f : Nat → Nat) (n m x : Nat) :
    iter f (n+m) x = iter f m (iter f n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih => rw [Nat.succ_add]; simp [iter,ih]

theorem iter_eq (f : Nat → Nat) (n x : Nat) : iter f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem fixed_one (k : Nat) : iter fixedStep k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => change iter fixedStep k (fixedStep 1) = 1; exact ih

theorem fixed_double (y : Nat) : fixedStep (2*y) = y := by
  unfold fixedStep
  rw [if_pos (by omega : (2*y)%2=0)]
  omega

theorem half_iter (k y : Nat) : iter fixedStep k (2^k*y) = y := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have he : 2^(k+1)*y=2*(2^k*y) := by simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm]
    rw [he]
    change iter fixedStep k (fixedStep (2*(2^k*y)))=y
    rw [fixed_double]
    exact ih

theorem jump {a x y : Nat} (ha : 0<a) (hx : x%2=1) (hy : y%2=1)
    (he : 2^a*y=3*x+1) : iter fixedStep a x=y := by
  by_cases hx1 : x=1
  · subst x
    have hypos : 0<y := by omega
    have hab : a≤2 := by
      by_contra! h
      have hp : 2^3≤(2:Nat)^a := Nat.pow_le_pow_right (by decide) h
      have hp' := Nat.mul_le_mul_right y hp
      omega
    have hy1 : y=1 := by
      interval_cases a <;> norm_num at he <;> omega
    rw [hy1]
    exact fixed_one a
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    have hpow : 2*(2^k*y)=3*x+1 := by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using he
    have hstep : fixedStep x=2^k*y := by
      unfold fixedStep
      rw [if_neg (by omega : ¬x%2=0),if_neg hx1,←hpow]
      omega
    change iter fixedStep k (fixedStep x)=y
    rw [hstep]
    exact half_iter k y

theorem path_raw {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) :
    iter fixedStep es.sum x=z := by
  induction h with
  | nil x hx => rfl
  | cons a es x y z ha hx he tail ih =>
    have hj := jump ha hx (FoldCore.start_odd tail) he
    change iter fixedStep (a+es.sum) x=z
    rw [iter_add,hj]
    exact ih

theorem repeat_return {x p : Nat} (hp : iter fixedStep p x=x) (d : Nat) :
    iter fixedStep (p*d) x=x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.mul_succ,iter_add,ih,hp]

theorem never_one {s x : Nat} (hs : 0<s) (hx : 1<x) (hc : iter fixedStep s x=x) :
    ∀ j, iter fixedStep j x≠1 := by
  intro j hj
  have hr := repeat_return hc (j+1)
  have hbig : j ≤ s * (j+1) := by
    have h := Nat.mul_le_mul_right (j+1) (show 1 ≤ s by omega)
    omega
  have hdec : s*(j+1)=j+(s*(j+1)-j) := by omega
  rw [hdec,iter_add,hj,fixed_one] at hr
  omega

theorem no_one_back {y x lag : Nat} (h : iter fixedStep lag y=x)
    (hs : ∀ j, iter fixedStep j x≠1) : ∀ j, iter fixedStep j y≠1 := by
  intro j hj
  apply hs j
  calc
    _ = iter fixedStep j (iter fixedStep lag y) := by rw [h]
    _ = iter fixedStep (lag+j) y := (iter_add _ _ _ _).symm
    _ = iter fixedStep (j+lag) y := by rw [Nat.add_comm lag j]
    _ = iter fixedStep lag (iter fixedStep j y) := iter_add _ _ _ _
    _ = 1 := by rw [hj,fixed_one]

theorem fixed_pos (n : Nat) (hn : 0<n) : 0<fixedStep n := by
  unfold fixedStep
  split <;> rename_i h
  · omega
  · split <;> omega

theorem iter_pos (j n : Nat) (hn : 0<n) : 0 < iter fixedStep j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (fixedStep n) (fixed_pos n hn)

theorem cut : ∀ n, 0<n → n<1048576 → ∃ j, iter fixedStep j n=1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hhi
    by_cases hlo : n<131072
    · obtain ⟨j,hj⟩ := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.low n hn hlo
      exact ⟨j,by rw [iter_eq]; exact hj⟩
    · obtain ⟨j,hj⟩ := CompactCycleBand.band n (by omega) hhi
      have hj' : iter fixedStep j n<n := by rw [iter_eq];exact hj
      obtain ⟨k,hk⟩ := ih _ hj' (iter_pos j n hn) (hj'.trans hhi)
      exact ⟨j+k,by rwa [iter_add]⟩

theorem path_floor {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z)
    (hs : ∀ j,iter fixedStep j z≠1) : 1048576≤x := by
  have hsx := no_one_back (path_raw h) hs
  by_contra! hx
  obtain ⟨j,hj⟩ := cut x (by have := FoldCore.start_odd h; omega) hx
  exact hsx j hj

private def m : Nat := 1048576
private def c : Nat := 18*m+5
private def d : Nat := 6*m
private def low (x : Nat) : Prop := 3*x+1<4*m
private def w (x : Nat) : Nat := if 3*x+1<4*m then c else c+1
private def V (x : Nat) : Nat := (3*x+1)*w x

theorem V_pos (x : Nat) : 0<V x := by
  unfold V w c m
  split <;> positivity

theorem low_forces_one {a x y : Nat} (ha : 0<a) (hy : m≤y) (hxlow : low x)
    (he : 2^a*y=3*x+1) : a=1 := by
  by_contra hne
  have h2 : 2≤a := by omega
  have hpow : (4:Nat)≤2^a := by
    change (2:Nat)^2≤2^a
    exact Nat.pow_le_pow_right (by decide : 0<2) h2
  have hh := Nat.mul_le_mul_right y hpow
  unfold low at hxlow
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem weighted_local {a x y : Nat} (ha : 0<a) (hx : m≤x) (hy : m≤y)
    (he : 2^a*y=3*x+1) : d * 2^a * V y≤c*V x := by
  have hypos : 0<y := by unfold m at hy; omega
  apply Nat.le_of_mul_le_mul_right _ hypos
  unfold V
  have hm : d*(3*y+1)*w y≤c*y*w x := by
    by_cases hylo : 3*y+1<4*m
    · by_cases hxlo : 3*x+1<4*m
      · have ha1 := low_forces_one ha hy hxlo he
        have h2 : 2*y=3*x+1 := by simpa [ha1] using he
        unfold m at hx hylo
        omega
      · simp only [w, if_pos hylo, if_neg hxlo]
        have hbase : d*(3*y+1)≤(c+1)*y := by
          norm_num [d,c,m] at hy ⊢
          omega
        calc
          _ ≤ ((c+1)*y)*c := Nat.mul_le_mul_right c hbase
          _ = _ := by ring
    · by_cases hxlo : 3*x+1<4*m
      · simp only [w, if_neg hylo, if_pos hxlo]
        have ha1 := low_forces_one ha hy hxlo he
        have h2 : 2*y=3*x+1 := by simpa [ha1] using he
        have hlarge : 3*m+1≤2*y := by omega
        norm_num [d,c,m] at hlarge ⊢
        nlinarith only [hlarge]
      · simp only [w, if_neg hylo, if_neg hxlo]
        have hbase : d*(3*y+1)≤c*y := by
          have hh : 4*m≤3*y+1 := by omega
          norm_num [d,c,m] at hh ⊢
          omega
        calc
          _ ≤ (c*y)*(c+1) := Nat.mul_le_mul_right _ hbase
          _ = _ := rfl
  calc
    d*2^a*((3*y+1)*w y)*y = (2^a*y)*(d*(3*y+1)*w y) := by ring
    _ ≤ (2^a*y)*(c*y*w x) := Nat.mul_le_mul_left _ hm
    _ = c*((3*x+1)*w x)*y := by rw [he];ring

theorem path_bound {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z)
    (hs : ∀ j,iter fixedStep j z≠1) :
    d^es.length * 2^es.sum * V z≤c^es.length*V x := by
  induction h with
  | nil x hx => simp
  | cons a es x y z ha hx he tail ih =>
    have hx' : m≤x := path_floor (.cons a es x y z ha hx he tail) hs
    have hy' : m≤y := path_floor tail hs
    have hloc := weighted_local ha hx' hy' he
    have ht := Nat.mul_le_mul_left (d*2^a) (ih hs)
    have hh := Nat.mul_le_mul_left (c^es.length) hloc
    simp only [List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (d*2^a)*(d^es.length*2^es.sum*V z) := by ring
      _ ≤ (d*2^a)*(c^es.length*V y) := ht
      _ = c^es.length*(d*2^a*V y) := by ring
      _ ≤ c^es.length*(c*V x) := hh
      _ = _ := by ring

/-- A finite geometric majorant: linear residual times a binomial power.
This avoids evaluating a huge rational power in the kernel. -/
theorem binomial_envelope (b a n : Nat) (h : n*a≤b) :
    (b+a)^n*(b-n*a)≤b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : n*a+a≤b := by simpa only [Nat.succ_mul] using h
    have hn : n*a≤b := by omega
    have hi := ih hn
    have hbase : (b+a)*(b-(n+1)*a)≤b*(b-n*a) := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
      have h1 : b-(n+1)*a=r := by omega
      have hr' : b=n*a+a+r := by simpa only [Nat.succ_mul] using hr
      have h2 : b-n*a=a+r := by omega
      have hrb : r≤b := by omega
      rw [h1,h2]
      calc
        (b+a)*r = b*r+a*r := by ring
        _ ≤ b*r+a*b := Nat.add_le_add_left (Nat.mul_le_mul_left a hrb) _
        _ = b*(a+r) := by ring
    rw [pow_succ]
    calc
      (b+a)^n*(b+a)*(b-(n+1)*a) =
          (b+a)^n*((b+a)*(b-(n+1)*a)) := by ring
      _ ≤ (b+a)^n*(b*(b-n*a)) := Nat.mul_le_mul_left _ hbase
      _ = b*((b+a)^n*(b-n*a)) := by ring
      _ ≤ b*b^(n+1) := Nat.mul_le_mul_left _ hi
      _ = b^(n+1+1) := (pow_succ' b (n+1)).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem boundary_ratio :
    (3:Nat)^12529*(3*d) < 2^19858*(3*d-12529*5) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem base_boundary : c^12529 < (2:Nat)^19858*d^12529 := by
  have hb : 12529*5≤3*d := by unfold d m;omega
  have he := binomial_envelope (3*d) 5 12529 hb
  have hc : 3*d+5=c := by unfold d c m;omega
  rw [hc] at he
  have h := Nat.mul_lt_mul_of_pos_right boundary_ratio (show 0<d^12529 by unfold d m; positivity)
  have h' : (3*d)^12530 < ((2:Nat)^19858*d^12529)*(3*d-12529*5) := by
    calc
      (3*d)^12530 = (3*d)^12529*(3*d) := pow_succ (3*d) 12529
      _ = ((3:Nat)^12529*(3*d))*d^12529 := by rw [mul_pow];ac_rfl
      _ < ((2:Nat)^19858*(3*d-12529*5))*d^12529 := h
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right (he.trans_lt h')

theorem cone (u v : Nat) (hv : 0<v) (hr : 4*u≤5*v) :
    ¬ d^(665*u+2301*v)*2^(1054*u+3647*v) ≤ c^(665*u+2301*v) := by
  intro h
  let p := 665*u+2301*v
  let A := 1054*u+3647*v
  have hp : 0<p := by dsimp [p];omega
  have hslope : 19858*p≤12529*A := by dsimp [p,A];omega
  have hb : (c^12529)^p < ((2:Nat)^19858*d^12529)^p :=
    pow_lt_pow_left₀ base_boundary (Nat.zero_le _) hp.ne'
  have hpower : (d^p*2^A)^12529≤(c^p)^12529 := Nat.pow_le_pow_left h 12529
  have hmono : (2:Nat)^(19858*p)≤2^(12529*A) := Nat.pow_le_pow_right (by decide : 0<2) hslope
  have hbad : (c^12529)^p < (c^12529)^p := by
    calc
      _ < ((2:Nat)^19858*d^12529)^p := hb
      _ = 2^(19858*p)*d^(12529*p) := by rw [mul_pow,pow_mul,pow_mul]
      _ ≤ 2^(12529*A)*d^(12529*p) := Nat.mul_le_mul_right _ hmono
      _ = (d^p*2^A)^12529 := by
        rw [mul_pow,←pow_mul d p 12529,←pow_mul (2:Nat) A 12529]
        rw [Nat.mul_comm p 12529,Nat.mul_comm A 12529]
        ac_rfl
      _ ≤ (c^p)^12529 := hpower
      _ = _ := by rw [←pow_mul c p 12529,←pow_mul c 12529 p,Nat.mul_comm p]
  exact (lt_irrefl _ hbad)

theorem lowCone : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro u v hu hv huv hr bs hl hs hb x hx ho eqn
  have hp := FoldCore.folded_path bs x ho hb eqn
  have hsum : 0<(bs++[1]).sum := by simp
  have hsafe := never_one hsum (by omega : 1<x) (path_raw hp)
  have hbound := path_bound hp hsafe
  have hmain := Nat.le_of_mul_le_mul_right hbound (V_pos x)
  apply cone u v hv hr
  simpa only [List.length_append,List.length_cons,List.length_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,hl,hs] using hmain

end R321LowCone

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  exact R321LowCone.lowCone
