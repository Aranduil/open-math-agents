import OMAStatements.S_oeis_a246810_c2

-- Reduction of oeis-a246810-c2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A246810
-- Source: https://arxiv.org/abs/1002.0442 (Dusart, Theorem 6.9, (6.7))

/-!
# Two adjacent blocks suffice for every positive prime-window count

The two inputs are an explicit, published bound for the prime-counting
function and a table of 23 checks with integer powers. The key feature is
that moving the lower endpoint by one prime can lose at most one prime
when the upper endpoint increases. Spacing estimates with strides n and
n+1 force a crossing. There is no hypothesis on individual prime gaps.
-/

namespace OMA.R_oeis_a246810_c2_R2
open Real Set OMA.S_oeis_a246810_c2

lemma primePr (m : ℕ) : Nat.Prime (pr m) := Nat.prime_nth_prime _

lemma strict {m k : ℕ} (hm : 0 < m) (h : m < k) : pr m < pr k :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (show m-1 < k-1 by omega)

lemma countPr {m : ℕ} (hm : 0 < m) : Nat.primeCounting (pr m) = m := by
  unfold pr Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ,if_pos (Nat.prime_nth_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma cut {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    (pr m : ℝ) ≤ x ↔ m ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [← Nat.le_floor_iff hx]
  constructor
  · intro h
    exact (countPr hm).symm.le.trans (Nat.monotone_primeCounting h)
  · intro h
    by_contra! w
    have l : ⌊x⌋₊ + 1 ≤ Nat.nth Nat.Prime (m-1) := w
    have v := Nat.monotone_primeCounting' l
    rw [Nat.primeCounting'_nth_eq] at v
    change Nat.primeCounting ⌊x⌋₊ ≤ m-1 at v
    omega

lemma bracket {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (lo : (pr (m+n) : ℝ) < (pr m : ℝ) ^ (1+1/(m:ℝ)))
    (hi : (pr m : ℝ) ^ (1+1/(m:ℝ)) ≤ (pr (m+n+1) : ℝ)) : np m = n := by
  have s : {p : ℕ | p.Prime ∧ pr m < p ∧ (p : ℝ) < (pr m : ℝ) ^ (1+1/(m:ℝ))} =
      pr '' Ioc m (m+n) := by
    ext p
    constructor
    · rintro ⟨pp,lp,up⟩
      have endp : p < pr (m+n+1) := by exact_mod_cast (up.trans_le hi)
      let i := Nat.count Nat.Prime p + 1
      have w : pr i = p := by simp [pr,i,Nat.nth_count pp]
      refine ⟨i,⟨?_,?_⟩,w⟩
      · by_contra! h
        have z : pr i ≤ pr m :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)
        omega
      · by_contra! h
        have z : pr (m+n+1) ≤ pr i :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
            (Nat.sub_le_sub_right (show m+n+1 ≤ i by omega) 1)
        omega
    · rintro ⟨i,⟨li,ui⟩,rfl⟩
      have w : pr i ≤ pr (m+n) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right ui 1)
      exact ⟨primePr _,strict hm li, lt_of_le_of_lt (by exact_mod_cast w) lo⟩
  have inj : InjOn pr (Ioc m (m+n)) := by
    rintro i ⟨li,_⟩ j ⟨lj,_⟩ h
    rcases lt_trichotomy i j with l|l|l
    · exact ((strict (by omega) l).ne h).elim
    · exact l
    · exact ((strict (by omega) l).ne h.symm).elim
  unfold np
  rw [s,inj.ncard_image,ncard_Ioc_nat]
  omega

lemma small {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (lo : pr (m+n)^m < pr m^(m+1))
    (hi : pr m^(m+1) ≤ pr (m+n+1)^m) : np m = n := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : ((pr m:ℝ)^(1+1/(m:ℝ)))^m = (pr m:ℝ)^(m+1) := by
    rw [← Real.rpow_mul_natCast (by positivity),show (1+1/(m:ℝ))*m = ((m+1:ℕ):ℝ) by
      push_cast; field_simp,Real.rpow_natCast]
  apply bracket hm hn
  · apply lt_of_pow_lt_pow_left₀ m (by positivity)
    rw [e]
    exact_mod_cast lo
  · apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity)
    rw [e]
    exact_mod_cast hi

lemma high {a b n : ℕ} {E : ℕ → ℝ} {A X H : ℝ}
    (hn : 1 ≤ n) (hp : 0 < H) (hA : A < (pr (a+1):ℝ))
    (hX : ∀ m, 1 ≤ m → m ≤ b → (pr m:ℝ) ≤ X)
    (ab : a < b)
    (room : (n:ℝ)*(X-A) < ((b:ℝ)-a-n)*H)
    (hlen : ∀ m, a < m → m ≤ b → (pr m:ℝ)+H ≤ E m) :
    ∃ m, a < m ∧ m ≤ b ∧ (pr (m+n):ℝ) < E m := by
  by_contra! no
  have reach (j : ℕ) (h : a+1+n*j ≤ b) :
      A+j*H < (pr (a+1+n*j):ℝ) := by
    induction j with
    | zero => simpa using hA
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
      have l : a < a+1+n*j := by omega
      have u : a+1+n*j ≤ b := by omega
      have s := (hlen _ l u).trans (no _ l u)
      push_cast
      linarith only [s,ih u]
  let j := (b-a-1)/n
  have w : a+1+n*j ≤ b := by
    have := Nat.div_mul_le_self (b-a-1) n
    rw [Nat.mul_comm] at this
    dsimp [j]
    omega
  have stop : b ≤ a+n+n*j := by
    have := Nat.lt_mul_div_succ (b-a-1) (show 0 < n from hn)
    rw [Nat.mul_succ] at this
    dsimp [j]
    omega
  have v := (reach j w).trans_le (hX _ (by omega) w)
  have bnd : (b:ℝ) ≤ a+n+(n:ℝ)*j := by exact_mod_cast stop
  have t := mul_le_mul_of_nonneg_right bnd hp.le
  have q := mul_lt_mul_of_pos_left v (show (0:ℝ)<n by exact_mod_cast hn)
  linarith only [q,t,room]

lemma low {b c n : ℕ} {E : ℕ → ℝ} {X C K : ℝ}
    (hp : 0 < K) (hX : (pr b:ℝ) ≤ X)
    (hC : ∀ m, c < m → C < (pr m:ℝ)) (bc : b ≤ c)
    (room : ((c:ℝ)-b+n+1)*K < ((n:ℝ)+1)*(C-X))
    (hlen : ∀ m, b ≤ m → m ≤ c → E m ≤ (pr m:ℝ)+K) :
    ∃ m, b ≤ m ∧ m ≤ c ∧ E m ≤ (pr (m+n+1):ℝ) := by
  by_contra! no
  have reach (j : ℕ) (h : b+(n+1)*j ≤ c) :
      (pr (b+(n+1)*j):ℝ) ≤ X+j*K := by
    induction j with
    | zero => simpa using hX
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
      have l : b ≤ b+(n+1)*j := by omega
      have u : b+(n+1)*j ≤ c := by omega
      have s := (no _ l u).trans_le (hlen _ l u)
      rw [← Nat.add_assoc]
      push_cast
      linarith only [s,ih u]
  let j := (c-b)/(n+1)
  have w : b+(n+1)*j ≤ c := by
    have := Nat.div_mul_le_self (c-b) (n+1)
    rw [Nat.mul_comm] at this
    dsimp [j]
    omega
  have stop : c < b+(n+1)*j+n+1 := by
    have := Nat.lt_mul_div_succ (c-b) (show 0 < n+1 by omega)
    rw [Nat.mul_succ] at this
    dsimp [j]
    omega
  have l : b ≤ b+(n+1)*j := by omega
  have v := (hC _ stop).trans ((no _ l w).trans_le (hlen _ l w))
  have s := reach j w
  have bnd : (b:ℝ)+((n:ℝ)+1)*j ≤ c := by exact_mod_cast w
  have t := mul_le_mul_of_nonneg_right bnd hp.le
  have q := mul_lt_mul_of_pos_left (show C < X+j*K+K by linarith only [s,v])
    (show (0:ℝ)<(n:ℝ)+1 by positivity)
  linarith only [t,q,room]

lemma descend {a b n : ℕ} {E : ℕ → ℝ}
    (ha : 1 ≤ a) (hn : 1 ≤ n) (ab : a ≤ b)
    (ep : ∀ m, E m = (pr m:ℝ)^(1+1/(m:ℝ)))
    (inc : ∀ i, a ≤ i → i < b → E i ≤ E (i+1))
    (hi : (pr (a+n):ℝ) < E a)
    (lo : E b ≤ (pr (b+n+1):ℝ)) :
    ∃ m, 1 ≤ m ∧ np m = n := by
  classical
  have ex : ∃ m : ℕ, a ≤ m ∧ E m ≤ (pr (m+n+1):ℝ) := ⟨b,ab,lo⟩
  let i := Nat.find ex
  obtain ⟨li,ui⟩ := Nat.find_spec ex
  have top : i ≤ b := Nat.find_min' ex ⟨ab,lo⟩
  have left : (pr (i+n):ℝ) < E i := by
    by_cases h : i=a
    · rwa [h]
    have l : a ≤ i-1 := by dsimp [i] at *;omega
    have t : E (i-1) ≤ E i := by simpa only [Nat.sub_add_cancel (show 1 ≤ i from ha.trans li)] using inc _ l (by omega)
    apply lt_of_lt_of_le _ t
    by_contra! bad
    exact Nat.find_min ex (m:=i-1) (by dsimp [i] at *;omega)
      ⟨l,by rw [show i-1+n+1=i+n by omega];exact bad⟩
  refine ⟨i,ha.trans li,bracket (ha.trans li) hn ?_ ?_⟩
  · rwa [← ep]
  · rw [← ep]
    exact ui

lemma expLarge {t : ℝ} (h : 25 ≤ t) :
    3000000000 ≤ exp t ∧ 1000*t^4 ≤ exp t := by
  have e : 100 ≤ exp 5 := by
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 5
    rw [← exp_nat_mul] at a
    norm_num at a
    linarith
  constructor
  · have a := pow_le_pow_left₀ (by norm_num) e 5
    rw [← exp_nat_mul] at a
    norm_num at a
    exact le_trans (by norm_num) (a.trans (exp_monotone h))
  · have l : 6*t ≤ exp (t/4) := by
      rw [show t/4 = 5+(t/4-5) by ring,exp_add]
      have u := add_one_le_exp (t/4-5)
      have v := mul_le_mul e u (by linarith) (by positivity)
      linarith
    have a := pow_le_pow_left₀ (by linarith) l 4
    rw [← exp_nat_mul,show ((4:ℕ):ℝ)*(t/4)=t by push_cast;ring] at a
    linarith only [a,show 0 ≤ t^4 by positivity]

lemma logs {L x : ℝ} (hL : 25.5 ≤ L) (l : 0.9*exp L ≤ x) (u : x ≤ 1.1*exp L) :
    0 < x ∧ 25 ≤ log x ∧ L-0.12 ≤ log x ∧ log x ≤ L+0.1 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) l
  have a := log_le_log (by positivity) l
  have b := log_le_log hx u
  rw [log_mul (by norm_num) (by positivity),log_exp] at a b
  have c := log_le_sub_one_of_pos (by norm_num : 0 < (0.9:ℝ)⁻¹)
  rw [log_inv] at c
  have d := log_le_sub_one_of_pos (by norm_num : 0 < (1.1:ℝ))
  exact ⟨hx,by linarith,by linarith,by linarith⟩

lemma slopeF {x : ℝ} (hx : 0 < x) (ht : 25 ≤ log x) :
    HasDerivAt (fun y => y*(1/log y + 1/(log y)^2 + 2/(log y)^3))
      (1/log x - 6/(log x)^4) x := by
  have t : 0 < log x := by linarith
  have g := hasDerivAt_log hx.ne'
  have a := (hasDerivAt_const x (1:ℝ)).div g t.ne'
  have b := (hasDerivAt_const x (1:ℝ)).div (g.pow 2) (show log x ^ 2 ≠ 0 by positivity)
  have c := (hasDerivAt_const x (2:ℝ)).div (g.pow 3) (show log x ^ 3 ≠ 0 by positivity)
  convert! (hasDerivAt_id' x).mul ((a.add b).add c) using 1

  · norm_num [Pi.div_apply,Pi.pow_apply,Pi.add_apply]
    field_simp
    ring

lemma slopes {L a b : ℝ} (hL : 25.5 ≤ L) (l : 0.9*exp L ≤ a) (u : b ≤ 1.1*exp L)
    (h : a < b) :
    ∃ t : ℝ, log a ≤ t ∧ t ≤ log b ∧
      b*(1/log b + 1/(log b)^2 + 2/(log b)^3) -
      a*(1/log a + 1/(log a)^2 + 2/(log a)^3) =
      (b-a)*(1/t-6/t^4) := by
  have d (x : ℝ) (hx : x ∈ Icc a b) := logs hL (l.trans hx.1) (hx.2.trans u)
  obtain ⟨x,hx,s⟩ := exists_hasDerivAt_eq_slope
    (fun y => y*(1/log y + 1/(log y)^2 + 2/(log y)^3))
    (fun y => 1/log y-6/(log y)^4) h
    (fun y hy => (slopeF (d y hy).1 (d y hy).2.1).continuousAt.continuousWithinAt)
    (fun y hy => slopeF (d y (Ioo_subset_Icc_self hy)).1 (d y (Ioo_subset_Icc_self hy)).2.1)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) l
  exact ⟨log x, log_le_log ha hx.1.le, log_le_log (ha.trans hx.1) hx.2.le,
    by rw [mul_comm (b-a)]; exact ((eq_div_iff (by linarith : b-a ≠ 0)).mp s).symm⟩

lemma inverseCube {L t : ℝ} (hL : 25.5 ≤ L) (h : L-0.12 ≤ t) :
    1/t^3 ≤ 1.1/L^3 := by
  have lt : 0 < t := by linarith
  have ll : 0 < L := by linarith
  have w := pow_le_pow_left₀ ll.le (show L ≤ 1.01*t by linarith) 3
  field_simp
  linarith only [w,show 0 < t^3 by positivity]

lemma leftSlope {L t : ℝ} (hL : 25.5 ≤ L) (l : L-0.12 ≤ t) (u : t ≤ L) :
    1/L - 0.3/L^3 ≤ 1/t-6/t^4 := by
  have ht : 25 ≤ t := by linarith
  have pt : 0 < t := by linarith
  have pl : 0 < L := by linarith
  have gap : 6/t^4 ≤ 0.25*(1/t^3) := by field_simp;linarith
  have a := inverseCube hL l
  have b := one_div_le_one_div_of_le pt u
  have e : 0.25*(1.1/L^3) ≤ 0.3/L^3 := by field_simp;norm_num
  linarith

section
variable (P : ℝ → ℝ)
  (hP : ∀ x, (3000000000:ℝ) ≤ x →
    x*(1/log x + 1/(log x)^2 + 2/(log x)^3) ≤ P x ∧
    P x ≤ x*(1/log x + 1/(log x)^2 + 2/(log x)^3) + 0.334*x/(log x)^3)
include hP

lemma blocks {L : ℝ} (hL : 25.5 ≤ L) :
    exp L/10*(1/L - 4/L^3) ≤ P (exp L) - P (0.9*exp L) ∧
    P (1.1*exp L) - P (exp L) ≤ exp L/10*(1/L + 4/L^3) := by
  have l : 0 < L := by linarith
  have x := exp_pos L
  have la : 0.9*exp L < exp L := by linarith
  have ru : exp L < 1.1*exp L := by linarith
  obtain ⟨ap,at25,al,_⟩ := logs hL le_rfl (la.trans ru).le
  have big : 3000000000 ≤ 0.9*exp L := by
    simpa only [exp_log ap] using (expLarge at25).1
  obtain ⟨ml,_⟩ := hP _ (big.trans la.le)
  have left := (hP _ big).2
  have right := (hP _ (big.trans (la.trans ru).le)).2
  constructor
  · obtain ⟨t,lt,ut,w⟩ := slopes hL le_rfl ru.le la
    rw [log_exp] at ut
    have s := mul_le_mul_of_nonneg_left (leftSlope hL (al.trans lt) ut) x.le
    have a := mul_le_mul_of_nonneg_left (inverseCube hL al) x.le
    have g : 0 < exp L/L^3 := by positivity
    simp only [div_eq_mul_inv] at *
    linarith only [a,s,w,left,ml,g]
  · obtain ⟨t,lt,ut,w⟩ := slopes hL la.le le_rfl ru
    rw [log_exp] at lt
    have z : 0 ≤ 6/t^4 := by positivity
    have s := mul_le_mul_of_nonneg_left
      (show 1/t-6/t^4 ≤ 1/L by linarith [one_div_le_one_div_of_le l lt]) x.le
    have zc := log_le_log x ru.le
    rw [log_exp] at zc
    have a := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ l.le zc 3)) x.le
    have g : 0 < exp L/L^3 := by positivity
    simp only [div_eq_mul_inv] at *
    linarith only [a,s,w,right,ml,g]

end

lemma densityMargin {L : ℝ} (h : 25.5 ≤ L) :
    L-1.5+0.01 < (1/L-4/L^3)*(L^2-1.24*L-2) ∧
    (1/L+4/L^3)*(L^2-0.8*L) < L-0.5-0.01 := by
  have p : 0 < L := by linarith
  constructor
  · calc
      _ < L-1.24-6/L := by field_simp;linarith
      _ ≤ _ := by field_simp;linarith
  · calc
      _ ≤ L-0.8+4/L := by field_simp;linarith
      _ < _ := by field_simp;linarith

lemma margins {L n a b c : ℝ} (h : 25.5 ≤ L) (e : L = n+1.5)
    (lower : exp L/10*(1/L-4/L^3) ≤ b-a)
    (upper : c-b ≤ exp L/10*(1/L+4/L^3)) :
    n*(exp L-0.9*exp L) < (b-a-n)*(L^2-1.24*L-2) ∧
    (c-b+n+1)*(L^2-0.8*L) < (n+1)*(1.1*exp L-exp L) := by
  have l : 0 < L := by linarith
  have lo : 0 < L^2-1.24*L-2 := by nlinarith
  have hi : 0 < L^2-0.8*L := by nlinarith
  have bound := (expLarge (by linarith : 25 ≤ L)).2
  have p : L^3 ≤ L^4 := by nlinarith only [mul_nonneg (show 0 ≤ L-1 by linarith) (show 0 ≤ L^3 by positivity)]
  have r : (n+1)*L^2 ≤ exp L/10*0.01 := by
    have k := mul_le_mul_of_nonneg_right (show n+1 ≤ L by linarith) (sq_nonneg L)
    linarith only [p,k,bound]
  obtain ⟨u,v⟩ := densityMargin h
  have x := exp_pos L
  rw [show L-1.5+0.01 = n+0.01 by linarith] at u
  rw [show L-0.5-0.01 = n+1-0.01 by linarith] at v
  constructor
  · have l1 := mul_le_mul_of_nonneg_right lower lo.le
    have l2 := mul_lt_mul_of_pos_left u x
    have l3 : n*(L^2-1.24*L-2) ≤ (n+1)*L^2 := by
      exact mul_le_mul (by linarith) (by linarith) lo.le (by linarith)
    linarith only [l1,l2,l3,r]
  · have h1 := mul_le_mul_of_nonneg_right upper hi.le
    have h2 := mul_lt_mul_of_pos_left v x
    have h3 := mul_le_mul_of_nonneg_left (show L^2-0.8*L ≤ L^2 by linarith)
      (show 0 ≤ n+1 by linarith)
    linarith only [h1,h2,h3,r]

lemma initialLength {p m t : ℝ} (hp : 0 < p) (hm : 0 < m) (ht : 25 ≤ t)
    (lo : p*(1/t+1/t^2+2/t^3) ≤ m)
    (hi : m ≤ p*(1/t+1/t^2+2/t^3)+0.334*p/t^3) :
    t^2-t-2 ≤ p*(t/m) ∧ p*(t/m) ≤ t^2-t := by
  have tpos : 0 < t := by linarith
  have l : 0 ≤ t^2-t-2 := by nlinarith
  have u : 0 ≤ t^2-t := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hm,div_le_iff₀ hm]
  constructor
  · apply (mul_le_mul_of_nonneg_left hi l).trans
    field_simp
    nlinarith [mul_pos hp tpos,sq_nonneg t]
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo u)
    field_simp
    nlinarith

lemma smallError {t p u : ℝ} (ht : 25 ≤ t) (hp : 1000*t^4 ≤ p)
    (hu : 0 ≤ u) (le : p*u ≤ t^2-t) :
    p*(exp u-1) ≤ t^2-t+0.01 := by
  have tp : 0 < t := by linarith
  have pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have q : p*u ≤ t^2 := by linarith
  have r : t^2 ≤ t^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (sq_nonneg t)]
  have u1 : u ≤ 1 := by apply le_of_mul_le_mul_left _ pos;linarith
  have e := Real.norm_exp_sub_one_sub_id_le (x:=u) (by rwa [Real.norm_of_nonneg hu])
  rw [Real.norm_of_nonneg hu,Real.norm_eq_abs] at e
  have a := pow_le_pow_left₀ (by positivity) q 2
  have b : p*u^2 ≤ 0.01 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [a,hp,show 0 < t^4 by positivity]
  have c := mul_le_mul_of_nonneg_left (abs_le.mp e).2 pos.le
  linarith only [c,b,le]

lemma lengthBounds {p m L : ℝ} (hL : 25.5 ≤ L)
    (l : 0.9*exp L ≤ p) (u : p ≤ 1.1*exp L) (hm : 0 < m)
    (lo : p*(1/log p+1/(log p)^2+2/(log p)^3) ≤ m)
    (hi : m ≤ p*(1/log p+1/(log p)^2+2/(log p)^3)+0.334*p/(log p)^3) :
    p+(L^2-1.24*L-2) ≤ p^(1+1/m) ∧ p^(1+1/m) ≤ p+(L^2-0.8*L) := by
  obtain ⟨hp,t,a,b⟩ := logs hL l u
  obtain ⟨v,w⟩ := initialLength hp hm t lo hi
  have g := (expLarge t).2
  rw [exp_log hp] at g
  have c := smallError t g (div_nonneg (by linarith) hm.le) w
  have d := mul_le_mul_of_nonneg_left (add_one_le_exp (log p/m)) hp.le
  rw [Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,mul_one_div]
  constructor
  · have s := mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ log p+(L-0.12)-1 by linarith)
    linarith only [v,d,s]
  · have s := mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ L+0.1+log p-1 by linarith)
    linarith only [c,s]

lemma increase {p q m : ℝ} (hp : 0 < p) (l : 25 ≤ log p) (hm : 0 < m)
    (pq : p+1 ≤ q)
    (lo : p*(1/log p+1/(log p)^2+2/(log p)^3) ≤ m) :
    p^(1+1/m) ≤ q^(1+1/(m+1)) := by
  have hq : 0 < q := by linarith
  have t : 0 < log p := by linarith
  have b := (expLarge l).2
  rw [exp_log hp] at b
  have big : 2*(log p)^3 ≤ p := by
    have a := mul_nonneg (show 0 ≤ log p-25 by linarith) (show 0 ≤ (log p)^3 by positivity)
    linarith only [a,b,show 0 < log p^3 by positivity]
  have high : 1 ≤ p := by
    have := (expLarge l).1
    rw [exp_log hp] at this
    linarith
  have v : p ≤ m * log p := by
    rw [← div_le_iff₀ t,div_eq_mul_one_div]
    apply le_trans _ lo
    gcongr
    linarith [show 0 < 1/log p^2 by positivity,show 0 < 2/log p^3 by positivity]
  have e : log p / (m*(m+1)) ≤ 1/(p+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have z := mul_le_mul_of_nonneg_right big hp.le
    have w := pow_le_pow_left₀ hp.le v 2
    have y := mul_le_mul_of_nonneg_right (show p+1 ≤ 2*p by linarith)
      (show 0 ≤ log p^3 by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (log p)^2 by positivity)
    linarith only [w,z,y,show 0 < m*log p^2 by positivity]
  have gap : 1/(p+1) ≤ log q-log p := by
    have a := log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < p+1))
    rw [log_div hp.ne' (by positivity)] at a
    have c := log_le_log (by positivity) pq
    have d : p/(p+1)+1/(p+1)=1 := by field_simp
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_rpow hp,log_rpow hq]
  have w : (1+1/m)*log p = (1+1/(m+1))*log p + log p/(m*(m+1)) := by
    field_simp
    ring
  have y := div_nonneg (show 0 ≤ log q-log p by linarith [show 0 < 1/(p+1) by positivity])
    (show 0 ≤ m+1 by positivity)
  rw [w]
  simp only [div_eq_mul_inv] at e gap y ⊢
  linarith only [e,gap,y]

/-- Dusart, Theorem 6.9 (6.7), here restricted to x ≥ 3 billion. -/
def H1 : Prop :=
  ∀ x : ℝ, 3000000000 ≤ x →
    x*(1/log x + 1/(log x)^2 + 2/(log x)^3) ≤ (Nat.primeCounting ⌊x⌋₊:ℝ) ∧
    (Nat.primeCounting ⌊x⌋₊:ℝ) ≤ x*(1/log x + 1/(log x)^2 + 2/(log x)^3) + 0.334*x/(log x)^3

/-- Integer checks for the initial segment. In order the witness indices are
1, 5, 12, 17, 25, 55, 83, 169, 207, 206, 384, 953, 1615, 2192, 2197, 3024,
3023, 10709, 10935, 29509, 29508, 62736, 62735. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 24 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 62736 ∧
    pr (m+n)^m < pr m^(m+1) ∧ pr m^(m+1) ≤ pr (m+n+1)^m

lemma localCount (h : H1) {L : ℝ} {m : ℕ} (hL : 25.5 ≤ L)
    (hm : 1 ≤ m) (lo : 0.9*exp L < (pr m:ℝ)) (hi : (pr m:ℝ) ≤ 1.1*exp L) :
    (pr m:ℝ)+(L^2-1.24*L-2) ≤ (pr m:ℝ)^(1+1/(m:ℝ)) ∧
    (pr m:ℝ)^(1+1/(m:ℝ)) ≤ (pr m:ℝ)+(L^2-0.8*L) ∧
    (pr m:ℝ)^(1+1/(m:ℝ)) ≤ (pr (m+1):ℝ)^(1+1/((m+1:ℕ):ℝ)) := by
  obtain ⟨p,t,_,_⟩ := logs hL lo.le hi
  have u := (expLarge t).1
  rw [exp_log p] at u
  have w := h _ u
  rw [Nat.floor_natCast,countPr hm] at w
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have v := lengthBounds hL lo.le hi pos w.1 w.2
  refine ⟨v.1,v.2,?_⟩
  push_cast
  apply increase p t pos _ w.1
  exact_mod_cast (show pr m + 1 ≤ pr (m+1) from strict hm (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246810_c2.main := by
  intro h g n hn
  by_cases init : n < 24
  · obtain ⟨m,hm,_,l,u⟩ := g n hn init
    exact ⟨m,hm,small hm hn l u⟩
  let L := (n:ℝ)+1.5
  have hl : 25.5 ≤ L := by
    dsimp [L]
    have t : (24:ℝ) ≤ n := by exact_mod_cast le_of_not_gt init
    linarith
  let a := Nat.primeCounting ⌊0.9*exp L⌋₊
  let b := Nat.primeCounting ⌊exp L⌋₊
  let c := Nat.primeCounting ⌊1.1*exp L⌋₊
  let E := fun m : ℕ => (pr m:ℝ)^(1+1/(m:ℝ))
  obtain ⟨d,f⟩ := blocks (fun x => (Nat.primeCounting ⌊x⌋₊:ℝ)) h hl
  obtain ⟨left,right⟩ := margins (a:=a) (b:=b) (c:=c) hl (show L = (n:ℝ)+1.5 from rfl) d f
  have x := exp_pos L
  have H : 0 < L^2-1.24*L-2 := by nlinarith
  have K : 0 < L^2-0.8*L := by nlinarith
  have ab : a < b := by
    have pos : 0 < (n:ℝ)*(exp L-0.9*exp L) := mul_pos (by exact_mod_cast hn) (by linarith)
    have v := pos.trans left
    have t : 0 < (b:ℝ)-a-n := pos_of_mul_pos_left v H.le
    exact_mod_cast (show (a:ℝ)<b by linarith)
  have bc : b ≤ c := Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  have al (m : ℕ) (u : a < m) : 0.9*exp L < (pr m:ℝ) :=
    lt_of_not_ge (fun r => u.not_ge ((cut (by omega) (by positivity)).mp r))
  have cu (m : ℕ) (l : a < m) (u : m ≤ c) : (pr m:ℝ) ≤ 1.1*exp L :=
    (cut (by omega) (by positivity)).mpr u
  have localData (m : ℕ) (l : a < m) (u : m ≤ c) :=
    localCount h hl (by omega : 1 ≤ m) (al m l) (cu m l u)
  have bx (m : ℕ) (hm : 1 ≤ m) (u : m ≤ b) : (pr m:ℝ) ≤ exp L :=
    (cut hm x.le).mpr u
  have above (m : ℕ) (u : c < m) : 1.1*exp L < (pr m:ℝ) :=
    lt_of_not_ge (fun r => u.not_ge ((cut (by omega) (by positivity)).mp r))
  obtain ⟨i,ai,ib,w⟩ := high (E:=E) hn H (al _ (Nat.lt_succ_self _)) bx ab left
    (fun m l u => (localData m l (u.trans bc)).1)
  obtain ⟨j,bj,jc,v⟩ := low (E:=E) K (bx b (by omega) le_rfl) above bc right
    (fun m l u => (localData m (ab.trans_le l) u).2.1)
  exact descend (by omega : 1 ≤ i) hn (ib.trans bj) (E:=E) (fun _ => rfl)
    (fun m l u => (localData m (by omega) (by omega)).2.2) w v

end OMA.R_oeis_a246810_c2_R2
