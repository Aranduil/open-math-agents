import OMAReductions.R_oeis_a381464_c2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A381464
-- Uses the history and shift lemmas of the corrected R1 and
-- the factorization in #412668.
namespace OMA.R_oeis_a381464_c2_R1_H1_R1_H2_R1

open OMA.S_oeis_a381464_c2 OMA.R_oeis_a381464_c2_R1

-- Trace a forced pair back to the choice that started it. Even
-- before knowing global correctness, each individual step suffices.
lemma origin (p q : ℕ) (hp : 2 ≤ p) (pq : p < q) (ap : a p = q) :
    ∃ u v i : ℕ, 2 ≤ u ∧ u < v ∧ v ≤ u+9 ∧ v < 2*u ∧
    q = u^(Nat.fib i) * v^(Nat.fib (i+1)) ∧
    p*q = u^(Nat.fib (i+1)) * v^(Nat.fib (i+2)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases f : st (p-2) p = 0
    · have b := shift_nine hp f
      have c := short_free hp f
      rw [ap] at b c
      exact ⟨p,q,0,hp,pq,b,c,by simp,by simp⟩
    obtain ⟨b,hb,bp,ab,e⟩ := forced_value hp f
    obtain ⟨u,v,i,hu,uv,small,sh,pe,be⟩ := ih b bp p hb bp ab
    have qe : q = u^(Nat.fib (i+1)) * v^(Nat.fib (i+2)) := ap.symm.trans (e.trans be)
    refine ⟨u,v,i+1,hu,uv,small,sh,qe,?_⟩
    rw [pe,qe, Nat.fib_add_two (n:=i+1)]
    rw [show Nat.fib (i+2) = Nat.fib i + Nat.fib (i+1) from Nat.fib_add_two]
    simp only [pow_add]
    ring

lemma powers (p q r t d u v i : ℕ) (qr : r = p*q)
    (qe : q = u^(Nat.fib i) * v^(Nat.fib (i+1)))
    (re : p*q = u^(Nat.fib (i+1)) * v^(Nat.fib (i+2)))
    (prod : t*(t+d) = q*r^2) (uv : u < v) :
    t*(t+d) = u^(Nat.fib (i+3))*v^(Nat.fib (i+4)) ∧
    q*r ≤ v^(Nat.fib (i+4)) := by
  have ca : Nat.fib (i+3) = Nat.fib i + 2*Nat.fib (i+1) := by
    rw [Nat.fib_add_two (n:=i+1), Nat.fib_add_two (n:=i)]; omega
  have cb : Nat.fib (i+4) = Nat.fib (i+1) + 2*Nat.fib (i+2) := by
    rw [Nat.fib_add_two (n:=i+2), Nat.fib_add_two (n:=i+1)]; simp only [Nat.add_assoc,Nat.reduceAdd]; omega
  constructor
  · rw [prod, qr,re,qe,ca,cb]
    simp only [two_mul,pow_add]
    ring
  · rw [qr,re,qe]
    calc
      _ ≤ (v^Nat.fib i * v^Nat.fib (i+1)) * (v^Nat.fib (i+1)*v^Nat.fib (i+2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left uv.le _))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left uv.le _))
      _ = _ := by
        rw [← pow_add, ← pow_add, ← pow_add, cb]
        have := Nat.fib_add_two (n:=i)
        congr 1
        omega

lemma tenth (q r t d : ℕ) (hq : 100 < q) (hr : q < r)
    (hd : 1 ≤ d) (hd9 : d ≤ 9) (prod : t*(t+d) = q*r^2) :
    10*r < t ∧ 10*(t+d) < q*r := by
  have h : 10*r < t := by
    by_contra! h
    have b := Nat.mul_le_mul h (Nat.add_le_add h hd9)
    have e := Nat.mul_le_mul_right (r^2) (show 101 ≤ q by omega)
    have c := Nat.mul_lt_mul_of_pos_right (show 90 < r by omega) (show 0 < r by omega)
    nlinarith
  refine ⟨h, Nat.lt_of_mul_lt_mul_left (a:=r) ?_⟩
  have j := Nat.mul_lt_mul_of_pos_right h (show 0 < t+d by omega)
  nlinarith only [j,prod]

-- For a prime power dividing the product of two endpoints,
-- at worst their gcd is lost when concentrating it on one side.
lemma concentrate (P e t d : ℕ) (pr : P.Prime) (hd : 1 ≤ d)
    (dvd : P^e ∣ t*(t+d)) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ d ∧ (L=1 ∨ P ∣ d) ∧
      (P^e ∣ L*t ∨ P^e ∣ L*(t+d)) := by
  by_cases pd : P ∣ d
  · let g := Nat.gcd t (t+d)
    have gp : 0 < g := Nat.gcd_pos_of_pos_right t (by omega)
    have ga : g ∣ t := Nat.gcd_dvd_left _ _
    have gb : g ∣ t+d := Nat.gcd_dvd_right _ _
    have gd : g ∣ d := (Nat.dvd_add_iff_right ga).mpr gb
    refine ⟨g,gp,Nat.le_of_dvd hd gd,Or.inr pd,?_⟩
    by_cases pt : P ∣ t/g
    · have h : ¬ P ∣ (t+d)/g := by
        intro pe
        have o : P ∣ 1 := by
          have cc : Nat.Coprime (t/g) ((t+d)/g) := Nat.coprime_div_gcd_div_gcd gp
          exact cc.gcd_eq_one ▸ Nat.dvd_gcd pt pe
        exact pr.not_dvd_one o
      left
      apply ((pr.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right
      rwa [mul_comm g t, mul_assoc, Nat.mul_div_cancel' gb]
    · right
      apply ((pr.coprime_iff_not_dvd.mpr pt).pow_left e).dvd_of_dvd_mul_left
      rwa [← mul_assoc,mul_comm _ g,Nat.mul_div_cancel' ga]
  · refine ⟨1,le_rfl,hd,Or.inl rfl,?_⟩
    simp only [one_mul]
    by_cases pt : P ∣ t
    · have nc := mt (Nat.dvd_add_iff_right pt).mpr pd
      exact Or.inl (((pr.coprime_iff_not_dvd.mpr nc).pow_left e).dvd_of_dvd_mul_right dvd)
    exact Or.inr (((pr.coprime_iff_not_dvd.mpr pt).pow_left e).dvd_of_dvd_mul_left dvd)

lemma splitBig (q r t d u v m n : ℕ) (hq : 100 < q) (hr : q < r)
    (hd : 1 ≤ d) (hd9 : d ≤ 9) (prod : t*(t+d) = q*r^2)
    (big : q*r ≤ v^n) (ep : t*(t+d) = u^m*v^n) :
    ∀ P e : ℕ, P.Prime → v ≠ P^e := by
  intro P e pr eq
  rw [eq,← pow_mul] at big ep
  obtain ⟨L,_,le,_,ha|hb⟩ := concentrate P (e*n) t d pr hd (ep.symm ▸ dvd_mul_left _ _)
  · have j := tenth q r t d hq hr hd hd9 prod
    have := Nat.le_of_dvd (by nlinarith : 0 < L*t) ha
    nlinarith
  · have j := tenth q r t d hq hr hd hd9 prod
    have := Nat.le_of_dvd (by nlinarith : 0 < L*(t+d)) hb
    nlinarith

-- The lower term of the pair need not be a prime power here.
-- Divisibility by a whole power after scaling by L gives a gap
-- of at least one integer in the scaled square.
set_option maxHeartbeats 3500000 in
lemma cubicWindow (u c s : ℕ) (hu : 400 ≤ u) (hc : 1 ≤ c) (hb : c ≤ 9)
    (lo : 10*(u^2*(u+c)^3) ≤ 10*s^2 + 9*(u+c)^3)
    (hi : 10*s^2 ≤ 10*(u^2*(u+c)^3) + 9*(u+c)^3) :
    u^4*(u+3*c) < s^2 ∧ s^2 < u^4*(u+3*c) + 400*u^3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  constructor
  · interval_cases c <;> nlinarith only [lo,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
  · interval_cases c <;> nlinarith only [hi,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

set_option maxHeartbeats 6000000 in
lemma quinticWindow (u c s : ℕ) (hu : 400 ≤ u) (hc : 1 ≤ c) (hb : c ≤ 9)
    (lo : 10*(u^3*(u+c)^5) ≤ 10*s^2 + 9*(u+c)^5)
    (hi : 10*s^2 ≤ 10*(u^3*(u+c)^5) + 9*(u+c)^5) :
    u^6*(2*u+5*c)^2 < (2*s)^2 ∧ (2*s)^2 < u^6*((2*u+5*c)^2+1600) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  constructor
  · interval_cases c <;> nlinarith only [lo,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),
      Nat.zero_le (k^4),Nat.zero_le (k^5),Nat.zero_le (k^6)]
  · interval_cases c <;> nlinarith only [hi,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),
      Nat.zero_le (k^4),Nat.zero_le (k^5),Nat.zero_le (k^6)]

lemma cubicBound (u c s L : ℕ) (hu : 400 ≤ u) (hc : 1 ≤ c) (hb : c ≤ 9)
    (lo : 10*(u^2*(u+c)^3) ≤ 10*s^2 + 9*(u+c)^3)
    (hi : 10*s^2 ≤ 10*(u^2*(u+c)^3) + 9*(u+c)^3)
    (hL : 1 ≤ L) (fact : u^2 ∣ L*s) : u < 400*L^2 := by
  obtain ⟨j,hj⟩ := fact
  have e : L^2*s^2 = u^4*j^2 := by rw [← mul_pow,hj]; ring
  obtain ⟨l,h⟩ := cubicWindow u c s hu hc hb lo hi
  have sep : L^2*(u+3*c) < j^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u^4)
    rw [← e]
    exact (by ring : u^4*(L^2*(u+3*c)) = L^2*(u^4*(u+3*c))) ▸
      Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < L^2)
  have a := Nat.mul_le_mul_left (u^4) (show L^2*(u+3*c)+1 ≤ j^2 from sep)
  have b := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < L^2)
  apply Nat.lt_of_mul_lt_mul_left (a:=u^3)
  nlinarith only [a,b,e]

lemma quinticBound (u c s L : ℕ) (hu : 400 ≤ u) (hc : 1 ≤ c) (hb : c ≤ 9)
    (lo : 10*(u^3*(u+c)^5) ≤ 10*s^2 + 9*(u+c)^5)
    (hi : 10*s^2 ≤ 10*(u^3*(u+c)^5) + 9*(u+c)^5)
    (hL : 1 ≤ L) (fact : u^3 ∣ L*s) : u < 400*L^2 := by
  obtain ⟨j,hj⟩ := fact
  have e : L^2*(2*s)^2 = u^6*(2*j)^2 := by
    rw [← mul_pow,show L*(2*s)=2*(L*s) by ring,hj]; ring
  obtain ⟨l,h⟩ := quinticWindow u c s hu hc hb lo hi
  have sep : L*(2*u+5*c) < 2*j := by
    have b := Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < L^2)
    rw [e] at b
    have a : (L*(2*u+5*c))^2 < (2*j)^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=u^6)
      nlinarith only [b]
    exact lt_of_not_ge (fun hh => a.not_ge (Nat.pow_le_pow_left hh 2))
  have a := Nat.pow_le_pow_left (show L*(2*u+5*c)+1 ≤ 2*j from sep) 2
  have b := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < L^2)
  have y : (2*j)^2 < L^2*((2*u+5*c)^2+1600) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u^6)
    nlinarith only [b,e]
  nlinarith only [a,y,Nat.mul_le_mul_right u hL,Nat.zero_le (L*c)]

lemma window (t d s M N : ℕ) (hd : d ≤ 9) (hs : s=t ∨ s=t+d)
    (hbig : 10*(t+d) < N) (eq : t*(t+d)=M*N) :
    10*(M*N) ≤ 10*s^2 + 9*N ∧ 10*s^2 ≤ 10*(M*N)+9*N := by
  have x := Nat.mul_le_mul (show 10*(t+d) ≤ N by omega) hd
  rcases hs with rfl|rfl <;> constructor <;> nlinarith

-- Check the discriminants for the bounded exceptions; the modular
-- conditions only discard nonsquares before computing a square root.

set_option maxRecDepth 8000 in
lemma sq1155 (x : ℕ) : (7646803474220468112389931394869419031095634017211662245398446665973920723409226822495196387694826841817123206239683594445681473303450857013180728453081299348883306141880277259315865901672261380504341999552455914070406280610895782061866674340671611005848747439906979899792077310196304132212125018716809417322862788288269292794210840588462569128467 >>> (x^2%1155)) % 2 = 1 := by
  have test : ∀ i : Fin 1155, (7646803474220468112389931394869419031095634017211662245398446665973920723409226822495196387694826841817123206239683594445681473303450857013180728453081299348883306141880277259315865901672261380504341999552455914070406280610895782061866674340671611005848747439906979899792077310196304132212125018716809417322862788288269292794210840588462569128467 >>> (i.val^2%1155)) % 2 = 1 := by decide +kernel
  simpa only [Nat.pow_mod x 2 1155] using test ⟨x%1155,Nat.mod_lt _ (by decide)⟩


set_option maxRecDepth 8000 in
lemma sq4199 (x : ℕ) : (1292890851425192352391146475514263045961751920851238798808137656950155589441103597861017316072428905106303715620253294601396830282154921729247775373071321699577625958575806354273283883858660125651287608715118069846055406441415263328069724453749677359583937027885532899923551939604761123180435746162348947327762812362064320321290914130956168132408380387227266391285445956616418408993044823819759859686418462244051640630060750990295001846783600915409826770653141952688407747889476242061844780748810031071629401209694866199786088554462360603594268619838636577061559804641396753098333063866895461149367110167347091225528999529437702963772135868665301783441393663186963625648589647789148177370827485109105233056984164165211583638927186332276133312074535456692489070629791299020766992628507444854588503704183348797692847218935992157740467871918392610380780145753267889757638368407749173898744051563894990339923728542010743480675764716190116449018173293046602702001641055159347782923945308467573137622245939407891958425707180923197709286270212466387959515163737570172920340082334616729023508040091211253323605950415770968461119812681020620224598993934193842289584502096997949383238853160291162537281898190516875177728803970610839642900525579146000608915167744192872979 >>> (x^2%4199)) % 2 = 1 := by
  have test : ∀ i : Fin 4199, (1292890851425192352391146475514263045961751920851238798808137656950155589441103597861017316072428905106303715620253294601396830282154921729247775373071321699577625958575806354273283883858660125651287608715118069846055406441415263328069724453749677359583937027885532899923551939604761123180435746162348947327762812362064320321290914130956168132408380387227266391285445956616418408993044823819759859686418462244051640630060750990295001846783600915409826770653141952688407747889476242061844780748810031071629401209694866199786088554462360603594268619838636577061559804641396753098333063866895461149367110167347091225528999529437702963772135868665301783441393663186963625648589647789148177370827485109105233056984164165211583638927186332276133312074535456692489070629791299020766992628507444854588503704183348797692847218935992157740467871918392610380780145753267889757638368407749173898744051563894990339923728542010743480675764716190116449018173293046602702001641055159347782923945308467573137622245939407891958425707180923197709286270212466387959515163737570172920340082334616729023508040091211253323605950415770968461119812681020620224598993934193842289584502096997949383238853160291162537281898190516875177728803970610839642900525579146000608915167744192872979 >>> (i.val^2%4199)) % 2 = 1 := by decide +kernel
  simpa only [Nat.pow_mod x 2 4199] using test ⟨x%4199,Nat.mod_lt _ (by decide)⟩

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma checkSmall :
    ∀ x : Fin 460,
    let u := if x.val < 400 then x.val else 2+((x.val-400)/15)
    let p := if u=4 then 5 else if u=5 then 7 else u
    let b := if x.val < 400 then x.val else p^((x.val-400)%15)
    2 ≤ b → b < 32400 → ∀ c : Fin 9,
    let v := b+c.val+1
    v < 2*b →
    ∀ y : Fin 2,
    let q := if y.val=0 then v else b*v
    let r := if y.val=0 then b*v else b*v^2
    100 < q → ∀ j : Fin 9,
    let D := 4*(q*r^2)+(j.val+1)^2
    (7646803474220468112389931394869419031095634017211662245398446665973920723409226822495196387694826841817123206239683594445681473303450857013180728453081299348883306141880277259315865901672261380504341999552455914070406280610895782061866674340671611005848747439906979899792077310196304132212125018716809417322862788288269292794210840588462569128467 >>> (D%1155)) % 2 = 1 →
    (1292890851425192352391146475514263045961751920851238798808137656950155589441103597861017316072428905106303715620253294601396830282154921729247775373071321699577625958575806354273283883858660125651287608715118069846055406441415263328069724453749677359583937027885532899923551939604761123180435746162348947327762812362064320321290914130956168132408380387227266391285445956616418408993044823819759859686418462244051640630060750990295001846783600915409826770653141952688407747889476242061844780748810031071629401209694866199786088554462360603594268619838636577061559804641396753098333063866895461149367110167347091225528999529437702963772135868665301783441393663186963625648589647789148177370827485109105233056984164165211583638927186332276133312074535456692489070629791299020766992628507444854588503704183348797692847218935992157740467871918392610380780145753267889757638368407749173898744051563894990339923728542010743480675764716190116449018173293046602702001641055159347782923945308467573137622245939407891958425707180923197709286270212466387959515163737570172920340082334616729023508040091211253323605950415770968461119812681020620224598993934193842289584502096997949383238853160291162537281898190516875177728803970610839642900525579146000608915167744192872979 >>> (D%4199)) % 2 = 1 →
    (Nat.sqrt D)^2 ≠ D := by
  decide +kernel

lemma smallIndex (u P e L : ℕ) (pr : P.Prime) (up : u = P^e)
    (hL : L ≤ 9) (exc : L=1 ∨ P ≤ 9) (b : u < 400*L^2) :
    ∃ x : Fin 460,
    let z := if x.val < 400 then x.val else 2+((x.val-400)/15)
    let p := if z=4 then 5 else if z=5 then 7 else z
    u = if x.val < 400 then x.val else p^((x.val-400)%15) := by
  by_cases h : u < 400
  · exact ⟨⟨u,by omega⟩,by simp [h]⟩
  have e15 : e < 15 := by
    by_contra! bad
    have i := Nat.pow_le_pow_left pr.two_le e
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    have v := Nat.pow_le_pow_left hL 2
    norm_num at j v
    omega
  have h9 : P ≤ 9 := by rcases exc with rfl | a; norm_num at b; omega; exact a
  have cl : P=2 ∨ P=3 ∨ P=5 ∨ P=7 := by
    have yes : ∀ x : Fin 10, x.val.Prime → x.val=2 ∨ x.val=3 ∨ x.val=5 ∨ x.val=7 := by decide
    exact yes ⟨P,by omega⟩ pr
  rcases cl with rfl|rfl|rfl|rfl
  · refine ⟨⟨400+e,by omega⟩,?_⟩
    dsimp
    rw [show (400+e-400)/15 = 0 by omega,show (400+e-400)%15 = e by omega]
    simpa [show ¬400+e<400 by omega] using up
  · refine ⟨⟨415+e,by omega⟩,?_⟩
    dsimp
    rw [show (415+e-400)/15 = 1 by omega,show (415+e-400)%15 = e by omega]
    simpa [show ¬415+e<400 by omega] using up
  · refine ⟨⟨430+e,by omega⟩,?_⟩
    dsimp
    rw [show (430+e-400)/15 = 2 by omega,show (430+e-400)%15 = e by omega]
    simpa [show ¬430+e<400 by omega] using up
  · refine ⟨⟨445+e,by omega⟩,?_⟩
    dsimp
    rw [show (445+e-400)/15 = 3 by omega,show (445+e-400)%15 = e by omega]
    simpa [show ¬445+e<400 by omega] using up

lemma tiny (u v q r t d P e L : ℕ) (pr : P.Prime) (up : u = P^e)
    (hL : L ≤ 9) (exc : L=1 ∨ P ≤ 9) (b : u < 400*L^2)
    (hu : 2 ≤ u) (uv : u < v) (vc : v ≤ u+9) (sv : v < 2*u)
    (both : (q=v ∧ r=u*v) ∨ (q=u*v ∧ r=u*v^2))
    (hq : 100 < q) (prod : t*(t+d) = q*r^2) (hd : 1 ≤ d) (hd9 : d ≤ 9) : False := by
  obtain ⟨x,hx⟩ := smallIndex u P e L pr up hL exc b
  have hm := Nat.pow_le_pow_left hL 2
  have small : u < 32400 := by norm_num at hm; omega
  have key := checkSmall x
  dsimp only at key hx
  rw [← hx] at key
  specialize key hu small ⟨v-u-1,by omega⟩
  dsimp only at key
  rw [show u+(v-u-1)+1=v by omega] at key
  have w : ∃ k : Fin 2, q = (if k.val=0 then v else u*v) ∧
      r = (if k.val=0 then u*v else u*v^2) := by
    rcases both with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨k,hk,rk⟩ := w
  specialize key sv k
  rw [← hk,← rk] at key
  specialize key hq ⟨d-1,by omega⟩
  dsimp only at key
  have disc : 4*(q*r^2)+d^2 = (2*t+d)^2 := by nlinarith only [prod]
  rw [show d-1+1=d by omega,disc] at key
  apply key (sq1155 _) (sq4199 _)
  rw [pow_two (2*t+d),Nat.sqrt_eq,pow_two]

lemma smaller (u v q r t d m n : ℕ) (hu : 2 ≤ u) (uv : u < v) (vc : v ≤ u+9) (sv : v < 2*u)
    (both : (q=v ∧ r=u*v) ∨ (q=u*v ∧ r=u*v^2))
    (hq : 100 < q) (prod : t*(t+d) = q*r^2) (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (ep : t*(t+d) = u^m*v^n)
    (smallL : ∀ L : ℕ, 1 ≤ L → (u^m ∣ L*t ∨ u^m ∣ L*(t+d)) → u < 400*L^2) :
    ∀ P e : ℕ, P.Prime → u ≠ P^e := by
  intro P e pr up
  have key : P^(e*m) ∣ t*(t+d) := by rw [ep,up,pow_mul]; exact dvd_mul_right _ _
  obtain ⟨L,hL,le,h,dv⟩ := concentrate P (e*m) t d pr hd key
  rw [pow_mul,← up] at dv
  have exc := h.imp_right (fun a => (Nat.le_of_dvd hd a).trans hd9)
  exact tiny u v q r t d P e L pr up (le.trans hd9) exc (smallL L hL dv)
    hu uv vc sv both hq prod hd hd9

lemma scalar (u v t d m n : ℕ) (uv : u < v) (vc : v ≤ u+9) (hd9 : d ≤ 9)
    (ep : t*(t+d) = u^m*v^n) (big : 10*(t+d) < v^n)
    (mn : (m=2 ∧ n=3) ∨ (m=3 ∧ n=5)) :
    ∀ L : ℕ, 1 ≤ L → (u^m ∣ L*t ∨ u^m ∣ L*(t+d)) → u < 400*L^2 := by
  intro L hL hf
  by_cases hu : u < 400
  · have := Nat.pow_le_pow_left hL 2
    norm_num at this
    omega
  obtain ⟨s,hs,dv⟩ : ∃ s : ℕ, (s=t ∨ s=t+d) ∧ u^m ∣ L*s := by
    exact hf.elim (fun h => ⟨t,Or.inl rfl,h⟩) (fun h => ⟨t+d,Or.inr rfl,h⟩)
  obtain ⟨lo,hi⟩ := window t d s _ _ hd9 hs big ep
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le uv.le
  rcases mn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cubicBound u c s L (by omega) (by omega) (by omega) lo hi hL dv
  · exact quinticBound u c s L (by omega) (by omega) (by omega) lo hi hL dv

-- Truncated binomial expansion with an explicit estimate on its
-- positive remainder. No assumption about the degree is needed.
lemma truncatePower (u c : ℕ) (hu : 1 ≤ u) (hc : 1 ≤ c) (c9 : c ≤ 9)
    (n k : ℕ) (le : k ≤ n) :
    ∃ w z : ℕ, (u+c)^n = w*u^(k+1)+z ∧ u^k ≤ z ∧ z ≤ 10^n*u^k := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    exact ⟨0,1,by simp [this],by simp [this],by simp [this]⟩
  | succ n ih =>
    by_cases last : k=n+1
    · subst k
      refine ⟨0,(u+c)^(n+1),by simp,Nat.pow_le_pow_left (by omega) _,?_⟩
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    obtain ⟨w,z,e,l,h⟩ := ih k (by omega)
    cases k with
    | zero =>
      refine ⟨(u+c)^n+c*w,c*z,?_,?_,?_⟩
      · rw [pow_succ, e]; ring
      · simpa using Nat.mul_le_mul hc l
      · rw [pow_succ]
        nlinarith only [Nat.mul_le_mul c9 h,Nat.zero_le (10^n*u^0)]
    | succ k =>
      obtain ⟨w',z',e',_,h'⟩ := ih k (by omega)
      refine ⟨w'+c*w,z'*u+c*z,?_,?_,?_⟩
      · calc
          _ = (u+c)^n*u+c*(u+c)^n := by ring
          _ = (w'*u^(k+1)+z')*u+c*(w*u^(k+1+1)+z) := by rw [← e',← e]
          _ = _ := by ring
      · exact l.trans ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_left _ _))
      · rw [pow_succ 10,pow_succ u k]
        rw [pow_succ u k] at h
        nlinarith only [Nat.mul_le_mul c9 h,Nat.mul_le_mul_right u h']

set_option maxHeartbeats 1700000 in
lemma deepBound (u v t d s m n L : ℕ) (hu : 2 ≤ u) (uv : u < v)
    (sv : v < 2*u) (vc : v ≤ u+9) (hd : d ≤ 9) (hs : s=t ∨ s=t+d)
    (hm : 1 ≤ m) (mn : m ≤ n) (nm : n+2 ≤ 2*m)
    (ep : t*(t+d) = u^m*v^n) (big : 10*(t+d) < v^n)
    (hL : 1 ≤ L) (dv : u^m ∣ L*s) :
    u < (10^n+1)*L^2 := by
  by_contra! high
  have un : 2^n < u := by
    have le := Nat.pow_le_pow_left (by decide : 2 ≤ 10) n
    have one := Nat.pow_le_pow_left hL 2
    norm_num at one
    exact lt_of_lt_of_le (Nat.lt_succ_of_le le) ((Nat.le_mul_of_pos_right _ one).trans high)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let b := u^(k+1)*u^k
  have bp : 0 < b := by unfold b; positivity
  have vb : v^n < b := by
    calc
      v^n ≤ (2*u)^n := Nat.pow_le_pow_left sv.le _
      _ = 2^n*u^n := mul_pow _ _ _
      _ < u*u^n := Nat.mul_lt_mul_of_pos_right un (by positivity)
      _ = u^(n+1) := by rw [pow_succ,mul_comm]
      _ ≤ b := by
        unfold b
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le uv.le
  obtain ⟨w,z,we,l,h⟩ := truncatePower u c (by omega) (by omega) (by omega) n k (by omega)
  rw [← eq] at we
  have side : s^2 < t*(t+d)+b ∧ t*(t+d) < s^2+b := by
    have x := Nat.mul_le_mul (show t+d ≤ t+d by omega) hd
    rcases hs with rfl | rfl <;> constructor <;> nlinarith
  have lo : b*(w*u) < s^2 := by
    have ge := Nat.mul_le_mul_left (u^(k+1)) l
    rw [ep,we] at side
    unfold b at side ⊢
    simp only [Nat.succ_eq_add_one,pow_succ u k] at ge side ⊢
    nlinarith only [side.2,ge]
  have hi : s^2 < b*(w*u+(10^n+1)) := by
    have ge := Nat.mul_le_mul_left (u^(k+1)) h
    rw [ep,we] at side
    unfold b at side ⊢
    simp only [Nat.succ_eq_add_one,pow_succ u k] at ge side ⊢
    nlinarith only [side.1,ge]
  obtain ⟨j,hj⟩ := dv
  have e : L^2*s^2 = b*u*j^2 := by
    rw [← mul_pow,hj]
    unfold b
    simp only [Nat.succ_eq_add_one,pow_succ u k]
    ring
  have small : w*L^2 < j^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b*u)
    nlinarith only [e,Nat.mul_lt_mul_of_pos_left lo (by positivity : 0 < L^2)]
  have zpos := Nat.mul_le_mul_left (b*u) (show w*L^2+1 ≤ j^2 from small)
  nlinarith only [zpos,e,Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < L^2),
    Nat.mul_le_mul_left b high]

lemma indices (i : ℕ) (hi : 2 ≤ i) :
    1 ≤ Nat.fib (i+3) ∧ Nat.fib (i+3) ≤ Nat.fib (i+4) ∧
      Nat.fib (i+4)+2 ≤ 2*Nat.fib (i+3) := by
  have f : 2 ≤ Nat.fib (i+1) :=
    (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  have e : Nat.fib (i+4) = Nat.fib (i+2) + Nat.fib (i+3) := Nat.fib_add_two
  have h : Nat.fib (i+3) = Nat.fib (i+1) + Nat.fib (i+2) := Nat.fib_add_two
  omega

-- The remaining assertions are purely arithmetic. H1 and H2 are
-- the first two depths, H3 has finitely many seeds per depth.
def H1 : Prop :=
  ∀ u v t d : ℕ, 2 ≤ u → u < v → v ≤ u+9 → 100 < v →
    1 ≤ d → d ≤ 9 →
    (∀ P e : ℕ, P.Prime → u ≠ P^e) →
    (∀ P e : ℕ, P.Prime → v ≠ P^e) →
    (∀ L : ℕ, 1 ≤ L → (u^2 ∣ L*t ∨ u^2 ∣ L*(t+d)) → u < 400*L^2) →
    t*(t+d) ≠ u^2*v^3

def H2 : Prop :=
  ∀ u v t d : ℕ, 2 ≤ u → u < v → v ≤ u+9 → 100 < u*v →
    1 ≤ d → d ≤ 9 →
    (∀ P e : ℕ, P.Prime → u ≠ P^e) →
    (∀ P e : ℕ, P.Prime → v ≠ P^e) →
    (∀ L : ℕ, 1 ≤ L → (u^3 ∣ L*t ∨ u^3 ∣ L*(t+d)) → u < 400*L^2) →
    t*(t+d) ≠ u^3*v^5

def H3 : Prop :=
  ∀ u v t d i : ℕ, 2 ≤ i →
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+4)
    2 ≤ u → u < v → v ≤ u+9 → v < 2*u →
    100 < u^Nat.fib i * v^Nat.fib (i+1) →
    1 ≤ d → d ≤ 9 →
    (∀ P e : ℕ, P.Prime → v ≠ P^e) →
    ∀ P e : ℕ, P.Prime → u=P^e →
    u < (10^n+1)*9^2 → (P ∣ d ∨ u < 10^n+1) →
    t*(t+d) ≠ u^m*v^n

def H4 : Prop :=
  ∀ u v t d i : ℕ, 2 ≤ i →
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+4)
    2 ≤ u → u < v → v ≤ u+9 → v < 2*u →
    100 < u^Nat.fib i * v^Nat.fib (i+1) →
    1 ≤ d → d ≤ 9 →
    (∀ P e : ℕ, P.Prime → u ≠ P^e) →
    (∀ P e : ℕ, P.Prime → v ≠ P^e) →
    (∀ L : ℕ, 1 ≤ L → (u^m ∣ L*t ∨ u^m ∣ L*(t+d)) → u < (10^n+1)*L^2) →
    t*(t+d) ≠ u^m*v^n

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a381464_c2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 p q r t d l w z A B hp pq hq qr _ ap re _ _ _ _ hd hd9 _ _
    _ _ _ _ _ _ _ _ _ _ _ qe rwz te de
  have prod : t*(t+d) = q*r^2 := by rw [de,te,qe,rwz]; ring
  obtain ⟨u,v,i,hu,uv,vc,sv,hq',hr'⟩ := origin p q hp pq ap
  obtain ⟨ep,upper⟩ := powers p q r t d u v i re hq' hr' prod uv
  have vb := splitBig q r t d u v _ _ hq qr hd hd9 prod upper ep
  have big := (tenth q r t d hq qr hd hd9 prod).2.trans_le upper
  by_cases low : i ≤ 1
  · have pair : (q=v ∧ r=u*v) ∨ (q=u*v ∧ r=u*v^2) := by
      rw [re,hr']
      interval_cases i
      · left; exact ⟨by simpa using hq',by simp⟩
      · right; exact ⟨by simpa using hq',by simp [Nat.fib_add_two]⟩
    have mn : (Nat.fib (i+3)=2 ∧ Nat.fib (i+4)=3) ∨
        (Nat.fib (i+3)=3 ∧ Nat.fib (i+4)=5) := by interval_cases i <;> decide
    have small := scalar u v t d _ _ uv vc hd9 ep big mn
    have ub := smaller u v q r t d _ _ hu uv vc sv pair hq prod hd hd9 ep small
    have lowbound := hq.trans_eq hq'
    interval_cases i
    · exact h1 u v t d hu uv vc (by simpa using lowbound) hd hd9 ub vb small ep
    · exact h2 u v t d hu uv vc (by simpa using lowbound) hd hd9 ub vb small ep
  have hi : 2 ≤ i := by omega
  obtain ⟨hm,mn,nm⟩ := indices i hi
  have scale : ∀ L : ℕ, 1 ≤ L →
      (u^Nat.fib (i+3) ∣ L*t ∨ u^Nat.fib (i+3) ∣ L*(t+d)) →
      u < (10^Nat.fib (i+4)+1)*L^2 := by
    intro L hL hf
    rcases hf with h | h
    · exact deepBound u v t d t _ _ L hu uv sv vc hd9 (Or.inl rfl) hm mn nm ep big hL h
    · exact deepBound u v t d (t+d) _ _ L hu uv sv vc hd9 (Or.inr rfl) hm mn nm ep big hL h
  by_cases ub : ∀ P e : ℕ, P.Prime → u ≠ P^e
  · exact h4 u v t d i hi hu uv vc sv (hq.trans_eq hq') hd hd9 ub vb scale ep
  push Not at ub
  obtain ⟨P,e,pr,up⟩ := ub
  have key : P^(e*Nat.fib (i+3)) ∣ t*(t+d) := by rw [ep,up,pow_mul]; exact dvd_mul_right _ _
  obtain ⟨L,hL,le,exc,dv⟩ := concentrate _ _ t d pr hd key
  rw [pow_mul,← up] at dv
  have b := scale L hL dv
  refine h3 u v t d i hi hu uv vc sv (hq.trans_eq hq') hd hd9 vb P e pr up
    (b.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le.trans hd9) 2))) ?_ ep
  rcases exc with rfl|h
  · right; simpa using b
  · exact Or.inl h

end OMA.R_oeis_a381464_c2_R1_H1_R1_H2_R1
