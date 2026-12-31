import OMAStatements.S_mo_331060

namespace OMA.S_mo_331060

theorem triple_example : Good {2, 5, 13} := by
  constructor
  · simp
  · intro x hx y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact ⟨3, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨8, rfl⟩

private lemma edge {S : Finset ℕ} (h : Good S) {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hlt : a < b) :
    ∃ r : ℤ, 0 < r ∧ r^2 + 1 = (a : ℤ) * b := by
  obtain ⟨r, hr⟩ := h.2 a ha b hb hlt.ne
  have hab : 1 < a * b := lt_of_lt_of_le (lt_of_le_of_lt (h.1 a ha) hlt)
    (Nat.le_mul_of_pos_left b (h.1 a ha))
  have he : r^2 + 1 = a * b := by rw [sq, ← hr, Nat.sub_add_cancel hab.le]
  have hp : 0 < r := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
  exact ⟨r, by exact_mod_cast hp, by exact_mod_cast he⟩

theorem lower_bound : 3 ∈ {n : ℕ | ∃ s : Finset ℕ, s.card = n ∧ Good s} :=
  ⟨{2, 5, 13}, by decide, triple_example⟩

end OMA.S_mo_331060

namespace DNegOne

/- C 和 U 分别是 (t + √(t²+1))^i 的两个整数系数。V 和 W 取偶数次幂。 -/
private def C (t : ℤ) (i : ℕ) : ℤ := ((⟨t,1⟩ : ℤ√(t^2+1)) ^ i).re
private def U (t : ℤ) (i : ℕ) : ℤ := ((⟨t,1⟩ : ℤ√(t^2+1)) ^ i).im
private abbrev V (t : ℤ) (i : ℕ) := C t (2*i)
private abbrev W (t : ℤ) (i : ℕ) := U t (2*i)

private lemma cz (t : ℤ) : C t 0 = 1 := by simp [C]
private lemma uz (t : ℤ) : U t 0 = 0 := by simp [U]
private lemma ca (t : ℤ) (i j : ℕ) :
    C t (i+j) = C t i*C t j + (t^2+1)*U t i*U t j := by
  simp only [C,U,pow_add,Zsqrtd.re_mul]
private lemma ua (t : ℤ) (i j : ℕ) :
    U t (i+j) = C t i*U t j + C t j*U t i := by
  simp only [C,U,pow_add,Zsqrtd.im_mul]; ring
private lemma cs (t : ℤ) (i : ℕ) :
    C t (i+1) = t*C t i + (t^2+1)*U t i := by
  rw [ca]; simp [C,U,mul_comm]
private lemma us (t : ℤ) (i : ℕ) :
    U t (i+1) = C t i + t*U t i := by
  rw [ua]; simp [C,U]
private lemma vs (t : ℤ) (i : ℕ) :
    V t (i+1) = (2*t^2+1)*V t i + (t^2+1)*(2*t)*W t i := by
  unfold V W
  rw [Nat.mul_succ, cs, us, cs]; ring
private lemma ws (t : ℤ) (i : ℕ) :
    W t (i+1) = (2*t^2+1)*W t i + 2*t*V t i := by
  unfold V W
  rw [Nat.mul_succ, us, us, cs]; ring
private lemma cu_norm (t : ℤ) (i : ℕ) :
    C t i ^ 2 - (t^2+1)*U t i ^ 2 = (-1)^i := by
  induction i with
  | zero => simp [cz,uz]
  | succ i ih =>
    rw [cs,us,pow_succ (-1)]
    linear_combination -ih

private lemma vw_norm (t : ℤ) (i : ℕ) :
    V t i ^ 2 - (t^2+1)*W t i ^ 2 = 1 := by
  unfold V W
  rw [cu_norm,pow_mul]; norm_num

private lemma vd (t : ℤ) (i : ℕ) : V t i = 2*C t i^2 - (-1)^i := by
  unfold V
  rw [two_mul,ca]
  linear_combination -(cu_norm t i)
private lemma wd (t : ℤ) (i : ℕ) : W t i = 2*C t i*U t i := by
  unfold W
  rw [two_mul,ua]; ring

private lemma cu_pos {t : ℤ} (ht : 0 < t) (i : ℕ) : 0 < C t i ∧ 0 ≤ U t i := by
  induction i with
  | zero => simp [cz,uz]
  | succ i ih =>
    obtain ⟨h,k⟩ := ih
    rw [cs,us]
    constructor <;> positivity
private lemma cp {t : ℤ} (ht : 0 < t) (i : ℕ) : 0 < C t i := (cu_pos ht i).1
private lemma up {t : ℤ} (ht : 0 < t) {i : ℕ} (hi : 0 < i) : 0 < U t i := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨h,k⟩ := cu_pos ht i
    rw [us]; positivity
private lemma cgt {t : ℤ} (ht : 0 < t) {i : ℕ} (hi : 2 ≤ i) : 1 < C t i := by
  cases i with
  | zero => omega
  | succ i =>
    have h := cp ht i
    have k := up ht (show 0 < i by omega)
    rw [cs]
    have : 0 < (t^2+1)*U t i := by positivity
    nlinarith

/- v 用于整数参数，w 用于自然数指数，均表示 2 进赋值。 -/
private abbrev v := padicValInt 2
private abbrev w := padicValNat 2
private lemma vm {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : v (a*b) = v a + v b :=
  padicValInt.mul ha hb
private lemma v2 : v 2 = 1 := by simpa using padicValInt_self (p := 2)
private lemma vq (a : ℤ) : v (a^2) = 2*v a := by
  by_cases h : a = 0
  · simp [h,v]
  rw [sq,vm h h,two_mul]
private lemma vo {a : ℤ} (h : a % 2 = 1) : v a = 0 :=
  padicValInt.eq_zero_of_not_dvd (by norm_num; omega)
private lemma vdiv {a : ℤ} (ha : a ≠ 0) (n : ℕ) : (2:ℤ)^n ∣ a ↔ n ≤ v a := by
  simpa [ha] using padicValInt_dvd_iff (p := 2) n a
private lemma vpos {a : ℤ} (ha : a ≠ 0) : 0 < v a ↔ 2 ∣ a := by
  simpa [Nat.lt_iff_add_one_le] using (vdiv ha 1).symm
private lemma vv {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : v a < v b) :
    v (a+b) = v a := by
  have hn : a+b ≠ 0 := by
    intro e
    have e' : a = -b := by omega
    have : v a = v b := by rw [e']; simp [v,padicValInt]
    omega
  have h1 := (vdiv hn (v a)).mp (dvd_add ((vdiv ha _).mpr le_rfl)
    ((vdiv hb _).mpr h.le))
  by_contra! he
  have h2 := dvd_sub ((vdiv hn (v a+1)).mpr (by omega)) ((vdiv hb (v a+1)).mpr h)
  rw [add_sub_cancel_right] at h2
  have := (vdiv ha _).mp h2
  omega
private lemma vsq (a : ℤ) : v (a^2+1) ≤ 1 := by
  by_contra! h
  have he := (vdiv (by nlinarith : a^2+1 ≠ 0) 2).mpr h
  norm_num at he
  have : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    rw [sq,Int.mul_emod]
    have ha := Int.emod_nonneg a (by decide : (4:ℤ) ≠ 0)
    have hb := Int.emod_lt_of_pos a (by decide : (4:ℤ) > 0)
    interval_cases a % 4 <;> decide
  omega

set_option maxHeartbeats 1200000 in
private lemma vw_odd (t : ℤ) (i : ℕ) :
    (∃ u : ℤ, V t i = 1+2*u) ∧ (∃ u : ℤ, W t i = 2*t*(i+2*u)) := by
  induction i with
  | zero => simp [V,W,cz,uz]
  | succ i ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    rw [vs,ws,ha,hb]
    push_cast
    constructor
    · exact ⟨a+t^2*(1+2*a)+2*t^2*(t^2+1)*(i+2*b), by ring⟩
    · exact ⟨b+t^2*(i+2*b)+a,by ring⟩

set_option maxHeartbeats 1200000 in
private lemma valW {t : ℤ} (ht : 0 < t) {i : ℕ} (hi : 0 < i) :
    v (W t i) = 1 + v t + w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨j,rfl⟩ := he
      rw [← two_mul]
      have hj : 0 < j := by omega
      have hd : W t (2*j) = 2*V t j*W t j := wd t (2*j)
      obtain ⟨l,hl⟩ := (vw_odd t j).1
      have hV := cp ht (2*j)
      have hW := up ht (show 0 < 2*j by omega)
      have hv : v (V t j) = 0 := vo (by omega)
      rw [hd,vm (mul_ne_zero (by decide) hV.ne') hW.ne',vm (by decide) hV.ne',
        v2,hv,ih j (by omega) hj]
      unfold w; rw [padicValNat.mul (by decide : 2 ≠ 0) hj.ne',padicValNat_self]
      omega
    · obtain ⟨l,hl⟩ := (vw_odd t i).2
      have hio := Nat.odd_iff.mp ho
      have hh : ((i:ℤ)+2*l)%2=1 := by omega
      have hv : w i = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hl,vm (by positivity) (by omega),vm (by decide) ht.ne',v2,vo hh,hv]

set_option maxHeartbeats 1200000 in
private lemma valV {t : ℤ} (ht : 0 < t) {i : ℕ} (hi : 0 < i) (htw : 0 < v t + w i) :
    v (V t i - 1) = 1 + v (t^2+1) + 2*(v t + w i) := by
  have hV : 1 < V t i := cgt ht (by omega)
  have hW : 0 < W t i := up ht (by omega)
  have hprod : (V t i-1)*(V t i+1)=(t^2+1)*W t i^2 := by
    linarith [vw_norm t i]
  have he := congrArg v hprod
  rw [vm (by omega) (by omega),vm (by positivity) (by positivity),vq,valW ht hi] at he
  have hplus : v (V t i+1) = 1 := by
    have htwo : 2 ∣ V t i+1 := by obtain ⟨l,hl⟩ := (vw_odd t i).1; omega
    have hlt := (vpos (show V t i+1 ≠ 0 by omega)).mpr htwo
    by_contra! h
    have hh := (vdiv (show V t i+1 ≠ 0 by omega) 2).mpr (by omega)
    norm_num at hh
    by_cases hi' : w i = 0
    · have hodd : Odd i := Nat.odd_iff.mpr (by
        have : ¬ 2 ∣ i := by
          intro hd; have : 1 ≤ w i := one_le_padicValNat_of_dvd hi.ne' hd; omega
        omega)
      have hv := vd t i
      rw [hodd.neg_one_pow] at hv
      by_cases ht' : 2 ∣ t
      · have := (vpos ht.ne').mpr ht'
        have hC : 2 ∣ C t i := by
          obtain ⟨j,rfl⟩ := hodd
          rw [cs]
          exact dvd_add (dvd_mul_of_dvd_left ht' _) (dvd_mul_of_dvd_right
            (show 2 ∣ W t j by obtain ⟨l,hl⟩ := (vw_odd t j).2; rw [hl]; ring_nf; omega) _)
        obtain ⟨q,hq⟩ := hC
        rw [hq] at hv
        ring_nf at hv
        omega
      · have ht0 : v t = 0 := vo (by omega)
        omega
    · obtain ⟨j,hj⟩ := (padicValNat_dvd_iff_le (p:=2) (n:=1) hi.ne').mpr (show 1 ≤ w i by omega)
      norm_num at hj
      have hv := vd t i
      rw [hj,show (-1:ℤ)^(2*j)=1 by rw [pow_mul]; norm_num] at hv
      rw [hj] at hh
      obtain ⟨l,hl⟩ := (vw_odd t j).1
      change C t (2*j) = _ at hl
      rw [hl] at hv
      rw [hv] at hh
      ring_nf at hh
      omega
  omega

private lemma split_sq {a b c : ℤ} (ha : 0 ≤ a) (h : a*b=c^2)
    (hc : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ a → (p:ℤ) ∣ b → False) :
    ∃ u : ℤ, a = u^2 := by
  have hg : Nat.Coprime a.natAbs b.natAbs := Nat.coprime_of_dvd fun p hp h1 h2 =>
    hc p hp (Int.natCast_dvd.mpr h1) (Int.natCast_dvd.mpr h2)
  have hu : IsUnit (gcd a.natAbs b.natAbs) := by
    change IsUnit (Nat.gcd _ _)
    rw [hg.gcd_eq_one]; exact isUnit_one
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_pow] at he
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hu he
  exact ⟨d, by rw [← Int.natAbs_of_nonneg ha,hd]; push_cast; rfl⟩

set_option maxHeartbeats 1200000 in
private lemma no_four {u b : ℤ} (h : (u^2)^2 - 2*b^2 = 1) : u^2 = 1 := by
  have ho : u%2 = 1 := by
    by_contra! hn
    obtain ⟨k,hk⟩ : 2 ∣ u := by omega
    rw [hk] at h; ring_nf at h; omega
  obtain ⟨k,hk⟩ : 4 ∣ u^2-1 := by
    obtain ⟨j,hj⟩ := Int.odd_iff.mpr ho
    exact ⟨j^2+j,by rw [hj]; ring⟩
  have hb : 2 ∣ b := by
    have he : b^2 = 4*k*(2*k+1) := by nlinarith
    by_contra hn
    obtain ⟨j,hj⟩ := Int.odd_iff.mpr (show b%2=1 by omega)
    rw [hj] at he; ring_nf at he; omega
  obtain ⟨m,hm⟩ := hb
  have hk0 : 0 ≤ k := by nlinarith
  have he : k*(2*k+1) = m^2 := by
    rw [hm,show u^2 = 4*k+1 by omega] at h; nlinarith
  obtain ⟨z,hz⟩ := split_sq hk0 he (by
    intro p hp hp1 hp2
    have hd := dvd_sub hp2 (dvd_mul_of_dvd_right hp1 2)
    rw [add_sub_cancel_left] at hd
    exact hp.not_dvd_one (Int.natCast_dvd.mp hd))
  have hh : (u-2*z)*(u+2*z) = 1 := by nlinarith
  have hd : u-2*z ∣ (1:ℤ) := ⟨_,hh.symm⟩
  have hu : (u-2*z).natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr hd
  have hu1 := Nat.eq_one_of_dvd_one hu
  have h2 : u-2*z = 1 ∨ u-2*z = -1 := by omega
  rcases h2 with h1|h1 <;> rw [h1] at hh <;> have : z = 0 := by omega
  all_goals nlinarith

set_option maxHeartbeats 1200000 in
private lemma pell2 (x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y)
    (h : x^2-2*y^2=1 ∨ x^2-2*y^2= -1) :
    ∃ n : ℕ, x = C 1 n ∧ y = U 1 n := by
  induction y using Int.strongRec (m := 0) generalizing x with
  | lt y hlt => omega
  | ge y hn ih =>
    by_cases h0 : y = 0
    · exact ⟨0,by rw [cz]; rcases h with h|h <;> nlinarith, by rw [uz,h0]⟩
    have h1 : y ≤ x := by rcases h with h|h <;> nlinarith
    have h2 : x < 2*y := by
      have h3 : 1 ≤ y := by omega
      rcases h with h|h <;> nlinarith [show 1 ≤ y^2 by nlinarith]
    obtain ⟨n,he,hf⟩ := ih (x-y) (by omega) (2*y-x) (by omega) (by omega)
      (by rcases h with h|h
          · right; nlinarith
          · left; nlinarith)
    exact ⟨n+1,by rw [cs,← he,← hf]; ring,by rw [us,← he,← hf]; ring⟩

/- 若 x² = 8y⁴ − 8y² + 1，则 (x, 2y²−1) 解负 Pell 方程。
将奇数指数拆成相邻的两个指数，y² 就分解为两个互素的因子。 -/
set_option maxHeartbeats 1200000 in
private lemma no_quartic {x y : ℤ} (hx : 0 < x) (hy : 1 < y)
    (h : x^2 = 8*y^4-8*y^2+1) : False := by
  have he : x^2 - 2*(2*y^2-1)^2 = -1 := by linarith
  obtain ⟨n,hn,hu⟩ := pell2 x (2*y^2-1) hx (by nlinarith) (Or.inr he)
  have hs := cu_norm 1 n
  rw [← hn,← hu] at hs
  rcases Nat.even_or_odd n with hn'|⟨j,rfl⟩
  · rw [hn'.neg_one_pow] at hs; linarith
  rw [two_mul j] at hu
  have had : U 1 (j+j+1) = C 1 j*U 1 (j+1)+C 1 (j+1)*U 1 j := by rw [add_assoc,ua]
  have hsu : C 1 j*U 1 (j+1)-C 1 (j+1)*U 1 j = (-1)^j := by
    rw [us,cs]; linarith [cu_norm 1 j]
  obtain ⟨i,l,hi,heq,hd⟩ : ∃ i l : ℕ, Even i ∧ C 1 i*U 1 l=y^2 ∧
      C 1 i*U 1 l-C 1 l*U 1 i=1 ∧ ((i=j ∧ l=j+1) ∨ (i=j+1 ∧ l=j)) := by
    rcases Nat.even_or_odd j with h1|h1
    · rw [h1.neg_one_pow] at hsu
      exact ⟨j,j+1,h1,by linarith,hsu,Or.inl ⟨rfl,rfl⟩⟩
    · rw [h1.neg_one_pow] at hsu
      exact ⟨j+1,j,h1.add_one,by linarith,by linarith,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu'⟩ := split_sq (cp (by decide : (0:ℤ)<1) i).le heq (by
    intro p hp h1 h2
    have h3 : (p:ℤ) ∣ U 1 i := by
      rcases hd.2 with ⟨hi',hl'⟩|⟨hi',hl'⟩
      · rw [hi'] at h1 ⊢
        rw [hl',us,one_mul] at h2
        exact (dvd_add_right h1).mp h2
      · rw [hi',cs] at h1
        rw [hl'] at h2
        rw [hi',us]
        rw [one_mul] at h1
        exact dvd_add ((dvd_add_left (dvd_mul_of_dvd_right h2 _)).mp h1)
          (dvd_mul_of_dvd_right h2 _)
    have ht' := dvd_sub (dvd_mul_of_dvd_left h1 (U 1 l)) (dvd_mul_of_dvd_right h3 (C 1 l))
    have hn1 := hd.1
    rw [hn1] at ht'
    exact hp.not_dvd_one (Int.natCast_dvd.mp ht'))
  have hn2 := cu_norm 1 i
  rw [hi.neg_one_pow,hu'] at hn2
  norm_num at hn2
  have hm := no_four hn2
  have h0 : i = 0 := by
    by_contra hn0
    have := cgt (by decide : (0:ℤ)<1) (show 2 ≤ i by have := Nat.even_iff.mp hi; omega)
    omega
  have hj : j = 0 := by rcases hd.2 with h|h <;> omega
  rw [hj] at hu
  norm_num [us,cz,uz] at hu
  nlinarith

private lemma vrec (t : ℤ) (i : ℕ) :
    V t (i+2) = 2*(2*t^2+1)*V t (i+1) - V t i := by
  rw [vs,vs,ws]; ring

/- 在特征 p 的域中，V t i 是互逆的两个根的 i 次幂之和的一半。 -/
set_option maxHeartbeats 1200000 in
private lemma trace_pow {F : Type} [Field F] {a b : F} (t : ℤ)
    (hs : a+b = 2*(2*(t:F)^2+1)) (hp : a*b=1) (i : ℕ) :
    a^i + b^i = 2*(V t i : F) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [V,cz]; ring
  | one => rw [show V t 1 = 2*t^2+1 by rw [vs]; simp [V,W,cz,uz]]; simpa using hs
  | more i hi hj =>
    rw [vrec]; push_cast
    calc
      _ = (a+b)*(a^(i+1)+b^(i+1))-a*b*(a^i+b^i) := by ring
      _ = _ := by rw [hi,hj,hp,hs]; ring

private lemma sign_pow {F : Type} [Field F] {a b : F} (t : ℤ)
    (hs : a+b = 2*(2*(t:F)^2+1)) (hp : a*b=1) {i : ℕ}
    {e : F} (he : e^2=1) (hi : (V t i:F) = e) : a^i=e := by
  have hu := trace_pow t hs hp i
  rw [hi] at hu
  have ht : a^i*b^i=1 := by rw [← mul_pow,hp,one_pow]
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination a^i*hu - ht + he

set_option maxHeartbeats 1200000 in
private lemma vporder {F : Type} [Field F] {a : F} (hne : (-1:F) ≠ 1)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a^i = -1) (g : a^j = 1) :
    w i < w j := by
  obtain ⟨u,m,hm,eu⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨l,n,hn,el⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have ex (k b : ℕ) (hb : Odd b) : w (2^k*b) = k := by
    have hz : w b = 0 := padicValNat.eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hb; omega)
    unfold w at *
    rw [padicValNat.mul (by positivity) (by have := Nat.odd_iff.mp hb; omega),
      padicValNat.prime_pow,hz,add_zero]
  rw [eu,el,ex u m hm,ex l n hn]
  by_contra! hle
  apply hne
  calc
    _ = (a^i)^n := by rw [h,hn.neg_one_pow]
    _ = (a^j)^(2^(u-l)*m) := by
      rw [← pow_mul,← pow_mul,eu,el]
      have he : 2^u = 2^l * (2:ℕ)^(u-l) := by rw [← pow_add,Nat.add_sub_of_le hle]
      rw [he]; congr 1; ring
    _ = 1 := by rw [g,one_pow]

private lemma wdouble {i : ℕ} (hi : 0 < i) : w (2*i) = 1+w i := by
  unfold w; rw [padicValNat.mul (by decide : 2 ≠ 0) hi.ne',padicValNat_self]

private abbrev K (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

set_option maxHeartbeats 1200000 in
private lemma root_data (p : ℕ) [Fact p.Prime] (t : ℤ) :
    ∃ a b : K p, a+b=2*(2*(t:K p)^2+1) ∧ a*b=1 ∧ (a^p=a ∨ a^p=b) := by
  let d := 2*t^2+1
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d:K p)^2-1) (by decide : 0 < 2)
  refine ⟨d+z,d-z,?_,?_,?_⟩
  · dsimp [d]; push_cast; ring
  · linear_combination -hz
  · have hcast (x : ℤ) : (x:K p)^p = (x:K p) := by
      rw [← frobenius_def, map_intCast]
    have he : (z^p)^2=z^2 := by
      rw [← pow_mul,mul_comm p, pow_mul,hz]
      have hc := hcast (d^2-1)
      push_cast at hc; exact hc
    rw [add_pow_char,hcast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · left; rw [h]
    · right; rw [h,sub_eq_add_neg]

private lemma two_ne (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 2) : (-1:K p) ≠ 1 := by
  intro he
  have hz : ((2:ℕ) : K p)=0 := by push_cast; linear_combination -he
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff (K p) p _).mp hz))

private lemma diff_rank {p : ℕ} [Fact p.Prime] (h : p ≠ 2)
    {t s : ℤ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (ht : (t:K p)^2 = (s:K p)^2) (h1 : (V t k:K p) = -1)
    (h2 : (V s n:K p) = -1) : w k = w n := by
  obtain ⟨a,b,hx,hy,_⟩ := root_data p t
  have h3 := sign_pow t hx hy (by ring : (-1:K p)^2=1) h1
  rw [ht] at hx
  have h4 := sign_pow s hx hy (by ring : (-1:K p)^2=1) h2
  have hg := vporder (two_ne p h) hk (show 0 < 2*n by omega) h3
    (by rw [mul_comm 2,pow_mul,h4]; ring)
  have hf := vporder (two_ne p h) hn (show 0 < 2*k by omega) h4
    (by rw [mul_comm 2,pow_mul,h3]; ring)
  rw [wdouble hn] at hg
  rw [wdouble hk] at hf
  omega

private lemma sign_rank {p : ℕ} [Fact p.Prime] (h : p ≠ 2)
    {t s : ℤ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (ht : (t:K p)^2 = (s:K p)^2) (h1 : (V t k:K p) = -1)
    (h2 : (V s n:K p) = 1) : w k < w n := by
  obtain ⟨a,b,hx,hy,_⟩ := root_data p t
  have h3 := sign_pow t hx hy (by ring : (-1:K p)^2=1) h1
  rw [ht] at hx
  exact vporder (two_ne p h) hk hn h3 (sign_pow s hx hy (by ring : (1:K p)^2=1) h2)

/- 若 V s n ≡ −1，则根的 n 次幂为 −1。Frobenius 固定或交换两个根，
故 2^(w n + 1) 整除 p−1 或 p+1，另一个因子也为偶数。 -/
set_option maxHeartbeats 1200000 in
private lemma prime_cong {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2)
    {s : ℤ} {n : ℕ} (hn : 0 < n) (h1 : (V s n:K p) = -1) :
    (2:ℤ)^(w n + 2) ∣ (p:ℤ)^2-1 := by
  obtain ⟨a,b,hx,hy,hh⟩ := root_data p s
  have h3 := sign_pow s hx hy (by ring : (-1:K p)^2=1) h1
  have hp1 := hp.out.one_lt
  have ho := hp.out.eq_two_or_odd.resolve_left h
  have hdiv (j : ℕ) (hj : 0 < j) (hg : a^j=1) : (2:ℤ)^(w n+1) ∣ j := by
    have hd : (2:ℕ)^(w n+1) ∣ j := (padicValNat_dvd_iff_le hj.ne').mpr
      (vporder (two_ne p h) hn hj h3 hg)
    exact_mod_cast hd
  rw [show (p:ℤ)^2-1 = (p-1:ℤ)*(p+1) by ring,pow_succ]
  rcases hh with hh|hh
  · have h4 : a^(p-1)=1 := by
      apply mul_right_cancel₀ (show a ≠ 0 by intro e; rw [e,zero_mul] at hy; exact zero_ne_one hy)
      rw [← pow_succ,Nat.sub_add_cancel (by omega),hh,one_mul]
    have hd := hdiv (p-1) (by omega) h4
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hd
    exact mul_dvd_mul hd (by omega)
  · have hd := hdiv (p+1) (by omega) (by rw [pow_succ,hh,mul_comm,hy])
    push_cast at hd
    rw [mul_comm ((2:ℤ)^(w n+1))]
    exact mul_dvd_mul (by omega) hd

set_option maxHeartbeats 1200000 in
private lemma all_cong {M : ℤ} (hm : 0 < M) (l : ℕ)
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → (2:ℤ)^l ∣ (p:ℤ)^2-1) :
    (2:ℤ)^l ∣ M^2-1 := by
  have hd (n : ℕ) (hn : n ≠ 0) (hd : (n:ℤ) ∣ M) : (2:ℤ)^l ∣ (n:ℤ)^2-1 := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => simp
    | prime p hp => exact h p hp hd
    | mul a b ha hb =>
      push_cast at hd ⊢
      have h1 := ha (by intro e; simp [e] at hn) (dvd_trans (dvd_mul_right _ _) hd)
      have h2 := hb (by intro e; simp [e] at hn) (dvd_trans (dvd_mul_left _ _) hd)
      rw [show ((a:ℤ)*b)^2-1 = (b:ℤ)^2*(a^2-1)+((b:ℤ)^2-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right h1 ((b:ℤ)^2)) h2
  simpa [Int.natAbs_of_nonneg hm.le] using
    hd M.natAbs (by omega) (by rw [Int.natAbs_of_nonneg hm.le])

private lemma odd_part {a : ℤ} (ha : 0 < a) :
    ∃ b : ℤ, a = 2^v a*b ∧ b%2=1 := by
  obtain ⟨b,hb⟩ := (vdiv ha.ne' (v a)).mpr le_rfl
  refine ⟨b,hb,?_⟩
  by_contra! hn
  obtain ⟨q,hq⟩ : 2 ∣ b := by omega
  have h2 := (vdiv ha.ne' (v a+1)).mp ⟨q,by rw [pow_succ,mul_assoc,← hq]; exact hb⟩
  omega

private lemma sqmod (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [sq,Int.mul_emod]
  have ha := Int.emod_nonneg a (by decide : (4:ℤ) ≠ 0)
  have hb := Int.emod_lt_of_pos a (by decide : (4:ℤ) > 0)
  interval_cases a % 4 <;> decide

set_option maxHeartbeats 1200000 in
private lemma vne {r s t : ℤ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : t^2+1=(r^2+1)*(s^2+1)) : v r ≠ v s := by
  intro hv
  obtain ⟨a,ha,ha'⟩ := odd_part hr
  obtain ⟨b,hb,hb'⟩ := odd_part hs
  rw [← hv] at hb
  let q : ℤ := 2^v r
  have h : t^2=q^2*(a^2+b^2+q^2*a^2*b^2) := by
    have h0 : t^2=r^2+s^2+r^2*s^2 := by linarith
    rw [h0,ha,hb]; unfold q; ring
  have hd : (2:ℤ)^(2*v r) ∣ t^2 := ⟨_,by rw [mul_comm 2,pow_mul]; exact h⟩
  have hv' := (vdiv (by positivity : t^2 ≠ 0) _).mp hd
  rw [vq] at hv'
  obtain ⟨u,hu⟩ := (vdiv ht.ne' (v r)).mpr (by omega)
  change t = q*u at hu
  rw [hu,mul_pow] at h
  have heq := mul_left_cancel₀ (by unfold q; positivity : q^2 ≠ 0) h
  have ha2 : a^2%4=1 := by obtain ⟨x,hx⟩ := Int.odd_iff.mpr ha'; rw [hx]; ring_nf; omega
  have hb2 : b^2%4=1 := by obtain ⟨x,hx⟩ := Int.odd_iff.mpr hb'; rw [hx]; ring_nf; omega
  have hu2 := sqmod u
  rw [heq,Int.add_emod,Int.mul_emod,Int.mul_emod (q^2),ha2,hb2,Int.add_emod (a^2),ha2,hb2] at hu2
  rcases sqmod q with hq|hq <;> rw [hq] at hu2 <;> norm_num at hu2

private lemma val_t {r s t : ℤ} (hr : 0 < r) (hs : 0 < s)
    (he : t^2+1=(r^2+1)*(s^2+1)) (hv : v s < v r) : v t = v s := by
  have h : v (s^2) < v (r^2*(s^2+1)) := by
    rw [vm (by positivity) (by positivity),vq,vq]; omega
  have hh := vv (by positivity) (by positivity) h
  rw [show s^2+r^2*(s^2+1) = t^2 by linarith,vq,vq] at hh; omega

private lemma val_delta {r s : ℤ} (hr : 0 < r) (hs : 0 < s)
    (hv : v s < v r) : v (s^2-r^2) = 2*v s := by
  have hn : v (-(r^2))=2*v r := by rw [← vq]; simp [v,padicValInt]
  rw [sub_eq_add_neg,vv (by positivity) (by simp;omega) (by rw [hn,vq];omega),vq]

set_option maxHeartbeats 1200000 in
private lemma val_sum {r s : ℤ} (hr : 0 < r) (hs : 0 < s) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < v r + w m) (hb : 0 < v s + w n) :
    v (V r m+V s n)=1 := by
  have hm' : 1 < V r m := cgt hr (by omega)
  have hn' : 1 < V s n := cgt hs (by omega)
  have h1 := (vdiv (show V r m-1 ≠ 0 by omega) 2).mpr (by rw [valV hr hm ha];omega)
  have h2 := (vdiv (show V s n-1 ≠ 0 by omega) 2).mpr (by rw [valV hs hn hb];omega)
  have h3 := vdiv (show V r m+V s n ≠ 0 by omega) 2
  have h4 := vpos (show V r m+V s n ≠ 0 by omega)
  norm_num at h1 h2 h3; omega

private lemma evenw {m : ℕ} (hm : 0 < m) : Even m ↔ 0 < w m := by
  rw [even_iff_two_dvd]
  simpa [Nat.lt_iff_add_one_le] using (padicValNat_dvd_iff_le (p:=2) (n:=1) hm.ne')

private lemma cmod {t : ℤ} {k : ℕ} (he : Even k)
    {p : ℕ} [Fact p.Prime] (hp : (p:ℤ) ∣ C t k) :
    p ≠ 2 ∧ (V t k:K p) = -1 ∧ (W t k:K p) = 0 := by
  have hz := (CharP.intCast_eq_zero_iff (K p) p _).mpr hp
  refine ⟨?_,?_,?_⟩
  · intro e; subst p
    obtain ⟨j,hj⟩ := he
    rw [← two_mul] at hj
    obtain ⟨l,hl⟩ := (vw_odd t j).1
    change C t (2*j) = _ at hl
    rw [hj,hl] at hp
    norm_num at hp
  · rw [vd,he.neg_one_pow]; push_cast; rw [hz]; ring
  · rw [wd]; push_cast; rw [hz]; ring

set_option maxHeartbeats 1200000 in
private lemma no_square_C {t : ℤ} (ht : 0 < t) {k : ℕ} (hk : 0 < k)
    (hk8 : 3 ≤ w k) {u : ℤ} (hu : C t k=u^2) : False := by
  obtain ⟨i,hi⟩ := (padicValNat_dvd_iff_le (p:=2) (n:=3) hk.ne').mpr hk8
  change k = 8*i at hi
  have hp : 1 < C t (2*i) := cgt ht (by omega)
  have h1 : C t (4*i) = 2*C t (2*i)^2-1 := by
    have hh := vd t (2*i)
    rw [pow_mul (-1:ℤ)] at hh
    change C t (2*(2*i)) = _ at hh
    rw [show 2*(2*i)=4*i by omega] at hh
    norm_num at hh; exact hh
  have h2 := vd t (4*i)
  change C t (2*(4*i)) = _ at h2
  rw [show 2*(4*i)=k by omega,hu,h1,pow_mul (-1 : ℤ)] at h2
  norm_num at h2
  have h3 := cp ht k
  rw [hu] at h3
  exact no_quartic (show 0 < |u| by exact abs_pos.mpr (by intro e; rw [e] at h3; norm_num at h3)) hp (by rw [sq_abs]; linarith)

private lemma not_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {t : ℤ} {k : ℕ} (hk : 0 < k) (hc : (V t k:K p) = -1)
    (ht : (t:K p)^2 = 0) : False := by
  have h1 : (V t 1:K p) = 1 := by
    rw [show V t 1 = 2*t^2+1 by rw [vs]; simp [V,W,cz,uz]]
    push_cast; rw [ht]; ring
  have h := sign_rank hp hk (by decide : 0 < 1) rfl hc h1
  simp [w] at h

/- 正号分支中，w k 至少为 3 且大于 w m 和 w n。比较模素数的指数，
排除 C t k 与 x² 的另一个因子有公共素因子，于是 C t k 必为平方。 -/
set_option maxHeartbeats 1200000 in
private lemma plus_branch {r s t x : ℤ} {m n k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hrs : r < s) (he : t^2+1=(r^2+1)*(s^2+1))
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hy : r*V r m = r*V t k+s*(r^2+1)*W t k)
    (hz : s*V s n = s*V t k+r*(s^2+1)*W t k)
    (hx1 : x = r*W r m) (hx2 : x = s*W s n)
    (hval : v x = v r + (1+v r+w m))
    (hval' : v x = v s + (1+v s+w n))
    (hvs : v (V r m+V s n)=1)
    (hdiff : v r ≠ v s) : False := by
  have hw := up ht (show 0 < 2*k by omega)
  have h0 := cp hr (2*m)
  have h1 := cp hs (2*n)
  have hrel : r*s*W t k*(V r m + V s n)=x^2 := by
    have h2 : r*s*(V r m-V s n)=(s^2-r^2)*W t k := by
      linear_combination s*hy - r*hz
    have h3 : r^2*(V r m^2-1) = (r^2+1)*x^2 := by
      rw [hx1]; linear_combination r^2*vw_norm r m
    have h4 : s^2*(V s n^2-1) = (s^2+1)*x^2 := by
      rw [hx2]; linear_combination s^2*vw_norm s n
    apply mul_left_cancel₀ (show s^2-r^2 ≠ 0 by nlinarith)
    linear_combination s^2*h3 - r^2*h4 - r*s*(V r m + V s n)*h2
  have hvalk := congrArg v hrel
  rw [vm (mul_ne_zero (by positivity) hw.ne') (add_pos h0 h1).ne',
    vm (by positivity) hw.ne',vm hr.ne' hs.ne',valW ht hk,hvs,vq] at hvalk
  have hks : 3 ≤ w k ∧ w k ≠ w m ∧ w k ≠ w n := by
    rcases lt_or_gt_of_ne hdiff with h|h
    · have := val_t hs hr (by rw [he,mul_comm]) h; omega
    · have := val_t hr hs he h; omega
  have hke := (evenw hk).mpr (by omega)
  have hfac : C t k * (2*U t k*((s^2*(r^2+1)+r^2*(s^2+1))*W t k+
      2*r*s*V t k))=x^2 := by
    have hn1 := vw_norm t k
    rw [he] at hn1
    have hn2 : (s*V s n)^2-s^2=(s^2+1)*x^2 := by
      rw [hx2]; linear_combination s^2*vw_norm s n
    rw [hz] at hn2
    have hh : W t k*((s^2*(r^2+1)+r^2*(s^2+1))*W t k+2*r*s*V t k)=x^2 := by
      apply mul_left_cancel₀ (show s^2+1 ≠ 0 by positivity)
      linear_combination hn2 - s^2*hn1
    rw [← hh]; rw [wd]; ring
  obtain ⟨u,hu⟩ := split_sq (cp ht k).le hfac (by
    intro p hp hp1 hp2
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨hp',hc,hw0⟩ := cmod hke hp1
    have cast := (CharP.intCast_eq_zero_iff (K p) p _).mpr hp2
    have hu0 : (U t k:K p) ≠ 0 := by
      intro e
      have hh := congrArg (fun z : ℤ => (z:K p)) (cu_norm t k)
      rw [hke.neg_one_pow] at hh
      push_cast at hh
      rw [e,(CharP.intCast_eq_zero_iff (K p) p _).mpr hp1] at hh
      norm_num at hh
    have htwo : (2:K p) ≠ 0 := by
      intro H; apply two_ne p hp'; linear_combination -H
    push_cast at cast
    simp [hw0,hc,htwo,hu0] at cast
    have hh := congrArg (fun z : ℤ => (z:K p)) he
    push_cast at hh
    rcases cast with h|h
    · have ht' : (t:K p)^2=(s:K p)^2 := by rw [h] at hh; linear_combination hh
      have hs' : (s:K p) ≠ 0 := by
        intro h2
        exact not_zero p hp' hk hc (ht'.trans (by rw [h2]; ring))
      have hz' := congrArg (fun z : ℤ => (z:K p)) hz
      push_cast at hz'
      rw [hw0,hc] at hz'
      exact hks.2.2 (diff_rank hp' hk hn ht' hc (mul_left_cancel₀ hs' (by linear_combination hz')))
    · have ht' : (t:K p)^2=(r:K p)^2 := by rw [h] at hh; linear_combination hh
      have hr' : (r:K p) ≠ 0 := fun h2 => not_zero p hp' hk hc (ht'.trans (by rw [h2]; ring))
      have hy' := congrArg (fun z : ℤ => (z:K p)) hy
      push_cast at hy'
      rw [hw0,hc] at hy'
      exact hks.2.1 (diff_rank hp' hk hm ht' hc (mul_left_cancel₀ hr' (by linear_combination hy'))))
  exact no_square_C ht hk hks.1 hu

/- 负号分支中，每个整除 C t k 的素数都整除 V s n + 1。
这使 C t k 的平方减一所含的因子 2 的个数超过其范数等式允许的上界。 -/
set_option maxHeartbeats 1200000 in
private lemma minus_branch {r s t x : ℤ} {m n k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hrs : r < s) (he : t^2+1=(r^2+1)*(s^2+1))
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hy : r*V r m = -r*V t k+s*(r^2+1)*W t k)
    (hz : s*V s n = s*V t k-r*(s^2+1)*W t k)
    (hval : v x = v r + (1+v r+w m))
    (hval' : v x = v s + (1+v s+w n))
    (hvs : v (V r m+V s n)=1)
    (hdiff : v r ≠ v s)
    (hpar : (-1:ℤ)^m = -(-1)^k) (hnk : (-1:ℤ)^n = (-1)^k) : False := by
  have hw : 0 < W t k := up ht (by omega)
  have h0 := cp hr (2*m)
  have h1 := cp hs (2*n)
  have hrel : (s^2-r^2)*W t k = r*s*(V r m+V s n) := by
    linear_combination -s*hy - r*hz
  have hv := congrArg v hrel
  rw [vm (by nlinarith) hw.ne',valW ht hk,vm (by positivity) (add_pos h0 h1).ne',
    vm hr.ne' hs.ne',hvs] at hv
  have hke : Even k := by
    rcases Nat.even_or_odd k with hev|hod
    · exact hev
    have hn0 : w n = 0 := by
      by_contra! H
      rw [((evenw hn).mpr (by omega)).neg_one_pow,hod.neg_one_pow] at hnk; omega
    have hk0 : w k = 0 := by
      by_contra! H
      have e := (evenw hk).mpr (by omega)
      exact (Nat.not_even_iff_odd.mpr hod) e
    have hlt : v r < v s := by omega
    have hvt := val_t hs hr (by rw [he,mul_comm]) hlt
    have hd : v (s^2-r^2) = 2*v r := by
      rw [← val_delta hs hr hlt,show s^2-r^2 = -(r^2-s^2) by ring]
      unfold v padicValInt; rw [Int.natAbs_neg]
    have ht' : 0 < v t := by omega
    have hg : v (s^2+1) = 0 := by
      obtain ⟨l,hl⟩ := (vpos hs.ne').mp (by omega)
      apply vo; rw [hl]; ring_nf; omega
    have hv1 : 1 < V s n := cgt hs (by omega)
    have hv2 : 1 < V t k := cgt ht (by omega)
    have h2 := (vdiv (show V s n-1 ≠ 0 by omega) 2).mpr
      (by rw [valV hs hn (by omega)];omega)
    have h3 := (vdiv (show V t k-1 ≠ 0 by omega) 2).mpr
      (by rw [valV ht hk (by omega)];omega)
    have h4 : s*(V t k-V s n) = r*(s^2+1)*W t k := by linarith
    have h5 : 0 < V t k-V s n := by
      have : 0 < s*(V t k-V s n) := by rw [h4]; positivity
      exact pos_of_mul_pos_right this hs.le
    have h6 := (vdiv h5.ne' 2).mp (by norm_num at h2 h3 ⊢;omega)
    have h7 := congrArg v h4
    rw [vm hs.ne' h5.ne',vm (by positivity) hw.ne',vm hr.ne' (by positivity),valW ht hk] at h7
    omega
  have hm0 : w m = 0 := by
    by_contra! H
    rw [((evenw hm).mpr (by omega)).neg_one_pow,hke.neg_one_pow] at hpar; omega
  have hlt : v s < v r := by omega
  have hd := val_delta hr hs hlt
  have hvt := val_t hr hs he hlt
  have hwk := (evenw hk).mp hke
  have hdiv : (2:ℤ)^(w n+2) ∣ C t k^2-1 := by
    apply all_cong (cp ht k)
    intro p hp hp1
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨hp',hc,hw0⟩ := cmod hke hp1
    have hs' : (s:K p) ≠ 0 := by
      intro h
      have hh := congrArg (fun z : ℤ => (z:K p)) he
      push_cast at hh
      have ht' : (t:K p)^2=(r:K p)^2 := by rw [h] at hh; linear_combination hh
      have hr' : (r:K p) ≠ 0 := fun h2 => not_zero p hp' hk hc (ht'.trans (by rw [h2]; ring))
      have hy' := congrArg (fun z : ℤ => (z:K p)) hy
      push_cast at hy'
      rw [hw0,hc] at hy'
      have hY : (V r m:K p)=1 := mul_left_cancel₀ hr' (by linear_combination hy')
      have := sign_rank hp' hk hm ht' hc hY
      omega
    have hz' := congrArg (fun z : ℤ => (z:K p)) hz
    push_cast at hz'
    rw [hw0,hc] at hz'
    exact prime_cong hp' hn (show (V s n:K p) = -1 from
      mul_left_cancel₀ hs' (by linear_combination hz'))
  have hn1 : C t k^2-1=(t^2+1)*U t k^2 := by
    have hhh := cu_norm t k
    rw [hke.neg_one_pow] at hhh; linarith
  rw [hn1] at hdiv
  have hu := up ht hk
  have hc := cp ht k
  have h2 := (vdiv (show (t^2+1)*U t k^2 ≠ 0 by positivity) _).mp hdiv
  rw [vm (by positivity) (by positivity),vq] at h2
  have h3 := valW ht hk
  rw [wd,vm (by positivity) hu.ne',vm (by decide) hc.ne',v2] at h3
  have := vsq t
  omega

set_option maxHeartbeats 1200000 in
private lemma pell_bound {a c t x z : ℤ} (ha : 0 < a) (hc : a < c)
    (ht : 0 < t) (htc : t^2+1 = a*c) (h : c*x^2-a*z^2 = a-c)
    (hz : c ≤ z) (hx : 0 ≤ x) : t*z < c*x := by
  have he : (c*x)^2 - (t*z)^2 = z^2-c^2+a*c := by
    linear_combination c*h - z^2*htc
  have hg : 0 < z^2-c^2+a*c := by nlinarith
  have hp : 0 ≤ c*x := mul_nonneg (by omega) hx
  have hq : 0 < t*z := mul_pos ht (by omega)
  nlinarith

/- 对 c x² − a z² = a − c 反复乘以 (t − √(ac))²，把 z 降到开区间 (0,c) 内。 -/
set_option maxHeartbeats 1200000 in
private lemma descend {a c t : ℤ} (ha : 0 < a) (hc : a < c)
    (ht : 0 < t) (htc : t^2+1 = a*c)
    (x z : ℤ) (hz : 0 < z) (h : c*x^2-a*z^2 = a-c) (hx : c ≤ z → 0 ≤ x) :
    ∃ (i : ℕ) (u q : ℤ), 0 < q ∧ q < c ∧ c*u^2-a*q^2 = a-c ∧
      z = q*V t i+c*u*W t i ∧ x = u*V t i+a*q*W t i := by
  induction z using Int.strongRec (m := 1) generalizing x with
  | lt z hl => omega
  | ge z hz' ih =>
    by_cases hcz : z < c
    · exact ⟨0,x,z,hz,hcz,h,by simp [V,W,cz,uz],by simp [V,W,cz,uz]⟩
    have he := hx (by omega)
    have hp := pell_bound ha hc ht htc h (by omega) he
    let A := 2*t^2+1
    let B := 2*t
    have hnorm : A^2-a*c*B^2=1 := by
      dsimp [A,B]
      linear_combination 4*t^2*htc
    let q := A*z-c*B*x
    let u := A*x-a*B*z
    have hq : 0 < q := by
      have hi : q*(A*z+c*B*x) = z^2+c*(c-a)*B^2 := by
        dsimp [q]
        linear_combination z^2*hnorm - c*B^2*h
      have hc' : 0 < c := by omega
      have h1 : 0 < A := by unfold A; positivity
      have h2 : 0 < B := by unfold B; positivity
      have hg : 0 < c-a := by omega
      have h3 : 0 < q*(A*z+c*B*x) := by rw [hi]; positivity
      exact pos_of_mul_pos_left h3 (by positivity)
    have hlt : q < z := by
      unfold q A B
      nlinarith [mul_pos ht (sub_pos.mpr hp)]
    have hq' : c*u^2-a*q^2 = a-c := by
      dsimp [q,u]
      linear_combination (c*x^2-a*z^2)*hnorm + h
    have ez : z=A*q+c*B*u := by
      dsimp [q,u]
      linear_combination -z*hnorm
    have ex : x=A*u+a*B*q := by
      dsimp [q,u]
      linear_combination -x*hnorm
    have hu : c ≤ q → 0 ≤ u := by
      intro h0
      by_contra! hh
      have hp' := pell_bound ha hc ht htc (x := -u) (by rw [neg_sq]; exact hq') h0 (by omega)
      unfold A B at ez
      nlinarith [mul_pos ht (sub_pos.mpr hp')]
    obtain ⟨i,l,r,hr,hr',hh,h1,h2⟩ := ih q hlt u hq hq' hu
    refine ⟨i+1,l,r,hr,hr',hh,?_,?_⟩
    · rw [ez,h1,h2,vs,ws,htc]
      dsimp [A,B]; ring
    · rw [ex,h1,h2,vs,ws,htc]
      dsimp [A,B]; ring

private lemma small_res {a c t : ℤ} (htc : t^2+1=a*c) (i : ℕ) :
    (2*c) ∣ V t i-(-1)^i := by
  induction i with
  | zero => simp [V,cz]
  | succ i ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨a*V t i+a*t*W t i-q,?_⟩
    rw [vs,pow_succ (-1)]
    linear_combination (2*V t i+2*t*W t i)*htc - hq

private lemma residue {a c t z q u : ℤ} (htc : t^2+1=a*c) (i : ℕ)
    (hz : z=q*V t i+c*u*W t i) : 2*c ∣ z-q*(-1)^i := by
  obtain ⟨l,hl⟩ := small_res htc i
  obtain ⟨j,hj⟩ := (vw_odd t i).2
  exact ⟨q*l+u*t*(i+2*j),by rw [hz,hj]; linear_combination q*hl⟩

set_option maxHeartbeats 1200000 in
private lemma same_res {z c q r : ℤ} {i j : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hq' : q < c) (hr' : r < c)
    (hi : 2*c ∣ z-q*(-1)^i) (hj : 2*c ∣ z-r*(-1)^j) :
    q=r ∧ (-1:ℤ)^i=(-1)^j := by
  have hsign (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
    rcases Nat.even_or_odd n with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hd := dvd_sub hi hj
  rcases hsign i with h|h <;> rcases hsign j with k|k <;>
    rw [h,k] at hd ⊢ <;> norm_num at hd ⊢ <;>
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega) <;> omega

private lemma common {r s t x : ℤ} {m n : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : t^2+1=(r^2+1)*(s^2+1))
    (hm : 0 < m) (hn : 0 < n)
    (hx1 : x = r*W r m) (hx2 : x = s*W s n) :
    v x = v r + (1+v r+w m) ∧ v x = v s + (1+v s+w n) ∧
      v (V r m+V s n)=1 ∧ v r ≠ v s := by
  have h1 : v x = v r + (1+v r+w m) := by
    rw [hx1,vm hr.ne' (up hr (show 0 < 2*m by omega)).ne',valW hr hm]
  have h2 : v x = v s + (1+v s+w n) := by
    rw [hx2,vm hs.ne' (up hs (show 0 < 2*n by omega)).ne',valW hs hn]
  have hd := vne hr hs ht he
  exact ⟨h1,h2,val_sum hr hs hm hn (by omega) (by omega),hd⟩

private lemma indices {t c z u q : ℤ} {i : ℕ}
    (h : z = q*V t i+c*u*W t i)
    (hz : c ≤ z) (hq : q < c) : 0 < i := by
  by_contra! hh
  have hi : i=0 := by omega
  simp [hi,V,W,cz,uz] at h
  omega

set_option maxHeartbeats 1200000 in
private lemma at_one {b c r s t x y l : ℤ} {n k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hbc : b < c)
    (hb : r^2+1=b) (hc : s^2+1=c) (htc : t^2+1=b*c)
    (hx : 0 < x) (hy : b ≤ y)
    (he : b*x^2-1*y^2=1-b)
    (hn : 0 < n) (hk : 0 < k) (hnk : (-1:ℤ)^n = (-1)^k)
    (hx2 : x = s*W s n)
    (hz2 : s*V s n=s*V t k+c*l*W t k)
    (hy2 : y=l*V t k+b*s*W t k) (hl : l^2+1=b) : False := by
  have hrs : r < s := by nlinarith
  have hb' : r^2+1=1*b := by omega
  have hbr : r < b := by nlinarith
  have hbt : t^2+1=c*b := by rw [htc,mul_comm]
  have hb1 : 1 < b := by omega
  obtain ⟨m,w0,q,hq,hq',heq,hym,hxm⟩ :=
    descend (by decide : (0:ℤ)<1) hb1 hr hb' x y (by omega) he (fun _ => hx.le)
  have hm := indices hym hy hq'
  have hres := residue hb' m hym
  have hres' := residue hbt k hy2
  have hsame : q=r ∧ (-1:ℤ)^m = (-1)^k ∨ q=r ∧ (-1:ℤ)^m = -(-1)^k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show l^2=r^2 by omega) with h|h
    · rw [h] at hres'
      exact Or.inl (same_res hq hr hq' hbr hres hres')
    · have h3 : 2*b ∣ y-r*(-1)^(k+1) := by
        rw [h] at hres'
        rw [pow_succ]; ring_nf at hres' ⊢; exact hres'
      obtain ⟨e,f⟩ := same_res hq hr hq' hbr hres h3
      exact Or.inr ⟨e,by rw [f,pow_succ];ring⟩
  have eq : q=r := hsame.elim And.left And.left
  subst q
  have hw0 : w0=0 := by
    have : b*w0^2=0 := by linarith
    rcases mul_eq_zero.mp this with h|h <;> nlinarith
  rw [hw0] at hym hxm
  have hx1 : x = r*W r m := by linarith
  have hy1 : y = r*V r m := by linarith
  have ht' : t^2+1=(r^2+1)*(s^2+1) := by rw [hb,hc,htc]
  obtain ⟨h1,h2,h3,h4⟩ := common hr hs ht ht' hm hn hx1 hx2
  rw [hy1] at hy2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show l^2=r^2 by omega) with h|h
  · rw [h] at hz2 hy2
    exact plus_branch hr hs ht hrs ht' hm hn hk
      (by rw [hb]; linarith) (by rw [hc]; linarith) hx1 hx2 h1 h2 h3 h4
  · have hneg : 2*b ∣ y-r*(-1)^(k+1) := by
      rw [h] at hres'
      rw [pow_succ]; ring_nf at hres' ⊢; exact hres'
    have hh := (same_res hr hr hbr hbr hres hneg).2
    rw [h] at hz2 hy2
    exact minus_branch hr hs ht hrs ht' hm hn hk
      (by rw [hb]; linarith) (by rw [hc]; linarith) h1 h2 h3 h4
      (by rw [hh,pow_succ];ring) hnk

private def E (a b : ℤ) : Prop := ∃ t : ℤ, t^2+1=a*b

private lemma sym {a b : ℤ} (h : E a b) : E b a := by
  rw [E,mul_comm b]; exact h

private lemma root {a b : ℤ} (ha : 0 < a) (hab : a < b) (h : E a b) :
    ∃ t : ℤ, 0 < t ∧ a ≤ t ∧ t^2+1=a*b := by
  obtain ⟨z,hz⟩ := h
  have he : |z|^2+1=a*b := by rw [sq_abs,hz]
  have hl : a ≤ |z| := by
    have hn := abs_nonneg z
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ a-1-|z| by omega) (show 0 ≤ a-1+|z| by omega),
      mul_nonneg ha.le (show 0 ≤ b-a-1 by omega)]
  exact ⟨|z|,by omega,hl,he⟩

private lemma diagonal {a : ℤ} (ha : 0 < a) (h : E a a) : a=1 := by
  obtain ⟨z,hz⟩ := h
  have hh : |z|^2+1=a*a := by rw [sq_abs,hz]
  have := abs_nonneg z
  have hlt : |z| < a := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ a-1-|z| by omega) (show 0 ≤ a-1+|z| by omega)]

/- 对最大元 d 作强归纳。两组下降得到的初值由模 2c 的同余唯一确定，
从而给出更小的候选元 e。只有 e = a = 1 时会出现重复元素。 -/
set_option maxHeartbeats 1200000 in
private lemma no_four_elements (a b c d : ℤ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hr' : E a b) (hs' : E a c) (ht' : E b c)
    (hx' : E a d) (hy' : E b d) (hz' : E c d) : False := by
  induction d using Int.strongRec (m:=1) generalizing a b c with
  | lt d hd => omega
  | ge d hd ih =>
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    obtain ⟨r,hr,_,er⟩ := root ha hab hr'
    obtain ⟨s,hs,_,es⟩ := root ha (by omega : a < c) hs'
    obtain ⟨t,ht,_,et⟩ := root hb hbc ht'
    obtain ⟨x,hx,_,ex⟩ := root ha (by omega : a < d) hx'
    obtain ⟨y,hy,hby,ey⟩ := root hb (by omega : b < d) hy'
    obtain ⟨z,hz,hcz,ez⟩ := root hc hcd hz'
    have hax : c*x^2-a*z^2=a-c := by linear_combination c*ex-a*ez
    have hby' : c*y^2-b*z^2=b-c := by linear_combination c*ey-b*ez
    obtain ⟨n,u,q,hq,hqc,hu,ezn,exn⟩ :=
      descend ha (hab.trans hbc) hs es x z hz hax (fun _ => hx.le)
    obtain ⟨k,l,f,hf,hfc,hl,ezk,eyk⟩ :=
      descend hb hbc ht et y z hz hby' (fun _ => hy.le)
    have hn := indices ezn hcz hqc
    have hk := indices ezk hcz hfc
    have hres := residue es n ezn
    obtain ⟨heq,hnk⟩ := same_res hq hf hqc hfc hres (residue et k ezk)
    subst f
    have hds : c ∣ q^2+1 := by
      have hsub : c ∣ z-q*(-1)^n := dvd_trans (dvd_mul_left c 2) hres
      have hmul := dvd_mul_of_dvd_left hsub (z+q*(-1)^n)
      have hh : ((-1:ℤ)^n)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      have hident : q^2+1 = c*d-(z-q*(-1)^n)*(z+q*(-1)^n) := by
        linear_combination ez-q^2*hh
      rw [hident]
      exact dvd_sub (dvd_mul_right _ _) hmul
    obtain ⟨e,eqe⟩ := hds
    have hep : 0 < e := pos_of_mul_pos_right
      (show 0 < c*e by rw [← eqe];positivity) hc.le
    have hec : e < c := by
      by_contra! h
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h), mul_pos (sub_pos.mpr hqc)
        (show 0 < c+q-1 by omega)]
    have he1 : u^2+1=a*e := by
      apply mul_left_cancel₀ hc.ne'
      linear_combination hu+a*eqe
    have he2 : l^2+1=b*e := by
      apply mul_left_cancel₀ hc.ne'
      linear_combination hl+b*eqe
    have hae : E a e := ⟨u,he1⟩
    have hbe : E b e := ⟨l,he2⟩
    have hec' : E e c := sym (show E c e from ⟨q,eqe⟩)
    have ea : e = a := by
      rcases lt_trichotomy e a with h|h|h
      · exact (ih c hcd e a b hep h hab hbc (sym hae) (sym hbe) hr' hec' hs' ht').elim
      · exact h
      rcases lt_trichotomy e b with h'|h'|h'
      · exact (ih c hcd a e b ha h h' hbc hae hr' (sym hbe) hs' hec' ht').elim
      · rw [h'] at hbe
        have := diagonal hb hbe
        omega
      · exact (ih c hcd a b e ha hab h' hec hr' hae hbe hs' ht' hec').elim
    subst e
    have ha1 := diagonal ha hae
    subst a
    have hu0 : u=0 := by nlinarith
    have hqs : q=s := by nlinarith
    subst u
    subst q
    simp only [mul_zero,zero_mul,add_zero,zero_add,one_mul] at ezn exn er es
    rw [ezn] at ezk
    have he : b*x^2-1*y^2=1-b := by linear_combination b*ex-ey
    exact at_one hr hs ht hbc er es et hx hby he hn hk hnk exn ezk eyk (by linarith)

end DNegOne

open OMA.S_mo_331060 in
theorem OMA.solution : type_of% @OMA.S_mo_331060.main := by
  refine ⟨lower_bound, ?_⟩
  rintro n ⟨S, rfl, h⟩
  by_contra! hn
  obtain ⟨T,hT,hcard⟩ := Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ S.card by omega)
  let f := T.orderEmbOfFin hcard
  have hm (i : Fin 4) : f i ∈ S := hT (T.orderEmbOfFin_mem hcard i)
  have he (i j : Fin 4) (hij : i < j) : DNegOne.E (f i) (f j) := by
    obtain ⟨z,_,hz⟩ := OMA.S_mo_331060.edge h (hm i) (hm j) (f.strictMono hij)
    exact ⟨z,hz⟩
  have hf (i j : Fin 4) (hij : i < j) : (f i:ℤ) < f j := by exact_mod_cast f.strictMono hij
  exact DNegOne.no_four_elements (f 0) (f 1) (f 2) (f 3)
    (by exact_mod_cast h.1 (f 0) (hm 0)) (hf 0 1 (by decide)) (hf 1 2 (by decide))
    (hf 2 3 (by decide)) (he 0 1 (by decide)) (he 0 2 (by decide)) (he 1 2 (by decide))
    (he 0 3 (by decide)) (he 1 3 (by decide)) (he 2 3 (by decide))
