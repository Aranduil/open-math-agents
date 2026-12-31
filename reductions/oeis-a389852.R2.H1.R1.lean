import OMAReductions.R_oeis_a389852_R2
import Mathlib

-- Reduction oeis-a389852.R2.H1.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A389852

namespace OMA.R_oeis_a389852_R2_H1_R1

/-- Fixed gap h=1 for n=4 mod 9, h=2 for n=5 mod 9.
First arrange the two small primes, keeping x a unit modulo six. -/
lemma seed (n h : ℤ) (ok : (h=1 ∧ n%9=4) ∨ (h=2 ∧ n%9=5)) :
    ∃ x y z : ℤ, x%2=1 ∧ x%3≠0 ∧ 18∣x^3+y^3+z^3-(z+h)^3-n := by
  rcases ok with ⟨rfl,a⟩|⟨rfl,a⟩
  · by_cases t : n%2=1
    · refine ⟨1,1,1,by decide,by decide,?_⟩
      norm_num; omega
    · refine ⟨1,4,1,by decide,by decide,?_⟩
      norm_num; omega
  · by_cases t : n%2=1
    · refine ⟨5,2,2,by decide,by decide,?_⟩
      norm_num; omega
    · refine ⟨5,5,2,by decide,by decide,?_⟩
      norm_num; omega

lemma combine (m : ℕ) (co : IsCoprime 18 (m:ℤ)) (a b : ℤ) :
    ∃ x : ℤ, x ≡ a [ZMOD 18] ∧ x ≡ b [ZMOD (m:ℤ)] := by
  obtain ⟨u,v,e⟩ := co
  refine ⟨a*v*m+b*u*18,Int.modEq_iff_dvd.mpr ⟨(a-b)*u,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨(b-a)*v,?_⟩⟩
  · linear_combination -a*e
  · linear_combination -b*e

lemma preserve {m x y z a b c h n : ℤ}
    (hx : x ≡ a [ZMOD m]) (hy : y ≡ b [ZMOD m]) (hz : z ≡ c [ZMOD m])
    (hn : m ∣ a^3+b^3+c^3-(c+h)^3-n) :
    m ∣ x^3+y^3+z^3-(z+h)^3-n := by
  have e := (((hx.pow 3).add (hy.pow 3)).add (hz.pow 3)).sub
    ((hz.add (Int.ModEq.refl h)).pow 3)
  exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hn).trans e.symm)

/-- The four-cube equation has a solution modulo every modulus even
with this prescribed gap. Away from six a linear identity suffices. -/
theorem local_fixed (n h : ℤ) (ok : (h=1 ∧ n%9=4) ∨ (h=2 ∧ n%9=5))
    (m : ℕ) (pos : m>0) : ∃ x y z : ℤ, x%2=1 ∧ x%3≠0 ∧
      18*(m:ℤ)∣x^3+y^3+z^3-(z+h)^3-n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases even : 2∣m
    · obtain ⟨k,rfl⟩ := even
      obtain ⟨x,y,z,ox,tx,⟨t,e⟩⟩ := ih k (by omega) (by omega)
      have od : 2∣1-x^2 := by
        rw [sq,Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod,ox]
        decide
      obtain ⟨a,ha⟩ := od
      refine ⟨x-18*k*t,y,z,?_,?_,?_⟩
      · rw [show x-18*k*t=x-18*(k*t) by ring]; omega
      · rw [show x-18*k*t=x-18*(k*t) by ring]; omega
      · refine ⟨t*(a-x^2+27*k*t*x-162*k^2*t^2),?_⟩
        push_cast
        linear_combination e + 18*k*t*ha
    by_cases third : 3∣m
    · obtain ⟨k,rfl⟩ := third
      obtain ⟨x,y,z,ox,tx,⟨t,e⟩⟩ := ih k (by omega) (by omega)
      have od : 3∣1-x^2 := by
        rw [sq,Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod]
        rcases (show x%3=1 ∨ x%3=2 by omega) with f|f <;> rw [f] <;> decide
      obtain ⟨a,ha⟩ := od
      refine ⟨x-6*k*t,y,z,?_,?_,?_⟩
      · rw [show x-6*k*t=x-6*(k*t) by ring]; omega
      · rw [show x-6*k*t=x-6*(k*t) by ring]; omega
      · refine ⟨t*(a+2*k*t*x-4*k^2*t^2),?_⟩
        push_cast
        linear_combination e + 18*k*t*ha
    have co2 := Nat.prime_two.coprime_iff_not_dvd.mpr even
    have co3 := Nat.prime_three.coprime_iff_not_dvd.mpr third
    have co : IsCoprime 18 (m:ℤ) := by
      have C : Nat.Coprime 18 m := co2.mul_left (co3.mul_left co3)
      exact_mod_cast C.isCoprime
    have cf : IsCoprime (6*h) (m:ℤ) := by
      have cf := (co2.mul_left co3).isCoprime
      rcases ok with ⟨rfl,_⟩|⟨rfl,_⟩
      · simpa using cf
      · exact_mod_cast (co2.mul_left co3).mul_left co2 |>.isCoprime
    obtain ⟨u,v,uv⟩ := cf
    let r := n-3*h*(h+1)
    let w := u*r
    have hv : (m:ℤ)∣(w+1+h)^3+(-(w+1))^3+w^3-(w+h)^3-n := by
      refine ⟨-v*r,?_⟩
      unfold w r
      linear_combination (n-3*h*(h+1))*uv
    obtain ⟨a,b,c,oa,ta,sa⟩ := seed n h ok
    obtain ⟨x,xa,xw⟩ := combine m co a (w+1+h)
    obtain ⟨y,yb,yw⟩ := combine m co b (-(w+1))
    obtain ⟨z,zc,zw⟩ := combine m co c w
    have := Int.modEq_iff_dvd.mp xa
    exact ⟨x,y,z,by omega,by omega,
      co.mul_dvd (preserve xa yb zc sa) (preserve xw yw zw hv)⟩

/-- A positive integer in a prescribed class just above a cutoff. -/
lemma next_residue (B r : ℕ) (hb : 0 < B) (a : ℤ) :
    ∃ x : ℕ, r < x ∧ x ≤ r+B ∧ (x:ℤ) ≡ a [ZMOD (B:ℤ)] := by
  let t := a-r-1
  have h0 := Int.emod_nonneg t (show (B:ℤ)≠0 by omega)
  have h1 := Int.emod_lt_of_pos t (show (B:ℤ)>0 by omega)
  refine ⟨r+1+(t%B).toNat,by omega,by omega,?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨t/B,?_⟩
  have := Int.emod_add_mul_ediv t B
  unfold t at *
  omega

lemma cube_round (B R N : ℕ) (hb : 0 < B) (bound : N ≤ R^3) (a : ℤ) :
    ∃ x : ℕ, 0 < x ∧ (x:ℤ) ≡ a [ZMOD (B:ℤ)] ∧ N ≤ x^3 ∧
      x^3 ≤ N + 3*B*(R+B)^2 := by
  let r := Nat.nthRoot 3 N
  have low : r^3 ≤ N := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl
  have le : r ≤ R := by
    by_contra! h
    exact (Nat.not_lt.mpr (low.trans bound)) (Nat.pow_lt_pow_left h (by decide))
  obtain ⟨x,hx,hx',eq⟩ := next_residue B r hb a
  have big : N < x^3 := (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mp hx
  refine ⟨x,by omega,eq,big.le,?_⟩
  calc
    x^3 ≤ (r+B)^3 := Nat.pow_le_pow_left hx' _
    _ ≤ r^3 + 3*B*(r+B)^2 := by
      nlinarith only [Nat.zero_le (r*B^2), Nat.zero_le (B^3)]
    _ ≤ _ := Nat.add_le_add low (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

lemma square_round (B T R h : ℕ) (hb : 0 < B) (ht : 0 < T)
    (hh : h=1 ∨ h=2) (bound : R ≤ 12*B^3*T^6) (a : ℤ) :
    ∃ z : ℕ, 0 < z ∧ (z:ℤ) ≡ a [ZMOD (B:ℤ)] ∧
      R+z^3 ≤ (z+h)^3 ∧ (z+h)^3 ≤ R+z^3+125*B^3*T^3 := by
  let r := Nat.nthRoot 2 (R/(3*h))
  have low : 3*h*r^2 ≤ R :=
    (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < 3*h)).mp ((Nat.le_nthRoot_iff (by decide : 2 ≠ 0 )).mp le_rfl))
  obtain ⟨z,hz,hz',eq⟩ := next_residue B r hb a
  have big : R < 3*h*z^2 :=
    (by rw [mul_comm (3*h)]; exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*h)).mp ((Nat.nthRoot_lt_iff (by decide : 2 ≠ 0)).mp hz))
  have L : 3*r^2 ≤ 12*B^4*T^6 := calc
    _ ≤ 3*h*r^2 := by gcongr; omega
    _ ≤ 12*B^3*T^6 := low.trans bound
    _ ≤ _ := by gcongr; all_goals omega
  have le : r ≤ 2*B^2*T^3 := by
    by_contra! h'
    have := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
    nlinarith only [L,this]
  have B1 : B ≤ B^2*T^3 := by
    exact (Nat.le_self_pow (by decide) B).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have le' : z ≤ 3*B^2*T^3 := by linarith
  refine ⟨z,by omega,eq,?_,?_⟩
  · rcases hh with rfl|rfl <;> nlinarith only [big,Nat.zero_le z]
  have a1 := Nat.mul_le_mul_right B le
  have a2 := Nat.mul_le_mul_right B B1
  have a3 : B^2*T^3 ≤ B^3*T^3 := by gcongr; all_goals omega
  have a4 : 1 ≤ B^3*T^3 := by exact Nat.succ_le_of_lt (by positivity)
  have a5 := Nat.pow_le_pow_left hz' 2
  rcases hh with rfl|rfl <;> nlinarith only [low,a1,a2,a3,a4,a5,le']

/-- An explicit bound on gaps between exact fixed-gap representations
in the progression n modulo B. The exponent on the scale T^9 is 2/9. -/
theorem short_interval (n h B T : ℕ) (hb : 0 < B) (ht : 0 < T) (hn : n ≤ T^9)
    (hh : h=1 ∨ h=2) (a b c : ℤ)
    (hs : (B:ℤ)∣a^3+b^3+c^3-(c+h)^3-n) :
    ∃ e x y z : ℕ, e ≤ 108*B^3*T^2 ∧ B∣e ∧ 0<x ∧ 0<y ∧ 0<z ∧
      n+e+(z+h)^3=x^3+y^3+z^3 := by
  obtain ⟨x,hx,xa,lx,ux⟩ := cube_round B (T^3) n hb (by rwa [← pow_mul]) a
  have B1 : B ≤ B*T^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have T1 : T^3 ≤ B*T^3 := Nat.le_mul_of_pos_left _ hb
  have re : x^3-n ≤ 12*B^3*T^6 := by
    have f : T^3+B ≤ 2*B*T^3 := by linarith
    have g := Nat.mul_le_mul_left (3*B) (Nat.pow_le_pow_left f 2)
    have u : x^3 ≤ n+12*B^3*T^6 := by linarith
    omega
  obtain ⟨z,hz,zc,lz,uz⟩ := square_round B T (x^3-n) h hb ht hh re c
  let R := n+(z+h)^3-(x^3+z^3)
  have r : R ≤ (5*B*T)^3 := by
    have E : (5*B*T)^3 = 125*B^3*T^3 := by ring
    unfold R
    omega
  obtain ⟨y,hy,yb,ly,uy⟩ := cube_round B (5*B*T) R hb r b
  have u : y^3 ≤ R+108*B^3*T^2 := by
    have f : 5*B*T+B ≤ 6*B*T := by linarith [Nat.le_mul_of_pos_right B ht]
    have g := Nat.mul_le_mul_left (3*B) (Nat.pow_le_pow_left f 2)
    linarith
  let e := y^3 - R
  have he : n+e+(z+h)^3=x^3+y^3+z^3 := by unfold e R at *; omega
  refine ⟨e,x,y,z,by unfold e; omega,?_,hx,hy,hz,he⟩
  have k := preserve xa yb zc hs
  zify at he
  have ee : (e:ℤ) = (x:ℤ)^3+(y:ℤ)^3+(z:ℤ)^3-((z:ℤ)+h)^3-n := by linarith
  rw [← ee] at k
  exact_mod_cast k

/-- One-sided approximation within a given congruence class, with
the negative cube only one or two steps above the third positive one. -/
theorem near_fixed (n h m T : ℕ) (hm : 0 < m) (ht : 0 < T) (hn : n ≤ T^9)
    (ok : (h=1 ∧ n%9=4) ∨ (h=2 ∧ n%9=5)) :
    ∃ e x y z : ℕ, e ≤ 108*(18*m)^3*T^2 ∧ 18*m∣e ∧ 0<x ∧ 0<y ∧ 0<z ∧
      n+e+(z+h)^3=x^3+y^3+z^3 := by
  obtain ⟨a,b,c,_,_,hs⟩ := local_fixed n h (by omega) m hm
  exact short_interval n h (18*m) T (by omega) ht hn (by omega) a b c (by push_cast; exact hs)

lemma primitive_step {n k : ℕ} (hn : n%9=4 ∨ n%9=5) (hk : k^3 ∣ n) :
    (n/k^3)%9=4 ∨ (n/k^3)%9=5 := by
  have tab : ∀ a b : Fin 9,
      ((a.val^3*b.val)%9=4 ∨ (a.val^3*b.val)%9=5) → b.val=4 ∨ b.val=5 := by
    decide +kernel
  refine tab ⟨k%9, Nat.mod_lt _ (by decide)⟩
    ⟨n/k^3%9, Nat.mod_lt _ (by decide)⟩ ?_
  change ((k%9)^3*(n/k^3%9))%9=4 ∨ ((k%9)^3*(n/k^3%9))%9=5
  have eq : ((k%9)^3*(n/k^3%9))%9=n%9 := by
    conv => rhs; rw [← Nat.mul_div_cancel' hk]
    simp [Nat.mul_mod,Nat.pow_mod]
  rw [eq]
  exact hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
lemma small : ∀ j : Fin 111, ∀ h : Fin 3, (h.val=1 ∨ h.val=2) →
    let a := ([(1,4,4),
      (80,101,506),
      (1,7,10),
      (11,11,20),
      (1,28,85),
      (8,17,29),
      (1690,3940,148312),
      (5,5,5),
      (13,40,148),
      (113,188,1160),
      (10,10,25),
      (23,29,77),
      (1,4,1),
      (77,212,1289),
      (4,4,4),
      (47,47,185),
      (4,7,10),
      (2,5,2),
      (4,28,85),
      (14,14,29),
      (31,94,535),
      (26,41,119),
      (7,13,28),
      (5,11,14),
      (52,97,592),
      (11,44,119),
      (4,4,1),
      (1085,1205,22460),
      (34,157,1141),
      (293,488,4853),
      (7,7,13),
      (5,23,44),
      (58,67,406),
      (5,8,8),
      (454,1690,40498),
      (8,8,11),
      (7,160,1168),
      (2,215,1286),
      (1,7,7),
      (29,29,89),
      (1,10,16),
      (41,110,482),
      (76,82,574),
      (5,5,2),
      (7,10,19),
      (11,20,38),
      (88,130,979),
      (101,113,641),
      (10,13,31),
      (5,14,20),
      (22,40,157),
      (2,20,35),
      (4,7,7),
      (50,65,257),
      (4,10,16),
      (3380,7880,296624),
      (190,403,4909),
      (17,50,146),
      (13,25,76),
      (11,41,107),
      (22,217,1846),
      (29,458,4001),
      (1,7,4),
      (71,95,449),
      (19,28,97),
      (5,56,170),
      (10,22,61),
      (2,8,5),
      (4,13,25),
      (113,728,8033),
      (16,130,856),
      (26,80,296),
      (76,127,910),
      (146,251,1775),
      (1,7,1),
      (53,149,758),
      (4,7,4),
      (5,20,35),
      (7,7,10),
      (845,1703,30392),
      (13,22,64),
      (320,791,9377),
      (1,19,46),
      (182,284,2195),
      (1,22,58),
      (1025,1334,23981),
      (28,52,232),
      (20,20,50),
      (4,7,1),
      (32,299,2111),
      (1000,1606,41401),
      (5,383,3059),
      (10,25,73),
      (5,8,5),
      (31,43,190),
      (977,1037,18473),
      (4,19,46),
      (335,1970,35783),
      (4,22,58),
      (20,38,101),
      (1,10,13),
      (8,161,833),
      (22,28,103),
      (2,8,2),
      (103,454,5617),
      (2,11,11),
      (10,10,22),
      (23,173,929),
      (10,31,100),
      (8,11,14),
      (85,157,1222),
      (28691,28913,2822168),
      (10,19,49),
      (140,173,1148),
      (7,7,7),
      (23,23,62),
      (7,10,16),
      (8,23,44),
      (28,100,583),
      (8,8,8),
      (13,532,7084),
      (2,17,26),
      (19,25,85),
      (197,239,1883),
      (10,37,130),
      (74,203,1208),
      (34,52,244),
      (167,293,2228),
      (46,61,328),
      (5,8,2),
      (7,13,25),
      (5,11,11),
      (133,142,1318),
      (20,143,698),
      (301,517,7426),
      (8,14,20),
      (13,16,43),
      (11,14,23),
      (7,7,4),
      (35,137,659),
      (25,46,193),
      (98,131,728),
      (91,181,1492),
      (41,155,794),
      (13,28,88),
      (23,194,1103),
      (952,3070,99661),
      (5,17,26),
      (1,10,10),
      (20,23,56),
      (7,7,1),
      (35,47,155),
      (16,19,58),
      (89,1616,26522),
      (61,157,1168),
      (17,17,38),
      (13,46,181),
      (5,50,143),
      (7,19,46),
      (11,11,17),
      (7,22,58),
      (26,125,572),
      (4,10,10),
      (8,20,35),
      (4,13,22),
      (830,1649,29027),
      (37,55,268),
      (62,188,1070),
      (10,13,28),
      (17,20,44),
      (118,142,1225),
      (281,353,3320),
      (4,25,70),
      (5,218,1313),
      (13,19,52),
      (1769,3461,88499),
      (7,10,13),
      (23,62,203),
      (37,91,517),
      (8,8,5),
      (16,799,13039),
      (65,98,449),
      (13,13,34),
      (14,26,56),
      (1,10,7),
      (17,62,200),
      (16,16,49),
      (11,17,29),
      (73,178,1417),
      (2,11,8),
      (10,10,19),
      (125,233,1559),
      (7,16,34),
      (53,92,392),
      (10,16,37),
      (587,587,8210),
      (22,43,172),
      (17,26,59),
      (4,10,7),
      (77,149,791),
      (88,109,811),
      (11,38,95),
      (307,433,6058),
      (23,155,788),
      (28,229,2002),
      (5,14,17),
      (16,28,91),
      (53,401,3281),
      (1,10,4),
      (125,188,1196),
      (25,25,100),
      (5,131,611),
      (100,115,916),
      (38,65,233),
      (58,106,679),
      (8,8,2),
      (196,781,12700),
      (8,11,11),
      (115,163,1396),
      (35,167,884),
      (1,10,1),
      (14,29,65)] : List (ℕ × ℕ × ℕ))[2*j.val+h.val-1]?.getD (0,0,0)
    0<a.1 ∧ 0<a.2.1 ∧ 0<a.2.2 ∧ 9*j.val+3+h.val+(a.2.2+h.val)^3 =
      a.1^3+a.2.1^3+a.2.2^3 := by decide +kernel

lemma initial (n : ℕ) (le : n ≤ 1000) (hn : n%9=4 ∨ n%9=5) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n+(z+(n%9-3))^3=x^3+y^3+z^3 := by
  let j : Fin 111 := ⟨n/9,by omega⟩
  let h : Fin 3 := ⟨n%9-3,by omega⟩
  have ha : h.val=1 ∨ h.val=2 := by dsimp [h]; omega
  have he : 9*j.val+3+h.val=n := by dsimp [j,h]; omega
  have hs := small j h ha
  obtain ⟨a,b,c,e⟩ := hs
  rw [he] at e
  exact ⟨_,_,_,a,b,c,e⟩

/-- A sufficient ternary assertion in the class 4. The equation forces w odd. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000<n → n%9=4 → (∀ k : ℕ, 2≤k → ¬k^3 ∣ n) →
    ∃ x y w : ℕ, 0<x ∧ 0<y ∧ 3≤w ∧ 4*(x^3+y^3)=4*n+1+3*w^2

/-- A sufficient ternary assertion in the class 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000<n → n%9=5 → (∀ k : ℕ, 2≤k → ¬k^3 ∣ n) →
    ∃ x y w : ℕ, 0<x ∧ 0<y ∧ 2≤w ∧ x^3+y^3=n+2+6*w^2

lemma exact_one (n : ℕ) :
    (∃ x y w : ℕ, 0<x ∧ 0<y ∧ 3≤w ∧ 4*(x^3+y^3)=4*n+1+3*w^2) ↔
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n+(z+1)^3=x^3+y^3+z^3 := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,e⟩
    have odd : w%2=1 := by
      have eq : w^2%2=1 := by omega
      rw [sq,Nat.mul_mod] at eq
      by_contra ne
      rw [show w%2=0 by omega] at eq
      contradiction
    obtain ⟨z,hz⟩ : ∃ z, w=2*z+1 := ⟨w/2,by omega⟩
    subst w
    exact ⟨x,y,z,hx,hy,by omega,by linarith⟩
  · rintro ⟨x,y,z,hx,hy,hz,e⟩
    exact ⟨x,y,2*z+1,hx,hy,by omega,by linarith⟩

lemma exact_two (n : ℕ) :
    (∃ x y w : ℕ, 0<x ∧ 0<y ∧ 2≤w ∧ x^3+y^3=n+2+6*w^2) ↔
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n+(z+2)^3=x^3+y^3+z^3 := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,e⟩
    obtain ⟨z,hz⟩ : ∃ z, w=z+1 := ⟨w-1,by omega⟩
    subst w
    exact ⟨x,y,z,hx,hy,by omega,by linarith⟩
  · rintro ⟨x,y,z,hx,hy,hz,e⟩
    exact ⟨x,y,z+1,hx,hy,by omega,by linarith⟩

theorem main : H1 → H2 → OMA.R_oeis_a389852_R2.H1 := by
  intro h1 h2 n pos hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases le : n≤1000
    · obtain ⟨x,y,z,hx,hy,hz,e⟩ := initial n le hn
      exact ⟨z+(n%9-3),x,y,z,by omega,hx,hy,hz,e⟩
    by_cases cf : ∀ k : ℕ, 2≤k → ¬k^3 ∣ n
    · rcases hn with a|a
      · obtain ⟨x,y,z,hx,hy,hz,e⟩ := (exact_one n).mp (h1 n (by omega) a cf)
        exact ⟨z+1,x,y,z,by omega,hx,hy,hz,e⟩
      · obtain ⟨x,y,z,hx,hy,hz,e⟩ := (exact_two n).mp (h2 n (by omega) a cf)
        exact ⟨z+2,x,y,z,by omega,hx,hy,hz,e⟩
    push Not at cf
    obtain ⟨k,hk,dv⟩ := cf
    have gt : 1 < k^3 := Nat.one_lt_pow (by decide) hk
    have small := Nat.div_lt_self pos gt
    have p : 0 < n/k^3 := Nat.div_pos (Nat.le_of_dvd pos dv) (by omega)
    obtain ⟨d,x,y,z,hd,hx,hy,hz,e⟩ := ih _ small p (primitive_step hn dv)
    refine ⟨k*d,k*x,k*y,k*z,by positivity,by positivity,by positivity,by positivity,?_⟩
    linear_combination k^3*e - Nat.mul_div_cancel' dv

end OMA.R_oeis_a389852_R2_H1_R1
