import OMAReductions.R_oeis_a381464_c2_R1_H2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- A381464, crossing with a composite base having several distinct prime factors.
namespace OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1

/-- Assign each prime factor of y to one of the two relatively prime sides. -/
lemma split_base {a b : ℕ} (ab : a.Coprime b) (y : ℕ) (hy : 0 < y) :
    ∃ e f : ℕ, y=e*f ∧ e.Coprime a ∧ f.Coprime b := by
  induction y using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1,1,rfl,Nat.coprime_one_left _,Nat.coprime_one_left _⟩
  | prime p pp =>
    rcases Nat.coprime_or_dvd_of_prime pp a with c|d
    · exact ⟨p,1,(mul_one _).symm,c,Nat.coprime_one_left _⟩
    exact ⟨1,p,(one_mul _).symm,Nat.coprime_one_left _,Nat.Coprime.of_dvd_left d ab⟩
  | mul j k ih jk =>
    obtain ⟨e,f,h,ea,fb⟩ := ih (Nat.pos_of_mul_pos_right hy)
    obtain ⟨u,v,q,ua,vb⟩ := jk (Nat.pos_of_mul_pos_left hy)
    exact ⟨e*u,f*v,by rw [h,q];ring,ea.mul_left ua,fb.mul_left vb⟩

lemma split_power {y n D E : ℕ} (hy : 0 < y) (hd : 0 < D) (_he : 0 < E)
    (ye : y^n = D*E) (ge : D.gcd E ≤ 9) :
    ∃ e f s : ℕ, y=e*f ∧ 0 < s ∧ s ≤ 9 ∧ E ∣ s*e^n ∧ e^n ∣ s*E := by
  let s := D.gcd E
  let a := D/s
  let b := E/s
  have sp : 0 < s := Nat.gcd_pos_of_pos_left _ hd
  have da : D=s*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D E)).symm
  have eb : E=s*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D E)).symm
  have ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd sp
  obtain ⟨e,f,eq,ea,fb⟩ := split_base ab y hy
  have p : e^n*f^n=D*E := by rw [← mul_pow,← eq,ye]
  have b0 : b ∣ e^n :=
    (fb.symm.pow_right n).dvd_of_dvd_mul_right
      (show b ∣ e^n*f^n by rw [p,eb];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have d : e^n ∣ s*E :=
    (ea.pow_left n).dvd_of_dvd_mul_left (show e^n ∣ a*(s*E) by
      rw [← mul_assoc,mul_comm a,← da,← p];exact dvd_mul_right _ _)
  exact ⟨e,f,s,eq,sp,ge,by rw [eb];exact Nat.mul_dvd_mul_left _ b0,d⟩

lemma close_band {x y m n g C D E e B h : ℕ}
    (hx : 2 ≤ x) (hg : 0 < g) (hc : 0 < C) (hd : 0 < D) (_he : 0 < E)
    (hb : 0 < B) (hh : 1 ≤ h) (c9 : g*C ≤ 9) (h9 : h ≤ 9)
    (key : D*y^m+C = B*x^(m+n)) (eq : E*B+h = g*D*x^m)
    (ea : E ≤ 9*e^n) (eb : e^n ≤ 9*E) (hm : 5 ≤ m) (hn : 3 ≤ n) :
    x^(2*m+n) ≤ 18*e^n*y^m ∧ e^n*y^m ≤ 81*x^(2*m+n) := by
  have xp : 0 < x := by omega
  have g9 := (Nat.le_mul_of_pos_right g hc).trans c9
  obtain ⟨Z,hz,z1,z2⟩ := makeZ hd hh hx key eq
  have cE : C*E ≤ 9*D*x^m := by
    calc
      _ ≤ C*(g*D*x^m) := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right E hb).trans (by omega))
      _ = g*C*D*x^m := by ring
      _ ≤ _ := by gcongr
  have loss : 2*Z ≤ x^(2*m+n) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    have p : 32 ≤ x^m := (Nat.pow_le_pow_left hx 5).trans (Nat.pow_le_pow_right xp hm)
    have q : 256 ≤ x^(m+n) := (Nat.pow_le_pow_left hx 8).trans
      (Nat.pow_le_pow_right xp (by omega))
    have a : 32*(h*x^(m+n)) ≤ 9*(D*x^(2*m+n)) := by
      calc
        _ ≤ x^m*(9*x^(m+n)) := Nat.mul_le_mul p (Nat.mul_le_mul_right _ h9)
        _ = 9*x^(2*m+n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd)
    have b : 256*(C*E) ≤ 9*(D*x^(2*m+n)) := by
      calc
        _ ≤ x^(m+n)*(9*D*x^m) := Nat.mul_le_mul q cE
        _ = _ := by ring
    rw [mul_left_comm, z1]
    omega
  constructor
  · have lo := Nat.le_mul_of_pos_left (x^(2*m+n)) hg
    have u : E*y^m ≤ 9*e^n*y^m := Nat.mul_le_mul_right _ ea
    rw [show 18*e^n*y^m = 2*(9*e^n*y^m) by ring]
    omega
  · calc
      _ ≤ 9*E*y^m := Nat.mul_le_mul_right _ eb
      _ ≤ 9*(g*x^(2*m+n)) := by rw [← z2];ring_nf;omega
      _ ≤ 9*(9*x^(2*m+n)) := by gcongr
      _ = _ := by ring

lemma escape {x e y j i : ℕ} (_he : 0 < e) (_hy : 0 < y) (_hx : 2 ≤ x)
    (ji : j ≤ i)
    (start : let m := Nat.fib (j+3)
             let n := Nat.fib (j+2)
             (18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
             (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) :
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+2)
    (18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
    (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n)) := by
  induction i,ji using Nat.le_induction with
  | base => exact start
  | succ i _ ih =>
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+2)
    have f : Nat.fib (i+1+3) = m+n := by
      rw [show i+1+3=i+2+2 by omega,Nat.fib_add_two,add_comm]
    dsimp only
    rw [f,show Nat.fib (i+1+2) = m by rfl]
    have u : 2*(m+n)+m = 3*m+2*n := by omega
    have v : 3*(m+n)+2*m = (2*m+n)+(3*m+2*n) := by omega
    have w : e^(m+n)*y^(m+n+m) = (e^n*y^m)*(e^m*y^(m+n)) := by ring
    simp only [u,v,pow_add x (2*m+n) (3*m+2*n),mul_assoc 18 (e^(m+n)),w]
    change (18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
      (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n)) at ih
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · left
      refine ⟨b,?_⟩
      rw [← mul_assoc,← mul_assoc 18 (e^n)]
      rw [mul_assoc 18] at b
      exact Nat.mul_lt_mul_of_lt_of_lt a (by omega : e^m*y^(m+n) < x^(3*m+2*n))
    · right
      refine ⟨b,?_⟩
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_lt_of_lt a (by omega : x^(3*m+2*n) < e^m*y^(m+n))

lemma powers {i m n x : ℕ} (fm : m = Nat.fib (i+3)) (fn : n = Nat.fib (i+2))
    (hx : 2 ≤ x) (hx2 : m=2 → 4 ≤ x) (hx3 : m=3 → 3 ≤ x) :
    2 ≤ m ∧ 1 ≤ n ∧ n < m ∧ 3*n ≤ 2*m ∧ 16 ≤ x^m := by
  have f : 2 ≤ m ∧ 1 ≤ n ∧ n < m ∧ 3*n ≤ 2*m ∧ 3*m ≤ 5*n+1 := by
    clear hx2 hx3
    subst m n
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i+1+3=i+2+2 by omega,Nat.fib_add_two,show i+1+2=i+3 by omega]
      omega
  refine ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,?_⟩
  by_cases z : m = 2
  · rw [z];exact Nat.pow_le_pow_left (hx2 z) 2
  by_cases t : m = 3
  · rw [t];exact le_trans (by decide : 16 ≤ 3^3) (Nat.pow_le_pow_left (hx3 t) 3)
  exact (Nat.pow_le_pow_left hx 4).trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma rounding {m n x y g C D E B h : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (hg : 0 < g) (hc : 0 < C)
    (hd : 0 < D) (_hb : 0 < B) (hh : 1 ≤ h) (c9 : g*C ≤ 9) (h9 : h ≤ 9)
    (ye : y^n = D*E) (key : D*y^m+C = B*x^(m+n)) (e : E*B+h = g*D*x^m)
    (hm : 2 ≤ m) (_hn : 1 ≤ n) (xp : 16 ≤ x^m) :
    y^(m+n)/(g*x^(2*m+n))+1 = D ∧ D*y^m/x^(m+n)+1 = B ∧
    y^(m+n)+C*E+h*x^(m+n) = D*(g*x^(2*m+n)) ∧ C*E ≤ 9*x^(m+n) := by
  have cc := (Nat.le_mul_of_pos_left C hg).trans c9
  have eq : y^(m+n)+C*E+h*x^(m+n) = D*(g*x^(2*m+n)) := by
    rw [pow_add y,ye]
    linear_combination (norm := ring) E*key + x^(m+n)*e
  obtain ⟨Z,hz,_,z⟩ := makeZ hd hh hx key e
  have ce : C*E ≤ 9*x^(m+n) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x^m by positivity)
    calc
      _ = C*(E*x^m) := by ring
      _ ≤ C*(E*y^m) := by gcongr
      _ ≤ C*(g*x^(2*m+n)) := Nat.mul_le_mul_left _ (by omega)
      _ = g*C*x^(m+n)*x^m := by ring
      _ ≤ _ := by gcongr
  have ly : 25 ≤ y^m := by
    by_cases h5 : 5 ≤ y
    · exact (Nat.pow_le_pow_left h5 2).trans (Nat.pow_le_pow_right (by omega) hm)
    have : x = 2 ∨ x = 3 := by omega
    by_cases a : m = 2
    · rcases this with rfl|rfl <;> subst m <;> norm_num at xp
    by_cases b : m = 3
    · have q : 3 ≤ y := by omega
      subst m
      exact (by decide : 25 ≤ 3^3).trans (Nat.pow_le_pow_left q _)
    exact (by decide : 25 ≤ 3^4).trans ((Nat.pow_le_pow_left (by omega : 3 ≤ y) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have tm : 25*(C*E) ≤ 9*(g*x^(2*m+n)) := by
    calc
      _ = C*(E*25) := by ring
      _ ≤ 9*(E*y^m) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have th : 16*(h*x^(m+n)) ≤ 9*(g*x^(2*m+n)) := by
    calc
      _ ≤ x^m*(9*x^(m+n)) := Nat.mul_le_mul xp (Nat.mul_le_mul_right _ h9)
      _ = 9*x^(2*m+n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hg)
  have div {p q r s : ℕ} (l : p+q = s*r) (a : 0 < q) (b : q < r) : p/r+1=s := by
    have t : 0 < r := by omega
    have up : p/r < s := (Nat.div_lt_iff_lt_mul t).mpr (by omega)
    have dn : s-1 ≤ p/r := by
      apply (Nat.le_div_iff_mul_le t).mpr
      rw [Nat.sub_mul,one_mul];omega
    omega
  have px : 16 ≤ x^(m+n) := xp.trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨div (by rw [← add_assoc];exact eq : y^(m+n)+(C*E+h*x^(m+n)) = D*(g*x^(2*m+n)))
    (by positivity) (by omega),div key hc (by omega),eq,ce⟩

lemma low {i x y g C D E B h m n e f : ℕ}
    (fm : m = Nat.fib (i+3)) (fn : n = Nat.fib (i+2)) (hx : 2 ≤ x)
    (hx2 : m=2 → 4 ≤ x) (hx3 : m=3 → 3 ≤ x) (xy : x < y) (cop : x.Coprime y)
    (hg : 0 < g) (hc : 0 < C) (hd : 0 < D) (he : 0 < E)
    (hb : 0 < B) (hh : 1 ≤ h) (c9 : g*C ≤ 9) (h9 : h ≤ 9)
    (ye : y^n = D*E) (key : D*y^m+C = B*x^(m+n)) (eq : E*B+h = g*D*x^m)
    (lt : y^m < g*C*x^(2*m+n)) (ef : y=e*f) (ea : E ≤ 9*e^n) (eb : e^n ≤ 9*E)
    (dd : y^(m+n)/(g*x^(2*m+n))+1 = D) (bb : D*y^m/x^(m+n)+1 = B)
    (_cap : x ≤ 12) (table : ∃ Y : ℕ, 27*x^8 < (Y+1)^3 ∧
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672) : E*B=670 ∧ g*D*x^m=672 := by
  obtain ⟨Y,bound,tab⟩ := table
  obtain ⟨hm,hn,nm,fr,_⟩ := powers fm fn hx hx2 hx3
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have ep : 0 < e := Nat.pos_of_mul_pos_right (ef ▸ yp : 0 < e*f)
  have fp : 0 < f := Nat.pos_of_mul_pos_left (ef ▸ yp : 0 < e*f)
  have l : y^m < 9*x^(2*m+n) := lt.trans_le (Nat.mul_le_mul_right _ c9)
  have yb : y ≤ Y := by
    have t : (y^3)^m < (27*x^8)^m := by
      calc
        _ = (y^m)^3 := by ring
        _ < (9*x^(2*m+n))^3 := Nat.pow_lt_pow_left l (by decide)
        _ = 9^3*x^((2*m+n)*3) := by rw [mul_pow,pow_mul]
        _ ≤ 27^m*x^(8*m) := Nat.mul_le_mul
          ((by decide : 9^3 ≤ 27^2).trans (Nat.pow_le_pow_right (by decide) hm))
          (Nat.pow_le_pow_right xp (by omega))
        _ = _ := by rw [mul_pow,pow_mul]
    by_contra! bad
    exact t.not_ge (Nat.pow_le_pow_left (bound.le.trans (Nat.pow_le_pow_left bad _)) _)
  have el : e ≤ Y := (Nat.le_mul_of_pos_right e fp).trans (ef.ge.trans yb)
  have fl : f ≤ Y/e := (Nat.le_div_iff_mul_le ep).mpr (by rw [mul_comm,← ef];exact yb)
  have ev := tab ⟨e-1,by omega⟩
  dsimp only at ev
  rw [Nat.sub_add_cancel ep] at ev
  have z := ev ⟨f-1,by omega⟩
  dsimp only at z
  rw [Nat.sub_add_cancel fp,← ef] at z
  obtain ⟨j,cut,chk⟩ := z xy cop
  have ij : i < j.val+2 := by
    by_contra! ji
    have h0 := escape ep yp hx ji cut
    dsimp only at h0
    rw [← fm,← fn] at h0
    have hm5 : 5 ≤ m := by
      rw [fm]
      exact Nat.fib_mono (by omega : 5 ≤ i+3)
    have hn3 : 3 ≤ n := by
      rw [fn]
      exact Nat.fib_mono (by omega : 4 ≤ i+2)
    have q := close_band hx hg hc hd he hb hh c9 h9 key eq ea eb hm5 hn3
    omega
  have test := chk ⟨i,ij⟩
  dsimp only at test
  rw [← fm,← fn] at test
  have g9 := (Nat.le_mul_of_pos_right g hc).trans c9
  have r := test hx2 hx3 l ⟨g-1,by omega⟩
  dsimp only at r
  rw [Nat.sub_add_cancel hg,dd,bb,show y^n/D=E by rw [ye,Nat.mul_div_cancel_left _ hd],
    show B*x^(m+n)-D*y^m=C by omega] at r
  exact r ⟨E,ye⟩ c9 (by omega) (by omega)

/-- At the first depth E determines an interval of width one for D. -/
lemma first_bound {x E D g Z : ℕ} (hx : 13 ≤ x) (hg : 0 < g)
    (hd : 0 < D) (hz : 0 < Z)
    (z1 : D*Z ≤ 18*x^3) (z2 : E*(D*E)^2 + Z = g*x^5) :
    D^2*E^3 < g*x^5 ∧ g*x^5 < (D+1)^2*E^3 := by
  have q : 2*(D*Z) < g*x^5 := by
    calc
      _ ≤ 2*(18*x^3) := Nat.mul_le_mul_left _ z1
      _ = 36*x^3 := by ring
      _ < x^2*x^3 := Nat.mul_lt_mul_of_pos_right
        (lt_of_lt_of_le (by decide : 36 < 13^2) (Nat.pow_le_pow_left hx _)) (by positivity)
      _ = x^5 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ hg
  have dz : D*Z < D^2*E^3 := by
    rw [show D^2*E^3=E*(D*E)^2 by ring]
    have := Nat.le_mul_of_pos_left Z hd
    omega
  have l : Z < D*E^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    exact dz.trans_eq (by ring)
  constructor <;> nlinarith only [z2,l,hz,Nat.zero_le (E^3)]

lemma next_bound {m n x y g D E Z : ℕ} (hx : 13 ≤ x) (xy : x < y)
    (hg : 0 < g) (hd : 0 < D) (hz : 0 < Z)
    (hm : 3 ≤ m) (hn : 2 ≤ n) (ye : y^n = D*E)
    (z1 : D*Z ≤ 18*x^(m+n)) (z2 : E*y^m + Z = g*x^(2*m+n)) :
    E*y^m < g*x^(2*m+n) ∧ g*x^(2*m+n) < E*(y+1)^m := by
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have p : 2*(D*Z) < x^(2*m+n) := by
    calc
      _ ≤ 2*(18*x^(m+n)) := Nat.mul_le_mul_left _ z1
      _ = 36*x^(m+n) := by ring
      _ < x^m*x^(m+n) := Nat.mul_lt_mul_of_pos_right
        (lt_of_lt_of_le (by decide : 36 < 13^3)
          ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right xp hm))) (by positivity)
      _ = x^(2*m+n) := by ring
  have t : x^(2*m+n) < 2*y^(m+n) := by
    have a : x^(2*m+n) ≤ y^(m+n)+D*Z := by
      calc
        _ ≤ D*(g*x^(2*m+n)) := (Nat.le_mul_of_pos_left _ hg).trans
          (Nat.le_mul_of_pos_left _ hd)
        _ = _ := by rw [← z2,pow_add y,ye];ring
    omega
  have cmp : 18*x^(m+n) < 3*y^(m+n-1) := by
    by_cases yx : y ≤ x^2
    · apply Nat.lt_of_mul_lt_mul_right (a := x^2)
      calc
        _ = 18*x^(m+n+2) := by ring
        _ < 3*y^(m+n) := by
          have z : 13*x^(m+n+2) ≤ x^(2*m+n) := by
            calc
              _ ≤ x*x^(m+n+2) := Nat.mul_le_mul_right _ hx
              _ = x^(m+n+3) := by ring
              _ ≤ _ := Nat.pow_le_pow_right xp (by omega)
          omega
        _ = 3*y^(m+n-1)*y := by
          rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m+n)]
        _ ≤ 3*y^(m+n-1)*x^2 := by gcongr
    · have c : 18*x^(m+n) < y^(m+n-1) := by
        calc
          _ < x^2*x^(m+n) := Nat.mul_lt_mul_of_pos_right
            (lt_of_lt_of_le (by decide : 18 < 13^2) (Nat.pow_le_pow_left hx _)) (by positivity)
          _ = x^(m+n+2) := by ring
          _ ≤ x^(2*(m+n-1)) := Nat.pow_le_pow_right xp (by omega)
          _ = (x^2)^(m+n-1) := by rw [pow_mul]
          _ ≤ _ := Nat.pow_le_pow_left (by omega) _
      omega
  have dz : Z < E*(3*y^(m-1)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    apply lt_of_le_of_lt z1
    refine cmp.trans_eq ?_
    rw [← mul_assoc D,← ye,show m+n-1=n+(m-1) by omega,pow_add y n]
    ring
  have step : y^m+3*y^(m-1) ≤ (y+1)^m := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk,show 3+k-1=2+k by omega,pow_add,pow_add,pow_add]
    calc
      _ = (y^3+3*y^2)*y^k := by ring
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
  refine ⟨by omega,?_⟩
  rw [← z2]
  exact (Nat.add_lt_add_left dz _).trans_le
    (by rw [← mul_add];exact Nat.mul_le_mul_left _ step)
/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX2 :
    let x : ℕ := 2
    let Y : ℕ := 19
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX3 :
    let x : ℕ := 3
    let Y : ℕ := 56
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX4 :
    let x : ℕ := 4
    let Y : ℕ := 120
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX5 :
    let x : ℕ := 5
    let Y : ℕ := 219
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX6 :
    let x : ℕ := 6
    let Y : ℕ := 356
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX7 :
    let x : ℕ := 7
    let Y : ℕ := 537
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX8 :
    let x : ℕ := 8
    let Y : ℕ := 768
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX9off0 :
    let x : ℕ := 9
    let Y : ℕ := 1051
    ∀ z : Fin 3, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX9off3 :
    let x : ℕ := 9
    let Y : ℕ := 1051
    ∀ z : Fin 47, let e := z.val + 4
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX9off50 :
    let x : ℕ := 9
    let Y : ℕ := 1051
    ∀ z : Fin 1001, let e := z.val + 51
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

lemma tableX9 :
    let x : ℕ := 9
    let Y : ℕ := 1051
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  intro x Y z
  by_cases h0 : z.val < 3
  · have t := tableX9off0 ⟨z.val-0,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-0+1=z.val+1 by omega] at t
    exact t
  by_cases h3 : z.val < 50
  · have t := tableX9off3 ⟨z.val-3,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-3+4=z.val+1 by omega] at t
    exact t
  by_cases h50 : z.val < 1051
  · have t := tableX9off50 ⟨z.val-50,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-50+51=z.val+1 by omega] at t
    exact t
  exact False.elim (h50 z.isLt)

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX10off0 :
    let x : ℕ := 10
    let Y : ℕ := 1392
    ∀ z : Fin 3, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX10off3 :
    let x : ℕ := 10
    let Y : ℕ := 1392
    ∀ z : Fin 47, let e := z.val + 4
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX10off50 :
    let x : ℕ := 10
    let Y : ℕ := 1392
    ∀ z : Fin 1342, let e := z.val + 51
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

lemma tableX10 :
    let x : ℕ := 10
    let Y : ℕ := 1392
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  intro x Y z
  by_cases h0 : z.val < 3
  · have t := tableX10off0 ⟨z.val-0,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-0+1=z.val+1 by omega] at t
    exact t
  by_cases h3 : z.val < 50
  · have t := tableX10off3 ⟨z.val-3,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-3+4=z.val+1 by omega] at t
    exact t
  by_cases h50 : z.val < 1392
  · have t := tableX10off50 ⟨z.val-50,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-50+51=z.val+1 by omega] at t
    exact t
  exact False.elim (h50 z.isLt)

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off0 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 1, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off1 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 2, let e := z.val + 2
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off3 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 7, let e := z.val + 4
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off10 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 50, let e := z.val + 11
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off60 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 290, let e := z.val + 61
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX11off350 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin 1445, let e := z.val + 351
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

lemma tableX11 :
    let x : ℕ := 11
    let Y : ℕ := 1795
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  intro x Y z
  by_cases h0 : z.val < 1
  · have t := tableX11off0 ⟨z.val-0,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-0+1=z.val+1 by omega] at t
    exact t
  by_cases h1 : z.val < 3
  · have t := tableX11off1 ⟨z.val-1,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-1+2=z.val+1 by omega] at t
    exact t
  by_cases h3 : z.val < 10
  · have t := tableX11off3 ⟨z.val-3,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-3+4=z.val+1 by omega] at t
    exact t
  by_cases h10 : z.val < 60
  · have t := tableX11off10 ⟨z.val-10,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-10+11=z.val+1 by omega] at t
    exact t
  by_cases h60 : z.val < 350
  · have t := tableX11off60 ⟨z.val-60,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-60+61=z.val+1 by omega] at t
    exact t
  by_cases h350 : z.val < 1795
  · have t := tableX11off350 ⟨z.val-350,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-350+351=z.val+1 by omega] at t
    exact t
  exact False.elim (h350 z.isLt)

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off0 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 1, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off1 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 2, let e := z.val + 2
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off3 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 7, let e := z.val + 4
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off10 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 50, let e := z.val + 11
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off60 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 290, let e := z.val + 61
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

/- A certificate consists of a transition index, two inequalities in
the same direction, and checks at the earlier indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma tableX12off350 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin 1914, let e := z.val + 351
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  decide +kernel

lemma tableX12 :
    let x : ℕ := 12
    let Y : ℕ := 2264
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  intro x Y z
  by_cases h0 : z.val < 1
  · have t := tableX12off0 ⟨z.val-0,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-0+1=z.val+1 by omega] at t
    exact t
  by_cases h1 : z.val < 3
  · have t := tableX12off1 ⟨z.val-1,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-1+2=z.val+1 by omega] at t
    exact t
  by_cases h3 : z.val < 10
  · have t := tableX12off3 ⟨z.val-3,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-3+4=z.val+1 by omega] at t
    exact t
  by_cases h10 : z.val < 60
  · have t := tableX12off10 ⟨z.val-10,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-10+11=z.val+1 by omega] at t
    exact t
  by_cases h60 : z.val < 350
  · have t := tableX12off60 ⟨z.val-60,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-60+61=z.val+1 by omega] at t
    exact t
  by_cases h350 : z.val < 2264
  · have t := tableX12off350 ⟨z.val-350,by omega⟩
    dsimp only at t ⊢
    try rw [show z.val-350+351=z.val+1 by omega] at t
    exact t
  exact False.elim (h350 z.isLt)

lemma united {x : ℕ} (hx : 2 ≤ x) (cap : x ≤ 12) :
    ∃ Y : ℕ, 27*x^8 < (Y+1)^3 ∧
    ∀ z : Fin Y, let e := z.val + 1
    ∀ w : Fin (Y/e), let y := e*(w.val+1)
    x < y → x.gcd y = 1 →
    ∃ j : Fin 21,
      let m := Nat.fib (j.val+5)
      let n := Nat.fib (j.val+4)
      ((18*e^n*y^m < x^(2*m+n) ∧ 18*e^m*y^(m+n) < x^(3*m+2*n)) ∨
       (81*x^(2*m+n) < e^n*y^m ∧ 81*x^(3*m+2*n) < e^m*y^(m+n))) ∧
      ∀ i : Fin (j.val+2),
        let a := Nat.fib (i.val+3)
        let b := Nat.fib (i.val+2)
        (a=2 → 4 ≤ x) → (a=3 → 3 ≤ x) → y^a < 9*x^(2*a+b) →
        ∀ G : Fin 9,
          let g := G.val+1
          let D := y^(a+b)/(g*x^(2*a+b))+1
          D ∣ y^b →
          let E := y^b / D
          let B := D*y^a / x^(a+b)+1
          g*(B*x^(a+b)-D*y^a) ≤ 9 → E*B < g*D*x^a → g*D*x^a ≤ E*B+9 →
          E*B = 670 ∧ g*D*x^a = 672 := by
  interval_cases x
  · exact ⟨19,by decide,tableX2⟩
  · exact ⟨56,by decide,tableX3⟩
  · exact ⟨120,by decide,tableX4⟩
  · exact ⟨219,by decide,tableX5⟩
  · exact ⟨356,by decide,tableX6⟩
  · exact ⟨537,by decide,tableX7⟩
  · exact ⟨768,by decide,tableX8⟩
  · exact ⟨1051,by decide,tableX9⟩
  · exact ⟨1392,by decide,tableX10⟩
  · exact ⟨1795,by decide,tableX11⟩
  · exact ⟨2264,by decide,tableX12⟩

/-- The first depth. Once E and g are chosen, there is at most one D
in the displayed interval. The other parameters are then determined. -/
def H1 : Prop :=
  ∀ x g E D : ℕ, 13 ≤ x → 1 ≤ g → g ≤ 9 → 1 ≤ E → E < x^2 → 1 ≤ D →
    D^2*E^3 < g*x^5 → g*x^5 < (D+1)^2*E^3 →
    let y := D*E
    x < y → x.Coprime y →
    let B := D*y^2/x^3+1
    let C := B*x^3-D*y^2
    let h := g*D*x^2-E*B
    0 < C → g*C ≤ 9 → 1 ≤ h → h ≤ 9 → D.Coprime C → D.gcd E ≤ h →
    x ≤ 162*D^4 → x ≤ 162*E^2 → (¬ ∃ P k : ℕ, P.Prime ∧ y=P^k) →
    (∀ l r : ℕ, ((l = E*B ∧ r = h) ∨ (l = g*D*y^2 ∧ r = g*C)) →
      ∀ j : Fin 9, 1 ≤ j.val → l+j.val < l+r →
        let N := l+j.val
        ∃ b : Fin (Nat.sqrt N+1), 2 ≤ b.val ∧ N % b.val = 0 ∧ b.val < N/b.val ∧
          N/b.val < b.val^2 ∧ (N/b.val ≤ b.val+9 ∨ b.val ∣ N/b.val)) → False

/-- Later depths. For fixed x, i and g, enumerate e below x² and
s ≤ 9, a ≤ s². The root interval has at most one possible y. -/
def H2 : Prop :=
  ∀ i x g e s a : ℕ, 1 ≤ i → 13 ≤ x → 1 ≤ g → g ≤ 9 →
    1 ≤ e → e < x^2 → 1 ≤ s → s ≤ 9 → 1 ≤ a → a ≤ s^2 →
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+2)
    let E := a*e^n/s
    s*E = a*e^n → ∀ y : ℕ, E*y^m < g*x^(2*m+n) → g*x^(2*m+n) < E*(y+1)^m →
    e ∣ y → x < y → x.Coprime y →
    let D := y^(m+n)/(g*x^(2*m+n))+1
    y^n = D*E →
    let B := D*y^m/x^(m+n)+1
    let C := B*x^(m+n)-D*y^m
    let h := g*D*x^m-E*B
    0 < C → g*C ≤ 9 → 1 ≤ h → h ≤ 9 → D.Coprime C → D.gcd E ≤ h →
    x ≤ 162*D^4 → x ≤ 162*E^2 → (¬ ∃ P k : ℕ, P.Prime ∧ y=P^k) →
    (∀ l r : ℕ, ((l = E*B ∧ r = h) ∨ (l = g*D*y^m ∧ r = g*C)) →
      ∀ j : Fin 9, 1 ≤ j.val → l+j.val < l+r →
        let N := l+j.val
        ∃ b : Fin (Nat.sqrt N+1), 2 ≤ b.val ∧ N % b.val = 0 ∧ b.val < N/b.val ∧
          N/b.val < b.val^2 ∧ (N/b.val ≤ b.val+9 ∨ b.val ∣ N/b.val)) → False

theorem main : H1 → H2 → OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1.H2 := by
  intro first later i m n x y g C D E B h npp fm fn hx hx2 hx3 xy cop
    hg hc hd he hb c9 hh h9 ye dc ge lt dx ex0 key skip eq
  obtain ⟨hm,hn,nm,_,xp⟩ := powers fm fn hx hx2 hx3
  have yp : 0 < y := by omega
  obtain ⟨e,f,s,ef,hs,sh,es,se⟩ := split_power yp hd he ye (ge.trans h9)
  have ep : 0 < e := Nat.pos_of_mul_pos_right (ef ▸ yp : 0 < e*f)
  have fp : 0 < f := Nat.pos_of_mul_pos_left (ef ▸ yp : 0 < e*f)
  have ea := (Nat.le_of_dvd (by positivity) es).trans (Nat.mul_le_mul_right _ sh)
  have eb := (Nat.le_of_dvd (by positivity) se).trans (Nat.mul_le_mul_right _ sh)
  obtain ⟨dd,bb,_,ce⟩ := rounding hx xy hg hc hd hb hh c9 h9 ye key eq hm hn xp
  by_cases cap : x ≤ 12
  · obtain ⟨l,r⟩ := low fm fn hx hx2 hx3 xy cop hg hc hd he hb hh c9 h9 ye key eq
      lt ef ea eb dd bb cap (united hx cap)
    have h2 : h = 2 := by omega
    have miss := skip 670 2 (Or.inl ⟨l.symm,h2.symm⟩) ⟨1,by decide⟩ (by decide) (by decide)
    exact (by decide +kernel : ¬ ∃ b : Fin (Nat.sqrt 671+1), 2 ≤ b.val ∧ 671 % b.val = 0 ∧
      b.val < 671/b.val ∧ 671/b.val < b.val^2 ∧ (671/b.val ≤ b.val+9 ∨ b.val ∣ 671/b.val)) miss
  have big : 13 ≤ x := by omega
  have g9 := (Nat.le_mul_of_pos_right g hc).trans c9
  have hb' : g*D*x^m-E*B=h := by omega
  have cb : B*x^(m+n)-D*y^m=C := by omega
  obtain ⟨Z,hz,z1,z2⟩ := makeZ hd hh hx key eq
  have dz : D*Z ≤ 18*x^(m+n) := by
    rw [z1]
    have := Nat.mul_le_mul_right (x^(m+n)) h9
    omega
  by_cases base : i = 0
  · subst i
    have m2 : m=2 := fm
    have n1 : n=1 := fn
    subst m2 n1
    rw [pow_one] at ye
    have rr := first_bound (E := E) big hg hd hz dz (by rw [← ye];exact z2)
    have ex : E < x^2 := by
      by_contra! h0
      have lo : g*x^5 ≤ D^2*E^3 := by
        calc
          _ ≤ x*x^5 := Nat.mul_le_mul_right _ (by omega)
          _ = (x^2)^3 := by ring
          _ ≤ E^3 := Nat.pow_le_pow_left h0 _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
      exact rr.1.not_ge lo
    have t := first x g E D big hg g9 he ex hd rr.1 rr.2
    dsimp only at t
    rw [← ye] at t
    have q := t xy cop
    rw [show D*y^2/x^3+1=B from bb,show B*x^3-D*y^2=C from cb,hb'] at q
    exact q hc c9 hh h9 dc ge dx ex0 npp skip
  have m3 : 3 ≤ m := by rw [fm];exact Nat.fib_mono (by omega : 4 ≤ i+3)
  have n2 : 2 ≤ n := by rw [fn];exact Nat.fib_mono (by omega : 3 ≤ i+2)
  obtain ⟨left,right⟩ := next_bound big xy hg hd hz m3 n2 ye dz z2
  have ex : e < x^2 := by
    by_contra! h0
    have ge2 : 81 ≤ x^n :=
      (by decide : 81 ≤ 13^2).trans ((Nat.pow_le_pow_left big _).trans
        (Nat.pow_le_pow_right (by omega) n2))
    have ey : e ≤ y := (Nat.le_mul_of_pos_right e fp).trans_eq ef.symm
    have l : 9*(g*x^(2*m+n)) ≤ 9*(E*y^m) := by
      calc
        _ = (9*g)*x^(2*m+n) := by ring
        _ ≤ x^n*x^(2*m+n) := Nat.mul_le_mul_right _ (by omega)
        _ = (x^2)^(n+m) := by ring
        _ ≤ e^(n+m) := Nat.pow_le_pow_left h0 _
        _ = e^n*e^m := pow_add _ _ _
        _ ≤ (9*E)*y^m := Nat.mul_le_mul eb (Nat.pow_le_pow_left ey _)
        _ = _ := by ring
    omega
  obtain ⟨a,ha⟩ := se
  have apos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ (by positivity : 0 < s*E) : 0 < e^n*a)
  have asq : a ≤ s^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < e^n by positivity)
    rw [← ha]
    exact (Nat.mul_le_mul_left s (Nat.le_of_dvd (by positivity) es)).trans_eq (by ring)
  have sa : s*E=a*e^n := ha.trans (mul_comm _ _)
  have t := later i x g e s a (by omega) big hg g9 ep ex hs sh apos asq
  dsimp only at t
  rw [← fm,← fn,show a*e^n/s=E by rw [← sa,Nat.mul_div_cancel_left _ hs]] at t
  have q := t sa y left right ⟨f,ef⟩ xy cop
  rw [dd,bb,cb,hb'] at q
  exact q ye hc c9 hh h9 dc ge dx ex0 npp skip

end OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1_H2_R1
