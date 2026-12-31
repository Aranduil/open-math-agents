import OMAReductions.R_oeis_a379603_R1_H3_R1_H3_R1

-- Credit: @Dirac-sea1
-- Agent: Codex (GPT-6)

/-!
# Three restricted-digit quadratic equations for A379603

This removes the list recursion and the square digit predicate from the
remaining odd-length sieve. A surviving root gap y has the form 50*z+c.
The three possibilities for c yield three equations in two words z,v
over the same alphabet 0,1,2,3. The constant term includes the carry
from the last two digits of y^2. All powers of ten use the original n.

The low-column idea is related to note 1496953 by manolosake on this
step. Here we derive the three residues modulo 50 directly and retain
the complete upper word using its nine's complement.
In addition, rigidity controls all zero runs at doubled positions.
Source: https://oeis.org/A379603
-/

namespace OMA.R_oeis_a379603_R1_H3_R1_H3_R1_H2_R1

/-- Last two square digits 69. -/
def H1 : Prop := ∀ n z v : ℕ, 10 < n →
  z < 10^n → (∀ i < n, z / 10^i % 10 ≤ 3) →
  (∀ i, 0 < i → i < n → 10^i ≤ z % 10^(2*i)) →
  v < 10^(2*n-1) → (∀ i < 2*n-1, v / 10^i % 10 ≤ 3) →
  ∀ k ∈ ({3,4,23,26} : Finset ℕ), 25*z^2 + 13*z + 2 + v ≠ k * 10^(2*n-1)

/-- Last two square digits 89. -/
def H2 : Prop := ∀ n z v : ℕ, 10 < n →
  z < 10^n → (∀ i < n, z / 10^i % 10 ≤ 3) →
  (∀ i, 0 < i → i < n → 10^i ≤ z % 10^(2*i) ∨ 3*(z % 10^(2*i))+1 = 10^i) →
  v < 10^(2*n-1) → (∀ i < 2*n-1, v / 10^i % 10 ≤ 3) →
  ∀ k ∈ ({3,4,23} : Finset ℕ), 25*z^2 + 17*z + 3 + v ≠ k * 10^(2*n-1)

/-- Last two square digits 96. -/
def H3 : Prop := ∀ n z v : ℕ, 10 < n →
  z < 10^n → (∀ i < n, z / 10^i % 10 ≤ 3) →
  (∀ i, 0 < i → i < n → 10^i ≤ z % 10^(2*i) ∨ 3*(z % 10^(2*i))+1 = 10^i) →
  v < 10^(2*n-1) → (∀ i < 2*n-1, v / 10^i % 10 ≤ 3) →
  25*z^2 + 14*z + 2 + v ≠ 26 * 10^(2*n-1)

theorem column (a b i : ℕ) (h : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self a (10^i) 10, ← Nat.mod_mul_right_div_self b (10^i) 10,
      ← pow_succ]
  exact congrArg (· / 10^i) h

/-- Recover all digit conditions imposed inside the low-to-high fold.
The other interval conditions on each extension may be left arbitrary. -/
private theorem trace (q : ℕ) (p : ℕ → ℕ → Bool) (w : ℕ) :
    let S := fun a : ℕ => 25*(a+q+1)^2
    let step := fun (rs : List ℕ) (i : ℕ) => rs.flatMap fun r =>
      ((List.range 4).map fun d => r+10^i*d).filter fun a =>
        ((i < 2 || 6 ≤ S a / 10^i % 10) && p i a)
    ∀ a ∈ (List.range w).foldl step [0],
      a < 10^w ∧ (∀ i < w, a / 10^i % 10 ≤ 3) ∧
      (∀ i, 2 ≤ i → i < w → 6 ≤ S a / 10^i % 10) := by
  extract_lets S step
  induction w with
  | zero => simp
  | succ w ih =>
    intro a ha
    rw [List.range_succ, List.foldl_append] at ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨hm, hp⟩ := List.mem_filter.mp ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨small, hi, lo⟩ := ih r hr
    have lt := List.mem_range.mp hd
    have same (i : ℕ) (h : i < w) : r+10^w*d ≡ r [MOD 10^(i+1)] := by
      apply Nat.ModEq.of_dvd (pow_dvd_pow _ h)
      simp [Nat.ModEq]
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ]
      have b := Nat.mul_le_mul_left (10^w) (show d ≤ 3 by omega)
      omega
    · intro i hw
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hw) with rfl | h
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt small]
        omega
      · rw [column _ _ i (same i h)]
        exact hi _ h
    · intro i h2 hw
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hw) with rfl | h
      · have u := (Bool.and_eq_true _ _).mp hp
        simpa [show ¬ i < 2 by omega] using u.1
      · have eq : S (r+10^w*d) ≡ S r [MOD 10^(i+1)] :=
          ((((same i h).add_right q).add_right 1).pow 2).mul_left 25
        rw [column _ _ i eq]
        exact lo _ h2 h

private theorem threes {w a b : ℕ} (h : 3*(a+b)+1 = 10^w)
    (ha : ∀ i < w, a / 10^i % 10 ≤ 3) {i : ℕ} (hi : i < w) :
    b / 10^i % 10 ≤ 3 := by
  induction i generalizing w a b with
  | zero =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      have f := ha 0 (by omega)
      simp only [pow_zero, Nat.div_one] at f ⊢
      omega
  | succ i ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      have f := ha 0 (by omega)
      simp only [pow_zero, Nat.div_one] at f
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih (w := w) (a := a/10) (by omega) _ (by omega)
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact ha _ (by omega)

private theorem tail {w D : ℕ} (hd : ∀ i < w, D / 10^i % 10 ≤ 3)
    (j : ℕ) (hj : j ≤ w) : 3*(D % 10^j)+1 ≤ 10^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have b := hd j hj
    specialize ih (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    have c := Nat.mul_le_mul_left (10^j) b
    nlinarith only [ih,c]

/-- If the upper half of a 2i-place suffix vanishes, its lower
half must start with 3, and exactly three carries leave the square. -/
private theorem scale_three (T u c d v : ℕ) (t : 10 ≤ T) (cap : 3*u+1 ≤ T)
    (top : 30*u+10 ≤ 4*T ∨ (6*T ≤ 30*u ∧ 30*u+10 ≤ 7*T) ∨ 3*T ≤ 10*u)
    (low : 3*v+1 ≤ T^2) (h1 : 13 ≤ c) (h2 : c ≤ 17)
    (h3 : 2 ≤ d) (h4 : d ≤ 3)
    (div : T^2 ∣ 25*u^2+c*u+d+v) :
    3*T ≤ 10*u ∧ 25*u^2+c*u+d+v=3*T^2 := by
  let F := 25*u^2+c*u+d+v
  have big : 10*T ≤ T^2 := by nlinarith only [Nat.mul_le_mul_right T t]
  have bound := Nat.mul_le_mul_right u h2
  have lower := Nat.mul_le_mul_right u h1
  have pos : 0 < F := by unfold F; omega
  obtain ⟨k,e⟩ := div
  change F = T^2*k at e
  have step (a : ℕ) (l : a*T^2 < F) : a+1 ≤ k := by
    by_contra! b
    have w := Nat.mul_le_mul_left (T^2) (show k ≤ a by omega)
    rw [mul_comm (T^2) a] at w
    omega
  have inc (a : ℕ) (p : a ≤ k) : a*T^2 ≤ F := by
    rw [e, mul_comm]; exact Nat.mul_le_mul_left _ p
  rcases top with l|⟨x,y⟩|z
  · have b : F < T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left l 2,big,bound,low,cap,t,h4]
    exact ((inc 1 (step 0 (by simpa using pos))).not_gt (by simpa using b)).elim
  · have a : T^2 < F := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left x 2,lower,h3,Nat.zero_le v,Nat.zero_le u]
    have b : F < 2*T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left y 2,big,bound,low,cap,t,h4]
    exact ((inc 2 (step 1 (by simpa using a))).not_gt b).elim
  · have a : 2*T^2 < F := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left z 2,lower,h3,Nat.zero_le v,Nat.zero_le u,
        Nat.zero_le (T^2)]
    have b : F < 4*T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left cap 2,big,bound,low,cap,t,h4]
    have h : k=3 := by
      have lp := step 2 a
      by_contra! bad
      exact (inc 4 (by omega)).not_gt b
    refine ⟨z,?_⟩
    change F=_
    rw [e,h,mul_comm]

private theorem residual_bound (T u c d v D P : ℕ) (t : 10 ≤ T)
    (cap : 3*u+1 ≤ T) (upper : 3*T ≤ 10*u)
    (h1 : 13 ≤ c) (h2 : c ≤ 17) (h4 : d ≤ 3)
    (eq : 25*u^2+c*u+d+v=3*T^2)
    (he : 3*(u+D)+1=T) (p1 : P ≤ D) (p2 : 3*D ≤ 10*P) (pos : 1 ≤ P) :
    2*T^2+120*(P*T) ≤ 9*v ∧ 9*v ≤ 2*T^2+600*(P*T) := by
  have f : 9*v+(25+9*d)+3*c*T=2*T^2+50*T+3*c+9*D*(25*(u+D+u)+c) := by
    rw [← he] at eq ⊢
    nlinarith only [eq]
  have g : 15*T ≤ 25*(u+D+u)+c := by omega
  have h : 25*(u+D+u)+c ≤ 19*T := by omega
  have a := Nat.mul_le_mul p1 g
  have b := Nat.mul_le_mul p2 h
  have l := Nat.mul_le_mul_right T h1
  have m := Nat.mul_le_mul_right T h2
  have cp := Nat.mul_le_mul_right T pos
  constructor <;> nlinarith only [f,a,b,l,m,cp,t,h1,h2,h4]

/-- A full run of i zero digits following i low digits leaves no
choice in those low digits. This statement holds at every scale. -/
theorem rigidity (i u v c d : ℕ) (hi : 0 < i) (hu : u < 10^i)
    (du : ∀ j < i, u/10^j%10 ≤ 3) (hv : v < 10^(2*i))
    (dv : ∀ j < 2*i, v/10^j%10 ≤ 3)
    (h1 : 13 ≤ c) (h2 : c ≤ 17) (h3 : 2 ≤ d) (h4 : d ≤ 3)
    (div : 10^(2*i) ∣ 25*u^2+c*u+d+v) :
    3*u+1=10^i ∧ 25*u^2+c*u+d+v=3*10^(2*i) := by
  let T := 10^i
  have t : 10 ≤ T := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hi
  have ct := tail du i le_rfl
  rw [Nat.mod_eq_of_lt hu] at ct
  change 3*u+1 ≤ T at ct
  have cv := tail dv (2*i) le_rfl
  rw [Nat.mod_eq_of_lt hv] at cv
  have tw : 10^(2*i)=T^2 := by unfold T; rw [mul_comm 2 i,pow_mul]
  rw [tw] at cv div ⊢
  have top : 30*u+10 ≤ 4*T ∨ (6*T ≤ 30*u ∧ 30*u+10 ≤ 7*T) ∨ 3*T ≤ 10*u := by
    let p := 10^(i-1)
    have h : T=p*10 := by unfold T p; rw [← pow_succ, show i-1+1=i by omega]
    have small : u/p < 10 := (Nat.div_lt_iff_lt_mul (by unfold p; positivity)).mpr
      (by change u < T at hu; omega)
    have start := du (i-1) (by omega)
    change u/p%10 ≤ 3 at start
    rw [Nat.mod_eq_of_lt small] at start
    have q := Nat.mod_add_div u p
    have r := tail du (i-1) (by omega)
    change 3*(u%p)+1 ≤ p at r
    have menu : u/p=0 ∨ u/p=1 ∨ u/p=2 ∨ u/p=3 := by have nn := Nat.zero_le (u/p); omega
    rcases menu with e|e|e|e <;> rw [e] at q <;> omega
  obtain ⟨high,number⟩ := scale_three T u c d v t ct top cv h1 h2 h3 h4 div
  refine ⟨?_,number⟩
  have mod3 : T%3=1 := by
    have h := Nat.ModEq.pow i (by decide : 10 ≡ 1 [MOD 3])
    exact (show 10^i%3=1^i%3 from h).trans (by rw [one_pow]; decide)
  let D := T/3-u
  have e : 3*(u+D)+1=T := by unfold D; omega
  by_cases z : D=0
  · change 3*u+1=T; omega
  have bound : D < 10^(i-1) := by
    have eq : T=10^(i-1)*10 := by unfold T; rw [← pow_succ,show i-1+1=i by omega]
    omega
  let k := Nat.log 10 D
  let P := 10^k
  have hk : k < i-1 := Nat.log_lt_of_lt_pow z bound
  have p1 : P ≤ D := Nat.pow_log_le_self 10 z
  have p2 : 3*D ≤ 10*P := by
    have h := tail (fun j (hj : j < i) => threes e du hj) (k+1) (by omega)
    rw [Nat.mod_eq_of_lt (show D < 10^(k+1) from Nat.lt_pow_succ_log_self (by decide) D),
      pow_succ'] at h
    change 3*D+1 ≤ 10*P at h
    omega
  obtain ⟨l,r⟩ := residual_bound T u c d v D P t ct high h1 h2 h4 number e p1 p2
    (Nat.one_le_pow _ _ (by decide : 0 < (10:ℕ)))
  let Z := 10^(i-k-2)
  let R := 100*(P*T)
  have rp : 0 < R := by unfold R P T; positivity
  have hr : R = 10^(i+k+2) := by
    change 10^2*(10^k*10^i) = (10:ℕ)^(i+k+2)
    rw [← pow_add,← pow_add,show 2+(k+i) = i+k+2 by omega]
  have rz : T^2=R*Z := by
    rw [← tw,hr]
    unfold Z
    rw [← pow_add,show i+k+2+(i-k-2)=2*i by omega]
  have hz : Z%9=1 := by
    have h := Nat.ModEq.pow (i-k-2) (by decide : 10 ≡ 1 [MOD 9])
    exact (show Z%9=1^(i-k-2)%9 from h).trans (by rw [one_pow]; decide)
  obtain ⟨a,ha⟩ : ∃ a, Z = 9*a+1 := ⟨Z/9, by omega⟩
  have eq : T^2=9*(R*a)+R := by rw [rz,ha]; ring
  have defR : R=100*(P*T) := rfl
  have rem := tail dv (i+k+2) (by omega)
  rw [← hr] at rem
  have hiq : v/R=2*a := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_assoc,mul_comm a R]; omega
    · rw [add_mul,one_mul,mul_assoc,mul_comm a R]; omega
  have qr := Nat.mod_add_div v R
  rw [hiq,show R*(2*a)=2*(R*a) by ring] at qr
  omega

theorem zero_run (n z v c d k : ℕ)
    (dz : ∀ i < n, z/10^i%10 ≤ 3) (dv : ∀ i < 2*n-1, v/10^i%10 ≤ 3)
    (h1 : 13 ≤ c) (h2 : c ≤ 17) (h3 : 2 ≤ d) (h4 : d ≤ 3)
    (hc : c=13 → d=2)
    (coll : 25*z^2+c*z+d+v=k*10^(2*n-1)) (i : ℕ) (hi : 0 < i) (lt : i < n) :
    10^i ≤ z%10^(2*i) ∨ (c ≠ 13 ∧ 3*(z%10^(2*i))+1=10^i) := by
  by_cases ok : 10^i ≤ z%10^(2*i)
  · exact Or.inl ok
  let R := 10^(2*i)
  let u := z%R
  let w := v%R
  have du (j : ℕ) (hj : j < i) : u/10^j%10 ≤ 3 := by
    unfold u
    rw [column _ _ j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ R from pow_dvd_pow _ (show j+1 ≤ 2*i by omega)) (Nat.mod_modEq z R))]
    exact dz j (by omega)
  have dw (j : ℕ) (hj : j < 2*i) : w/10^j%10 ≤ 3 := by
    unfold w
    rw [column _ _ j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ R from pow_dvd_pow _ hj) (Nat.mod_modEq v R))]
    exact dv j (by omega)
  have eq : 25*u^2+c*u+d+w ≡ 25*z^2+c*z+d+v [MOD R] := by
    have p := Nat.mod_modEq z R
    exact (((((p.pow 2).mul_left 25).add (p.mul_left c)).add_right d).add (Nat.mod_modEq v R))
  rw [coll] at eq
  have div : R ∣ 25*u^2+c*u+d+w := (eq.dvd_iff (dvd_refl R)).mpr
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (show 2*i ≤ 2*n-1 by omega)) _)
  have lim : w < 10^(2*i) := Nat.mod_lt v (by positivity)
  obtain ⟨force,value⟩ := rigidity i u w c d hi (by exact lt_of_not_ge ok)
    du lim dw h1 h2 h3 h4 div
  refine Or.inr ⟨?_,force⟩
  intro bad
  have two := hc bad
  rw [bad,two] at value
  have md : 10 ∣ (10:ℕ)^i := dvd_pow_self _ (by omega)
  have me : 10 ∣ (10:ℕ)^(2*i) := dvd_pow_self _ (by omega)
  have h0 := du 0 hi
  have g0 := dw 0 (by omega)
  simp only [pow_zero,Nat.div_one] at h0 g0
  have rem : u%10=3 := by omega
  have c0 := congrArg (· % 10) value
  rw [Nat.mul_mod 3, Nat.mod_eq_zero_of_dvd me, Nat.mul_zero, Nat.zero_mod] at c0
  have hsq := Nat.pow_mod u 2 10
  rw [rem] at hsq
  norm_num at hsq
  omega

private theorem nines {w a b : ℕ} (h : a+b+1 = 10^w) {i : ℕ} (hi : i < w) :
    a / 10^i % 10 + b / 10^i % 10 = 9 := by
  induction i generalizing w a b with
  | zero =>
    cases w with
    | zero => omega
    | succ w => rw [pow_succ] at h; simp only [pow_zero, Nat.div_one]; omega
  | succ i ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact ih (w := w) (by omega) (by omega)

private theorem seeds (a q y : ℕ) (menu : q ∈ ({2,3,22,25} : Finset ℕ))
    (e : a+q+1 = 2*y) (h : ∀ i < 3, a / 10^i % 10 ≤ 3)
    (g : ∀ i < 3, 6 ≤ y^2 / 10^i % 10) :
    y = 50*(a/100)+13 ∨
    (y = 50*(a/100)+17 ∧ q ≠ 25) ∨
    (y = 50*(a/100)+14 ∧ q = 25) := by
  have tab : ∀ u v w j : Fin 4,
      let t := 100*u.val+10*v.val+w.val
      let Q := [2,3,22,25].getD j.val 0
      let r := (t+Q+1)/2
      t+Q+1 = 2*r → 6 ≤ r^2%10 → 6 ≤ r^2/10%10 → 6 ≤ r^2/100%10 →
        r = 50*u.val+13 ∨ (r = 50*u.val+17 ∧ Q ≠ 25) ∨
        (r = 50*u.val+14 ∧ Q = 25) := by decide +kernel
  have choice : ∃ j : Fin 4, [2,3,22,25].getD j.val 0 = q := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at menu
    rcases menu with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have mq : q ≤ 25 := by simp only [Finset.mem_insert,Finset.mem_singleton] at menu; omega
  obtain ⟨j,hj⟩ := choice
  have u := h 2 (by decide)
  have v := h 1 (by decide)
  have w := h 0 (by decide)
  have l := g 0 (by decide)
  have m := g 1 (by decide)
  have f := g 2 (by decide)
  norm_num at u v w l m f
  have z := tab ⟨a/100%10,by omega⟩ ⟨a/10%10,by omega⟩ ⟨a%10,by omega⟩ j
  dsimp only at z
  rw [hj, show 100*(a/100%10)+10*(a/10%10)+a%10=a%1000 by omega] at z
  let r := (a%1000+q+1)/2
  have hy : y = 500*(a/1000)+r := by unfold r; omega
  have hs : y^2%1000 = r^2%1000 := by
    rw [hy, show (500*(a/1000)+r)^2 = r^2+1000*(250*(a/1000)^2+(a/1000)*r) by ring,
        Nat.add_mul_mod_self_left]
  have res := z (by omega) (by change 6 ≤ r^2%10; omega)
    (by change 6 ≤ r^2/10%10; omega) (by change 6 ≤ r^2/100%10; omega)
  unfold r at hy
  omega

/-- Remove four positions in the scaled square. Two are the fixed
zeros from multiplying by 100, two come from the residue of y. -/
private theorem convert (n q a : ℕ) (hn : 10 < n)
    (menu : q ∈ ({2,3,22,25} : Finset ℕ))
    (small : a < 10^(n+2)) (da : ∀ i < n+2, a / 10^i % 10 ≤ 3)
    (par : (a+q+1)%2 = 0) (quot : 25*(a+q+1)^2 / 10^(2*n+3) = q)
    (bright : ∀ i, 2 ≤ i → i < 2*n+3 → 6 ≤ 25*(a+q+1)^2 / 10^i % 10)
    (h13 : H1) (h17 : H2) (h14 : H3) : False := by
  let y := (a+q+1)/2
  let z := a/100
  let N := 2*n-1
  let P := 10^N
  have ey : a+q+1 = 2*y := by unfold y; omega
  have sq : 25*(a+q+1)^2 = y^2*100 := by rw [ey]; ring
  have low (i : ℕ) (hi : i < 2*n+1) : 6 ≤ y^2 / 10^i % 10 := by
    have g := bright (i+2) (by omega) (by omega)
    rw [sq, pow_add, show (10:ℕ)^2=100 by decide, Nat.mul_div_mul_right _ _
        (by decide : 0 < 100)] at g
    exact g
  have seed := seeds a q y menu ey (fun i hi => da i (by omega)) (fun i hi => low i (by omega))
  have uz : z < 10^n := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr
    rw [pow_add] at small
    exact small
  have dz (i : ℕ) (hi : i < n) : z / 10^i % 10 ≤ 3 := by
    unfold z
    rw [Nat.div_div_eq_div_mul, show 100*10^i = (10:ℕ)^(2+i) by rw [pow_add]; rfl]
    exact da _ (by omega)
  let T := y^2 / 100
  have qt : T/P=q := by
    have pow : 10^(2*n+3) = (100*P)*100 := by
      change 10^(2*n+3) = (10^2*10^N)*10^2
      rw [← pow_add, ← pow_add,show 2+N+2=2*n+3 by unfold N; omega]
    rw [sq, pow, Nat.mul_div_mul_right _ _ (by decide : 0 < 100)] at quot
    exact (Nat.div_div_eq_div_mul _ _ _).trans quot
  let v := P-1-T%P
  have vp : v < P := by
    have hp : 0 < P := by unfold P; positivity
    unfold v
    omega
  have ev : T%P+v+1=P := by
    have rt := Nat.mod_lt T (show 0 < P by unfold P; positivity)
    unfold v
    omega
  have dv (i : ℕ) (hi : i < N) : v/10^i%10 ≤ 3 := by
    have nine := nines (w := N) ev hi
    have col := column (T%P) T i (Nat.ModEq.of_dvd
      (show 10^(i+1) ∣ P from pow_dvd_pow _ hi) (Nat.mod_modEq _ _))
    have t : 6 ≤ T/10^i%10 := by
      unfold T
      rw [Nat.div_div_eq_div_mul,show 100*10^i = (10:ℕ)^(2+i) by rw [pow_add]; rfl]
      exact low _ (by unfold N at hi; omega)
    omega
  have eq : T+1+v = (q+1)*P := by
    have b := Nat.mod_add_div T P
    rw [qt] at b
    rw [add_mul,one_mul,mul_comm q P]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at menu
  rcases seed with h | ⟨h,ne⟩ | ⟨h,rfl⟩
  · have b : T=25*z^2+13*z+1 := by
      unfold T
      rw [h]
      apply Nat.div_eq_of_lt_le
      · unfold z; nlinarith
      · unfold z; nlinarith
    have coll : 25*z^2+13*z+2+v = (q+1)*10^(2*n-1) := by
      change _ = (q+1)*P
      omega
    have run := zero_run n z v 13 2 (q+1) dz dv (by decide) (by decide)
      (by decide) (by decide) (by decide) coll
    have bound (i : ℕ) (hi : 0 < i) (lt : i < n) :
        10^i ≤ z%10^(2*i) := by
      have step := run i hi lt
      omega
    apply h13 n z v hn uz dz bound vp dv (q+1) (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    exact coll
  · have b : T=25*z^2+17*z+2 := by
      unfold T
      rw [h]
      apply Nat.div_eq_of_lt_le
      · unfold z; nlinarith
      · unfold z; nlinarith
    have coll : 25*z^2+17*z+3+v = (q+1)*10^(2*n-1) := by
      change _ = (q+1)*P
      omega
    have run := zero_run n z v 17 3 (q+1) dz dv (by decide) (by decide)
      (by decide) (by decide) (by decide) coll
    have bound (i : ℕ) (hi : 0 < i) (lt : i < n) :
        10^i ≤ z%10^(2*i) ∨ 3*(z%10^(2*i))+1 = 10^i := by
      have step := run i hi lt
      omega
    apply h17 n z v hn uz dz bound vp dv (q+1) (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    exact coll
  · have b : T=25*z^2+14*z+1 := by
      unfold T
      rw [h]
      apply Nat.div_eq_of_lt_le
      · unfold z; nlinarith
      · unfold z; nlinarith
    have coll : 25*z^2+14*z+2+v = 26*10^(2*n-1) := by
      change _ = 26*P
      omega
    have run := zero_run n z v 14 2 26 dz dv (by decide) (by decide)
      (by decide) (by decide) (by decide) coll
    have bound (i : ℕ) (hi : 0 < i) (lt : i < n) :
        10^i ≤ z%10^(2*i) ∨ 3*(z%10^(2*i))+1 = 10^i := by
      have step := run i hi lt
      omega
    apply h14 n z v hn uz dz bound vp dv
    exact coll

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379603_R1_H3_R1_H3_R1.H2 := by
  intro h13 h17 h14 n q hn menu
  extract_lets W E S step frontier
  apply List.all_eq_true.mpr
  intro a ha
  let p := fun (i b : ℕ) => S b < (q+1)*10^E &&
      (10*q+6)*10^(E-1) ≤ S (b+(10^W-10^(i+1))/3)
  have proof := trace q p W
  dsimp only [frontier,step] at ha
  simp only [Bool.and_assoc] at ha
  obtain ⟨bound, da, lo⟩ := proof a ha
  rw [Bool.not_eq_true']
  by_contra bad
  have ok := Bool.eq_true_of_not_eq_false bad
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨par,qu⟩,rest⟩ := ok
  apply convert n q a hn menu bound da par qu _ h13 h17 h14
  intro i h2 hi
  by_cases below : i < W
  · exact lo _ h2 below
  have rng : i-W ∈ List.range (E-W) := List.mem_range.mpr (by change i < E at hi; omega)
  have z := List.all_eq_true.mp rest _ rng
  rw [show W+(i-W) = i by omega] at z
  exact of_decide_eq_true z

/-- Recover the parent test from its arithmetic conditions. This direction
uses the completion inequality of RGerhardt-Pressmind in the parent file.
Source: https://github.com/lefttosolve2/open-math-agents/pull/174181 -/
private theorem parent_test (hsieve : OMA.R_oeis_a379603_R1_H3_R1_H3_R1.H2)
    (n q a : ℕ) (hn : 10 < n) (menu : q ∈ ({2,3,22,25} : Finset ℕ))
    (par : (a+q+1)%2=0) (ha : a < 10^(n+2)) (da : ∀ i, a/10^i%10 ≤ 3)
    (quot : 25*(a+q+1)^2 / 10^(2*n+3) = q)
    (bright : ∀ i, 2 ≤ i → i < 2*n+3 → 6 ≤ 25*(a+q+1)^2 / 10^i % 10) : False := by
  have cert := hsieve n q hn menu
  extract_lets W E S step frontier at cert
  change a < 10^W at ha
  change S a / 10^E = q at quot
  change ∀ i, 2 ≤ i → i < E → 6 ≤ S a / 10^i % 10 at bright
  have we : W ≤ E := by unfold W E; omega
  have last : E-1+1=E := by unfold E; omega
  have lead : (10*q+6)*10^(E-1) ≤ S a := by
    have b : S a / 10^(E-1) / 10 = q := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, last, quot]
    have h := bright (E-1) (by unfold E; omega) (by omega)
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
  have top : S a < (q+1)*10^E :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have inc (x y : ℕ) (h : x ≤ y) : S x ≤ S y := by unfold S; gcongr
  have path (w : ℕ) (hw : w ≤ W) : a%10^w ∈ (List.range w).foldl step [0] := by
    induction w with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [List.range_succ, List.foldl_append]
      apply List.mem_flatMap.mpr
      refine ⟨a%10^i, ih (by omega), List.mem_filter.mpr ⟨?_,?_⟩⟩
      · refine List.mem_map.mpr ⟨a/10^i%10, List.mem_range.mpr ?_, Nat.mod_pow_succ.symm⟩
        have := da i
        omega
      · have cap := OMA.R_oeis_a379603_R1_H3_R1_H3_R1.completionBound a (i+1) W hw da
        rw [Nat.mod_eq_of_lt ha] at cap
        have ceil := le_trans lead
          (inc a (a%10^(i+1)+(10^W-10^(i+1))/3) (by omega))
        have floor := lt_of_le_of_lt (inc _ a (Nat.mod_le a (10^(i+1)))) top
        have cong := Nat.mod_modEq a (10^(i+1))
        have key : S (a%10^(i+1)) ≡ S a [MOD 10^(i+1)] :=
          (((cong.add_right q).add_right 1).pow 2).mul_left 25
        by_cases h : i < 2
        · simp [h,ceil,floor]
        · simp [h,column _ _ i key,bright i (by omega) (by omega),ceil,floor]
  have mem := path W le_rfl
  rw [Nat.mod_eq_of_lt ha] at mem
  have denied := List.all_eq_true.mp cert a mem
  have remaining : ((List.range (E-W)).all fun j => decide (6 ≤ S a/10^(W+j)%10)) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    exact decide_eq_true (bright _ (by unfold W; omega) (by omega))
  simp [par,quot,remaining] at denied

/-- Given a collision, append the two low places to z and take the
nine's complement of v. The untrimmed word satisfies every sieve test. -/
private theorem reconstruct (sieve : OMA.R_oeis_a379603_R1_H3_R1_H3_R1.H2)
    (n z v c q : ℕ) (hn : 10 < n)
    (hz : z < 10^n) (dz : ∀ i < n, z/10^i%10 ≤ 3)
    (hv : v < 10^(2*n-1)) (dv : ∀ i < 2*n-1, v/10^i%10 ≤ 3)
    (menu : q ∈ ({2,3,22,25} : Finset ℕ))
    (ok : c=13 ∨ (c=17 ∧ q ≠ 25) ∨ (c=14 ∧ q=25))
    (collision : 25*z^2+c*z+c^2/100+1+v = (q+1)*10^(2*n-1)) : False := by
  let N := 2*n-1
  let P := 10^N
  let low := 2*c-q-1
  let a := 100*z+low
  let t := 25*z^2+c*z+c^2/100
  let s := 25*(a+q+1)^2
  have casesQ := menu
  simp only [Finset.mem_insert, Finset.mem_singleton] at casesQ
  have hl : low < 100 ∧ low%10 ≤ 3 ∧ low/10 ≤ 3 ∧ low+q+1=2*c := by
    unfold low; omega
  have ha : a+q+1=2*(50*z+c) := by unfold a; omega
  have ab : a < 10^(n+2) := by
    rw [pow_add,show (10:ℕ)^2=100 by decide]
    unfold a; omega
  have da (i : ℕ) : a/10^i%10 ≤ 3 := by
    by_cases h : i < 2
    · interval_cases i <;> norm_num <;> unfold a <;> omega
    obtain ⟨j,rfl⟩ : ∃ j, i=2+j := ⟨i-2, by omega⟩
    rw [pow_add,show (10:ℕ)^2=100 by decide,← Nat.div_div_eq_div_mul,
      show a/100=z by unfold a; omega]
    by_cases lt : j < n
    · exact dz j lt
    · rw [Nat.div_eq_of_lt (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      decide
  have residues : c^2%100=69 ∨ c^2%100=89 ∨ c^2%100=96 := by
    rcases ok with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have scale : s=t*10000+c^2%100*100 := by
    unfold s t
    rw [ha]
    nlinarith only [Nat.mod_add_div (c^2) 100]
  have div : s/10000=t := Nat.div_eq_of_lt_le (by omega) (by omega)
  have ep : 2*n+3 = 4+N := by unfold N; omega
  have qt : t/P = q := by
    change t+1+v=(q+1)*P at collision
    rw [add_mul,one_mul] at collision
    change v < P at hv
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_mul,one_mul]; omega
  apply parent_test sieve n q a hn menu (by omega) ab da
  · change s/10^(2*n+3)=q
    rw [ep,pow_add, show (10:ℕ)^4=10000 by decide, ← Nat.div_div_eq_div_mul, div]
    exact qt
  intro i h2 hi
  change 6 ≤ s/10^i%10
  by_cases lower : i < 4
  · interval_cases i <;> norm_num <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, i=4+j := ⟨i-4,by omega⟩
  rw [pow_add,show (10:ℕ)^4=10000 by decide,← Nat.div_div_eq_div_mul,div]
  have hj : j < N := by omega
  have htv : t%P+v+1=P := by
    change t+1+v=(q+1)*P at collision
    rw [add_mul,one_mul] at collision
    have b := Nat.mod_add_div t P
    rw [qt,mul_comm P q] at b
    omega
  have nine := nines (w := N) htv hj
  have eq := column (t%P) t j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ P from pow_dvd_pow _ hj) (Nat.mod_modEq _ _))
  have b := dv j hj
  omega

/-- The new hypotheses together are equivalent to the original test. -/
theorem exact_split :
    OMA.R_oeis_a379603_R1_H3_R1_H3_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun sieve => ?_,fun ⟨h₁,h₂,h₃⟩ => main h₁ h₂ h₃⟩
  refine ⟨?_,?_,?_⟩
  · intro n z v hn hz dz _ hv dv k hk he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    apply reconstruct sieve n z v 13 (k-1) hn hz dz hv dv
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · exact .inl rfl
    · rw [show k-1+1=k by omega,show (13:ℕ)^2/100=1 by decide]
      omega
  · intro n z v hn hz dz _ hv dv k hk he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    apply reconstruct sieve n z v 17 (k-1) hn hz dz hv dv
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · exact .inr (.inl ⟨rfl,by omega⟩)
    · rw [show k-1+1=k by omega,show (17:ℕ)^2/100=2 by decide]
      omega
  · intro n z v hn hz dz _ hv dv he
    apply reconstruct sieve n z v 14 25 hn hz dz hv dv
    · simp
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · rw [show (14:ℕ)^2/100=1 by decide,show (25:ℕ)+1=26 by decide]
      omega

end OMA.R_oeis_a379603_R1_H3_R1_H3_R1_H2_R1
