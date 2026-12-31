import OMAStatements.S_odd_squares_four_binary_digits

-- Credit: @PythonProgrammer77
-- Source: https://arxiv.org/abs/2203.05451 (Conjecture 2)

/- Write the square as 1 + 2^a + 2^b + 2^c with a < b < c.
For the low end, 2^(a-1) divides one of n-1, n+1. Writing the quotient
as u gives a square term times 2^(a-2) with a correction of size u.
If u is too small, comparing multiples forces u to divide a power of two.

When c = 2m, write n = A+r with A = 2^m and D = 2^b/(2A).
The second carry t = D-r satisfies 8t < D. Its square is congruent to
1+2^a modulo 2D, and is at least 2D. Together with 2At < D^2 this
forces 8A^2 < D^3. Thus the remaining even case has 3b > 5m+6. -/

namespace OMA.R_odd_squares_four_binary_digits_R1

lemma strip (l : List ℕ) (h : ∀ x ∈ l, x < 2) (k : ℕ) (hk : l.sum = k+1) :
    ∃ j : ℕ, ∃ t : List ℕ, (∀ x ∈ t, x < 2) ∧ t.sum = k ∧
      Nat.ofDigits 2 l = 2^j * (1 + 2 * Nat.ofDigits 2 t) := by
  induction l with
  | nil => simp at hk
  | cons d ds ih =>
    have hd := h d (by simp)
    have hs : ∀ x ∈ ds, x < 2 := fun x hx => h x (by simp [hx])
    rw [List.sum_cons] at hk
    rw [Nat.ofDigits_cons]
    interval_cases d
    · obtain ⟨j, t, ht, hw, he⟩ := ih hs (by omega)
      exact ⟨j+1, t, ht, hw, by rw [he, pow_succ]; ring⟩
    · exact ⟨0, ds, hs, by omega, by simp⟩

lemma no_bits (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 2 l = 0 := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons, ih (by omega)]
    omega

lemma extract (n : ℕ) (ho : Odd n) (h : (Nat.digits 2 (n^2)).sum = 4) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n^2 = 1 + 2^a + 2^b + 2^c := by
  obtain ⟨j,t,ht,wt,et⟩ := strip _ (fun _ hx => Nat.digits_lt_base (by decide : 1 < 2) hx) 3 h
  rw [Nat.ofDigits_digits] at et
  have hj : j = 0 := by
    have he := Nat.odd_iff.mp (ho.pow (n := 2))
    cases j with
    | zero => rfl
    | succ j => rw [et, pow_succ, mul_right_comm] at he; simp at he
  subst j
  obtain ⟨p,u,hu,wu,eu⟩ := strip t ht 2 wt
  obtain ⟨q,v,hv,wv,ev⟩ := strip u hu 1 wu
  obtain ⟨r,z,_,wz,ez⟩ := strip v hv 0 wv
  refine ⟨p+1,p+1+(q+1),p+1+(q+1)+(r+1), by omega, by omega, by omega, ?_⟩
  rw [et,eu,ev,ez,no_bits z wz]
  simp only [pow_add, pow_one, pow_zero]
  ring

lemma twice_of_lt {i j : ℕ} (h : i < j) : 2 * 2^i ≤ 2^j := by
  simpa [pow_succ, mul_comm] using Nat.pow_le_pow_right (by decide : 0 < 2) h

lemma root_bound (n m : ℕ) (ho : Odd n) (hn : 1 < n)
    (h : 2 * 2^m ∣ n^2 - 1) : 2^m ≤ n+1 := by
  obtain ⟨u, rfl⟩ := ho
  have hu : 0 < u := by omega
  have e : (2*u+1)^2 - 1 = 2 * (2 * u * (u+1)) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
    ring
  rw [e] at h
  have d : 2^m ∣ 2*u*(u+1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  by_cases hodd : Odd u
  · rw [mul_right_comm] at d
    have dx := (hodd.coprime_two_left.pow_left m).dvd_of_dvd_mul_right d
    simpa [mul_add, add_assoc] using Nat.le_of_dvd (by positivity) dx
  · have hv : Odd (u+1) := by rw [Nat.odd_iff] at *; omega
    have dx := (hv.coprime_two_left.pow_left m).dvd_of_dvd_mul_right d
    exact le_trans (Nat.le_of_dvd (by positivity) dx) (by omega)


lemma basics (n a b m : ℕ) (ho : Odd n) (ha : 0 < a) (hab : a < b) (hb : b < 2*m)
    (eq : n^2 = 1 + 2^a + 2^b + 2^(2*m)) :
    ∃ r : ℕ, 1 < r ∧ Odd r ∧ 2^a ≤ 2^m ∧ m < b ∧
      2 * 2^m * r + r^2 = 1 + 2^a + 2^b ∧ n = 2^m + r := by
  rw [pow_mul', sq (2^m)] at eq
  have hm : 2 ≤ m := by omega
  have hm4 : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hd : 2 ∣ 2^m := dvd_pow_self _ (by omega)
  have hA : 2^m < n := by
    by_contra! h
    have hn := Nat.mul_le_mul h h
    rw [sq] at eq
    have p : 0 < 2^a := by positivity
    have q : 0 < 2^b := by positivity
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hA.le
  have hro : Odd r := by
    rw [Nat.odd_iff] at ho ⊢
    omega
  have e : 2 * 2^m * r + r^2 = 1 + 2^a + 2^b := by
    rw [hr] at eq
    nlinarith
  have hrpos : 1 ≤ r := by omega
  have hsmall := twice_of_lt hab
  have hmb : m < b := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    nlinarith
  have hlarge := twice_of_lt hmb
  have hr1 : 1 < r := by
    have hp : 0 < 2^a := by positivity
    nlinarith
  refine ⟨r,hr1,hro,?_,hmb,e,hr⟩
  by_contra! h
  have ham : m < a := by
    by_contra! hh
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh).not_gt h
  have dA : 2 * 2^m ∣ 2^a := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow _ ham
  have dB : 2 * 2^m ∣ 2^b := dA.trans (Nat.pow_dvd_pow _ hab.le)
  have d : 2 * 2^m ∣ r^2-1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (2 * 2^m) r)).mp
    have hrs : 0 < r^2 := by positivity
    rw [show 2 * 2^m * r + (r^2-1) = 2^a + 2^b by omega]
    exact dvd_add dA dB
  have := root_bound r m hro hr1 d
  have hbb := twice_of_lt hb
  rw [pow_mul', sq (2^m)] at hbb
  nlinarith

lemma carry (A D C r : ℕ) (jump : 2*A < D^2 → 4*A ≤ D^2) (heven : 2 ∣ D) (hA : 4 ≤ A) (hD : 4*D ≤ A)
    (hc : C ≤ A) (hr : 1 < r) (hro : Odd r)
    (eq : 2*A*r + r^2 = 1 + C + 2*A*D) :
    ∃ t : ℕ, 1 < t ∧ Odd t ∧ 8*t < D ∧ r + t = D ∧
      t^2 + D^2 = C+1 + 2*A*t + 2*D*t ∧ 2*A*t < D^2 := by
  have hlt : r < D := by
    by_contra! h
    have hlt' : r ≤ D := by
      by_contra! hh
      nlinarith
    have he : r = D := by omega
    rw [Nat.odd_iff] at hro
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlt.le
  have htodd : Odd t := by
    rw [Nat.odd_iff] at hro ⊢
    omega
  have e : t^2 + D^2 = C+1 + 2*A*t + 2*D*t := by
    rw [ht] at eq ⊢
    nlinarith
  have et : 2*A*t < D^2 := by
    rw [ht] at eq
    nlinarith
  have bound : 8*t < D := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h (le_refl D)]
  refine ⟨t, ?_, htodd, bound, ht.symm, e, et⟩
  by_contra! h
  have h1 : t = 1 := by omega
  rw [h1] at e et
  have hh := jump (by simpa using et)
  nlinarith

lemma second_gap (m j a t : ℕ) (hj : j+3 ≤ m) (ht : 1 < t) (hto : Odd t)
    (htd : 8*t < 2^(j+1))
    (eq : t^2 + (2^(j+1))^2 = 2^a+1 + 2*2^m*t + 2*2^(j+1)*t) :
    a ≤ j ∧ 2*2^(j+1) ≤ t^2 := by
  let D : ℕ := 2^(j+1)
  have hD : D = 2*2^j := by simp [D, pow_succ, Nat.mul_comm]
  change 8*t < D at htd
  change t^2 + D^2 = 2^a+1 + 2*2^m*t + 2*D*t at eq
  have d : D ∣ 2^m := Nat.pow_dvd_pow _ (by omega)
  have e : 2*D ∣ D^2 := by
    rw [sq]
    exact Nat.mul_dvd_mul (by rw [hD]; exact dvd_mul_right _ _) (dvd_refl D)
  have f : 2*D ∣ 2*2^m*t := dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 d) _
  have g : 2*D ∣ 2*2^m*t + 2*D*t := dvd_add f (dvd_mul_right _ _)
  have aj : a ≤ j := by
    by_contra! hj'
    have da : D ∣ 2^a := Nat.pow_dvd_pow _ hj'
    have dt : 2*2^j ∣ t^2 - 1 := by
      rw [← hD]
      apply (Nat.dvd_add_left (dvd_pow_self D (by decide : 2 ≠ 0))).mp
      have hts : 0 < t^2 := by positivity
      rw [show t^2 - 1 + D^2 = 2^a + (2*2^m*t + 2*D*t) by omega]
      exact dvd_add da ((dvd_mul_left D 2).trans g)
    have := root_bound t j hto ht dt
    omega
  refine ⟨aj, ?_⟩
  by_contra! h
  have ca := Nat.pow_le_pow_right (by decide : 0 < 2) aj
  have hcong : t^2 = 2^a+1 := by
    rw [add_assoc (2^a + 1)] at eq
    have ep := congrArg (fun x : ℕ => x % (2*D)) eq
    rw [Nat.add_mod, Nat.mod_eq_of_lt h, Nat.dvd_iff_mod_eq_zero.mp e, add_zero,
        Nat.mod_eq_of_lt h, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp g, add_zero,
        Nat.mod_eq_of_lt (show 2^a+1 < 2*D by omega),
        Nat.mod_eq_of_lt (show 2^a+1 < 2*D by omega)] at ep
    exact ep
  have dt : t ∣ 2^((j+1)*2) := by
    rw [pow_mul]
    change t ∣ D^2
    rw [show D^2 = (2*2^m+2*D)*t by nlinarith]
    exact dvd_mul_left _ _
  have := (hto.coprime_two_right.pow_right ((j+1)*2)).eq_one_of_dvd dt
  omega

lemma even_gap (n a b m : ℕ) (ho : Odd n) (ha : 0 < a) (hab : a < b) (hb : b < 2*m)
    (eq : n^2 = 1 + 2^a + 2^b + 2^(2*m)) :
    a+m+2 ≤ b ∧ 5*m+6 < 3*b := by
  obtain ⟨r, hr, hro, hc, hmb, e, _⟩ := basics n a b m ho ha hab hb eq
  have hm : 2 ≤ m := by omega
  have hA : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hmb' : m+2 ≤ b := by
    by_contra! h
    rw [show b = m+1 by omega, pow_succ 2 m] at e
    nlinarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hmb'
  have hjm : j+3 ≤ m := by omega
  let D : ℕ := 2^(j+1)
  have heven : 2 ∣ D := dvd_pow_self _ (by omega)
  have hd : 4*D ≤ 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hjm
    rw [show j+3 = (j+1)+2 by omega, pow_add] at this
    simpa [D, Nat.mul_comm] using this
  have jump : 2*2^m < D^2 → 4*2^m ≤ D^2 := by
    intro h
    have h1 : 2^(m+1) < (2:ℕ)^((j+1)*2) := by
      rw [pow_succ, pow_mul, mul_comm]
      exact h
    have h2 := twice_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1)
    rw [pow_succ, pow_mul] at h2
    change 4*2^m ≤ (2^(j+1))^2
    omega
  have hB : 2^b = 2*2^m*D := by
    rw [show b = m+1+(j+1) by omega, pow_add, pow_succ]
    unfold D
    ring
  rw [hB] at e
  obtain ⟨t, ht, hto, htd, _, et, el⟩ := carry _ _ _ _ jump heven hA hd hc hr hro e
  obtain ⟨aj, dt⟩ := second_gap m j a t hjm ht hto htd et
  have dpos : 0 < D := by unfold D; positivity
  have big : 8 * (2^m)^2 < D^3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      _ ≤ (2*2^m*t)^2 := by
        change 2*D ≤ t^2 at dt
        nlinarith only [Nat.mul_le_mul_left ((2^m)^2) dt]
      _ < (D^2)^2 := Nat.pow_lt_pow_left el (by decide)
      _ = _ := by ring
  have bound : (2:ℕ)^(3+m*2) < 2^((j+1)*3) := by
    rw [pow_add, pow_mul, pow_mul]
    exact big
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound
  omega

lemma multiples_close (L x y : ℕ) (hx : L ∣ x) (hy : L ∣ y)
    (h : x < y + L) (k : y < x + L) : x = y := by
  rcases lt_trichotomy x y with lt | he | gt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub hy hx)
    omega
  · exact he
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub hx hy)
    omega

lemma low_carry (l b c u : ℕ) (hb : 0 < b) (hc : b < c) (hu : 0 < u)
    (hl : 16 ≤ 2^l)
    (h : 2^l*u^2+u = 1+2^b+2^c ∨ 2^l*u^2 = 1+2^b+2^c+u) :
    2^l ≤ 2*(u+1) := by
  have p := twice_of_lt hc
  have p' : 0 < 2^b := by positivity
  have p'' : 0 < 2^c := by positivity
  have step : 2^c < 2^l → 2*2^c ≤ 2^l :=
    fun e => twice_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e)
  have hu1 : 1 < u := by
    by_contra! e
    have : u = 1 := by omega
    subst u
    simp only [one_pow, mul_one] at h
    have := step (by omega)
    omega
  by_contra! e
  have le : l ≤ c := by
    by_contra! lt
    have := twice_of_lt lt
    have hh := Nat.mul_le_mul_left (2^l) (show 4 ≤ u^2 by nlinarith)
    omega
  have dc : 2^l ∣ 2^c := Nat.pow_dvd_pow _ le
  have du : 2^l ∣ 2^l*u^2 := dvd_mul_right _ _
  by_cases hbl : l ≤ b
  · have dx := dvd_add (Nat.pow_dvd_pow 2 hbl) dc
    have := multiples_close _ _ _ du dx (by omega) (by omega)
    omega
  · have := twice_of_lt (show b < l by omega)
    have he := multiples_close _ _ _ du dc (by omega) (by omega)
    have uodd : Odd u := by
      have d : 2 ∣ 2^b := dvd_pow_self _ (by omega)
      have d' : 2 ∣ 2^c := dvd_pow_self _ (by omega)
      rw [Nat.odd_iff]
      omega
    have dvd : u ∣ 2^c := by
      rw [← he, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_right u u) _
    have := (uodd.coprime_two_right.pow_right c).eq_one_of_dvd dvd
    omega

lemma signs (n l : ℕ) (hn : 1 < n) (ho : Odd n) (d : 4 * 2^l ∣ n^2-1) :
    ∃ u : ℕ, 0 < u ∧ (n = 2*2^l*u+1 ∨ n+1 = 2*2^l*u) := by
  obtain ⟨v, rfl⟩ := ho
  have hv : 0 < v := by omega
  rw [show (2*v+1)^2-1 = 4*(v*(v+1)) by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring] at d
  have dv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) d
  by_cases h : Odd v
  · rw [mul_comm v] at dv
    obtain ⟨u,he⟩ := (h.coprime_two_left.pow_left l).dvd_of_dvd_mul_right dv
    refine ⟨u,?_,Or.inr (by nlinarith)⟩
    by_contra! hu
    simp [show u = 0 by omega] at he
  · have h' : Odd (v+1) := by rw [Nat.odd_iff] at *; omega
    obtain ⟨u,he⟩ := (h'.coprime_two_left.pow_left l).dvd_of_dvd_mul_right dv
    refine ⟨u,?_,Or.inl (by nlinarith)⟩
    by_contra! hu
    simp [show u = 0 by omega] at he
    omega

lemma high_gap (n a b c : ℕ) (ho : Odd n) (hn : 111 < n)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (eq : n^2 = 1 + 2^a + 2^b + 2^c) : 4*a ≤ c+10 := by
  have hab' := twice_of_lt hab
  have hbc' := twice_of_lt hbc
  have hsq : n^2 < 2^(c+1) := by
    have : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    rw [pow_succ 2 c]
    omega
  have hc : 13 ≤ c := by
    by_contra! h
    have h1 : 2^(c+1) ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : c+1 ≤ 13)
    nlinarith
  by_cases h : a < 6
  · omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (hab.trans hbc).le
  have hL : 16 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ l)
  have e : n^2 = 1 + 4*2^l*(1+2^x+2^y) := by
    rw [eq, hx, hy, pow_add 2 a x, pow_add 2 a y, hl, pow_add 2 2 l]
    ring
  have d : 4*2^l ∣ n^2-1 := by
    rw [e, Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨u,hu,hsgn⟩ := signs n l (by omega) ho d
  have pos : 0 < 4*2^l := by positivity
  have low := low_carry l x y u (by omega) (by omega) hu hL (by
    rcases hsgn with r | r
    · left
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [r] at e
      nlinarith only [e]
    · right
      apply Nat.eq_of_mul_eq_mul_left pos
      have e1 := congrArg (fun z : ℕ => z^2) r
      change (n+1)^2 = (2*2^l*u)^2 at e1
      nlinarith only [e, e1, r])
  have hroot : (2^l)^2 ≤ 2*n := by
    rcases hsgn with h1 | h1 <;> nlinarith
  have hpow : (2:ℕ)^(l*2*2) < 2^(2+(c+1)) := by
    rw [pow_add 2 2 (c+1), pow_mul, pow_mul]
    nlinarith only [hsq, Nat.mul_le_mul hroot hroot]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
lemma small (n : ℕ) (hn : n ≤ 111) (ho : Odd n) (h : (Nat.digits 2 (n^2)).sum = 4) :
    n = 13 ∨ n = 15 ∨ n = 47 ∨ n = 111 := by
  have all : ∀ i : Fin 112, i.val % 2 = 1 → (Nat.digits 2 (i.val^2)).sum = 4 →
      i.val = 13 ∨ i.val = 15 ∨ i.val = 47 ∨ i.val = 111 := by decide +kernel
  exact all ⟨n, by omega⟩ (Nat.odd_iff.mp ho) h

lemma first_bit (n a b c : ℕ) (ho : Odd n) (hab : a < b) (hbc : b < c)
    (e : n^2 = 1 + 2^a + 2^b + 2^c) : 3 ≤ a := by
  have d := Nat.eight_dvd_sq_sub_one_of_odd ho
  rw [e, add_assoc 1, add_assoc 1, Nat.add_sub_cancel_left] at d
  by_contra! h
  have hd : 2^(a+1) ∣ 8 := Nat.pow_dvd_pow 2 (show a+1 ≤ 3 by omega)
  have db := Nat.pow_dvd_pow 2 (show a+1 ≤ b by omega)
  have dc := Nat.pow_dvd_pow 2 (show a+1 ≤ c by omega)
  have da := (Nat.dvd_add_left db).mp ((Nat.dvd_add_left dc).mp (hd.trans d))
  have hle := Nat.le_of_dvd (by positivity) da
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a)).not_ge hle

/-- The odd leading exponent case, with the low exponent restricted. -/
def H1 : Prop := ∀ n a b m : ℕ, 111 < n → Odd n →
    3 ≤ a → a < b → b < 2*m+1 → 4*a ≤ 2*m+11 →
    n^2 ≠ 1+2^a+2^b+2^(2*m+1)

/-- The even leading exponent case, with both gaps restricted. -/
def H2 : Prop := ∀ n a b m : ℕ, 111 < n → Odd n →
    3 ≤ a → a+m+2 ≤ b → 5*m+6 < 3*b → b < 2*m → 4*a ≤ 2*m+10 →
    n^2 ≠ 1+2^a+2^b+2^(2*m)

theorem main : H1 → H2 → type_of% @OMA.S_odd_squares_four_binary_digits.main := by
  intro h1 h2 n ho hw
  by_cases hn : n ≤ 111
  · exact small n hn ho hw
  have hn' : 111 < n := by omega
  obtain ⟨a,b,c,ha,hab,hbc,e⟩ := extract n ho hw
  have h3 := first_bit n a b c ho hab hbc e
  have high := high_gap n a b c ho hn' ha hab hbc e
  exfalso
  rcases Nat.even_or_odd c with ⟨m,he⟩ | ⟨m,he⟩
  · rw [← two_mul] at he
    subst c
    obtain ⟨hlo, hhi⟩ := even_gap n a b m ho ha hab hbc e
    exact h2 n a b m hn' ho h3 hlo hhi hbc high e
  · subst c
    exact h1 n a b m hn' ho h3 hab hbc (by omega) e

end OMA.R_odd_squares_four_binary_digits_R1
