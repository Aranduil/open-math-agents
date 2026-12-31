import OMAStatements.S_oeis_a127789

-- Reduction oeis-a127789.R1 of A127789: Record indices of 2^h(n)/(3^t(n)*n), where h and t are the number of halving resp. tripling steps in the '3x + 1' problem.
-- Credit: @TheWaler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a127789_R1

-- The first hypothesis tests the record and a stricter bound away from
-- multiples of three. The second is a finite stopping-time assertion.
-- There are no hypotheses about starts at or above 3 * 2^316.
-- The shortcut blocks are inspired by Nikzad, Frinkle and Bagherzadeh,
-- On Bounds for Reciprocal Sums and Residues in Collatz Orbits, and
-- Their Consequences, Hexagon 2611.00033v1, Sections 2.1 and 2.2.
-- We use intervals [3*2^j,6*2^j), charge one fifth of the endpoint
-- reciprocal, and sum the remainder by a weighted parity code.
-- The product identity from Roosendaal is also described in note #575289.

open Finset Function OMA.S_oeis_a127789

/-- Two rational bounds in the low range. An odd predecessor rules out
    multiples of three, so the second bound has a strict saving. -/
def H1 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2 = 0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 1 ≤ n → n < 2^32 → ∃ k : ℕ, k ≤ 2048 ∧ T^[k] n = 1 ∧
    let r := ∏ i ∈ range k, (1 + (if T^[i] n%2 = 1 then 1/((T^[i] n):ℚ) else 0)/3)
    r ≤ (2:ℚ)^61/(3^32*993) ∧ (n%3 ≠ 0 → r ≤ 1253/1000)

/-- A finite stopping-time check in the remaining interval. -/
def H2 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2 = 0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 2^32 ≤ n → n < 3*2^316 → ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32

lemma tail_code {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (j x y : ℕ) (hp : ∀ i < j, (T^[i] x)%2 = (T^[i] y)%2) :
    x ≡ y [MOD 2^j] := by
  induction j generalizing x y with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ j ih =>
    have h := (ih (T x) (T y) (by
      intro i hi
      simpa only [iterate_succ_apply] using hp i.succ (by omega))).mul_left' 2
    rw [← pow_succ'] at h
    have he : x%2 = y%2 := hp 0 (by omega)
    by_cases h0 : x%2 = 0
    · rw [show 2 * T x = x by rw [ht, if_pos h0]; omega,
          show 2 * T y = y by rw [ht, if_pos (he ▸ h0)]; omega] at h
      exact h
    · rw [show 2 * T x = 3*x+1 by rw [ht, if_neg h0]; omega,
          show 2 * T y = 3*y+1 by rw [ht, if_neg (by omega)]; omega] at h
      have hc : Nat.Coprime (2^j.succ) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
      exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' 1 h)

lemma shell_code {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {j x y : ℕ} (hx : 3*2^j ≤ x) (hx' : x < 6*2^j)
    (hy : 3*2^j ≤ y) (hy' : y < 6*2^j)
    (hm : x%3 = y%3) (hp : ∀ i < j, (T^[i] x)%2 = (T^[i] y)%2) : x = y := by
  have hc : Nat.Coprime 3 (2^j) := (show Nat.Coprime 3 2 by decide).pow_right _
  have e := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨show x ≡ y [MOD 3] from hm,tail_code ht j x y hp⟩
  have e' : (x-3*2^j) + 3*2^j ≡ (y-3*2^j)+3*2^j [MOD 3*2^j] := by
    rwa [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
  have := (Nat.ModEq.add_right_cancel' _ e').eq_of_lt_of_lt (by omega) (by omega)
  omega

lemma bit_sum (w : Bool → ℚ) (j : ℕ) :
    (∑ f : Fin j → Bool, ∏ i, w (f i)) = (w true + w false)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← (Fin.consEquiv (n := j) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ← mul_sum, ih]
    ring

lemma bit_nonneg {w : Bool → ℚ} (hw : ∀ b, 0 ≤ w b) {j : ℕ} (f : Fin j → Bool) :
    0 ≤ ∏ i, w (f i) := prod_nonneg fun _ _ => hw _

lemma bound_by_inj {α β : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) (g : β → ℚ)
    (h : Set.InjOn f ↑s) (ht : ∀ i ∈ s, f i ∈ t) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ i ∈ s, g (f i) ≤ ∑ b ∈ t, g b := by
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ht) (fun b hb _ => hg b hb)

lemma short_iter_est {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    (j x : ℕ) :
    (T^[j] x : ℚ) ≤ ((x:ℚ) + 2^j - 1) * 4^j *
        (∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1)))^2 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let a := w (decide (x%2 = 1))
    have hstep : (T x : ℚ) ≤ 4*a^2*(x+1) ∧ 1/2 ≤ 4*a^2 := by
      have xp : 0 ≤ (x:ℚ) := by positivity
      dsimp [a]
      by_cases hx : x%2=0
      · have h : 2*(T x : ℚ) = x := by exact_mod_cast (show 2*T x = x by rw [ht, if_pos hx]; omega)
        norm_num [hx,hw]
        linarith
      · have h : 2*(T x : ℚ) = 3*x+1 := by
          exact_mod_cast (show 2*T x = 3*x+1 by rw [ht, if_neg hx]; omega)
        norm_num [show x%2=1 by omega,hw]
        linarith
    have hbig : 0 ≤ (2:ℚ)^j - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have ha : (T x:ℚ) + 2^j - 1 ≤ ((x:ℚ)+2^j.succ-1)*(4*a^2) := by
      rw [pow_succ]
      linarith [mul_nonneg (sub_nonneg.mpr hstep.2) hbig, hstep.1]
    rw [iterate_succ_apply, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, iterate_zero_apply, iterate_succ_apply]
    refine (ih (T x)).trans ?_
    have hc := mul_le_mul_of_nonneg_right ha (show 0 ≤ (4:ℚ)^j by positivity)
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
    dsimp [a]
    rw [pow_succ (4:ℚ)]
    exact le_of_eq (by ring!)

lemma charge_arith {x y W : ℚ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ W)
    (h : 27*y ≤ 4*x^3*W^2) : 1/x ≤ 1/(5*y) + W/3 := by
  let t := x*W/3
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have ht : 3*y ≤ 4*x*t^2 := by dsimp [t]; linarith
  have hp : 27*t^2*(1-t) ≤ 4 := by
    linarith [mul_nonneg (sq_nonneg (3*t-2)) (show 0 ≤ 3*t+1 by positivity)]
  have hb : 5*y*(1-t) ≤ x := by
    by_cases h1 : t ≤ 1
    · linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hp hx.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hx.le
  dsimp [t] at hb
  field_simp
  linarith

lemma one_charge {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    (j x : ℕ) (hx : 3*2^j ≤ x) (hy : 0 < T^[j] x) :
    1/(x:ℚ) ≤ 1/(5*(T^[j] x:ℚ)) +
      (∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1)))/3 := by
  let W := ∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1))
  have wp : 0 ≤ W := bit_nonneg (w:=w) (by intro b;rw [hw];split <;> norm_num) _
  have h2 : 3*(2:ℚ)^j ≤ x := by exact_mod_cast hx
  have xp : 0 < (x:ℚ) := lt_of_lt_of_le (by positivity) h2
  apply charge_arith xp (by exact_mod_cast hy) wp
  have h4 : 9*(4:ℚ)^j ≤ (x:ℚ)^2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow,← pow_mul,mul_comm j, pow_mul] at this
    norm_num at this
    exact this
  have he : ((x:ℚ)+2^j-1)*4^j*27 ≤ 4*(x:ℚ)^3 := by
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (4:ℚ)^j by positivity),
      mul_le_mul_of_nonneg_right h4 xp.le,show 0 ≤ (4:ℚ)^j by positivity]
  change 27*(T^[j] x:ℚ) ≤ 4*(x:ℚ)^3 * W^2
  have hh : (T^[j] x:ℚ) ≤ ((x:ℚ)+2^j-1)*4^j*W^2 := short_iter_est ht hw j x
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg W)]

lemma single_shell {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b, 0 ≤ w b)
    (j : ℕ) {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (hx : ∀ i ∈ s, 3*2^(j+1) ≤ x i ∧ x i < 6*2^(j+1)) :
    (∑ i ∈ s, ∏ k : Fin (j+1), w (decide (T^[k.val] (x i)%2 = 1))) ≤
      2*w true*(w true + w false)^j := by
  let Φ : ℕ → Bool × (Fin j → Bool) := fun i =>
    (decide (x i%3 = 1),fun k => decide (T^[k.val+1] (x i)%2 = 1))
  let G : Bool × (Fin j → Bool) → ℚ := fun p => w true * ∏ k, w (p.2 k)
  have inj : Set.InjOn Φ ↑s := by
    intro a ha b hb hab
    have p : (x a%3 = 1 ↔ x b%3 = 1) := by
      simpa [Φ] using congrArg Prod.fst hab
    apply hinj ha hb
    apply shell_code ht (hx a ha).1 (hx a ha).2 (hx b hb).1 (hx b hb).2
    · have := h3 a ha
      have := h3 b hb
      omega
    intro i hi
    cases i with
    | zero => simpa using (h2 a ha).trans (h2 b hb).symm
    | succ k =>
      have h : (T^[k+1] (x a)%2 = 1 ↔ T^[k+1] (x b)%2 = 1) := by
        have h' := congrFun (congrArg Prod.snd hab) (⟨k,by omega⟩ : Fin j)
        change decide (T^[k+1] (x a)%2 = 1) = decide (T^[k+1] (x b)%2 = 1) at h'
        constructor
        · intro he
          exact of_decide_eq_true (h'.symm.trans (decide_eq_true he))
        · intro he
          exact of_decide_eq_true (h'.trans (decide_eq_true he))
      change T^[k+1] (x a)%2 = T^[k+1] (x b)%2
      omega
  calc
    _ = ∑ i ∈ s, G (Φ i) := by
      apply sum_congr rfl
      intro i hi
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, iterate_zero_apply, h2 i hi, decide_true, Fin.val_succ]
      rfl
    _ ≤ ∑ p, G p := bound_by_inj Φ G inj (fun _ _ => mem_univ _) fun p _ =>
      mul_nonneg (hw true) (bit_nonneg hw p.2)
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      dsimp [G]
      rw [← mul_sum,bit_sum]
      ring

lemma all_shells {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (J : ℕ → ℕ) (b : ℕ) (hJ : ∀ i ∈ s, b+1 ≤ J i)
    (hx : ∀ i ∈ s, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i)) :
    (∑ i ∈ s, ∏ k : Fin (J i), w (decide (T^[k.val] (x i)%2 = 1))) ≤
        2*(6124/10000 : ℚ)*(483/500)^b*(500/17) := by
  let r := (483:ℚ)/500
  let N := s.sup J + 1
  let f := fun i => J i - (b+1)
  have hf : ∀ i ∈ s, f i ∈ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (le_sup hi)))
  have wp : ∀ c, 0 ≤ w c := by intro c; rw [hw]; split <;> norm_num
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (b := ∑ j ∈ range N, 2*(6124/10000:ℚ)*r^b*r^j) ?_ ?_
  · apply sum_le_sum
    intro j _
    let u := s.filter fun i => f i = j
    have hs : ∀ i ∈ u, i ∈ s := fun i hi => (mem_filter.mp hi).1
    have hj : ∀ i ∈ u, J i = b+j+1 := by
      intro i hi
      have := (mem_filter.mp hi).2
      have := hJ i (hs i hi)
      dsimp [f] at *
      omega
    have hiu : Set.InjOn x ↑u := fun i hi k hk h => hinj (hs i hi) (hs k hk) h
    have ht' := single_shell ht wp (b+j) hiu (fun i hi => h2 i (hs i hi))
      (fun i hi => h3 i (hs i hi)) (fun i hi => by rw [← hj i hi]; exact hx i (hs i hi))
    refine le_trans (le_of_eq ?_) (le_trans ht' (le_of_eq ?_))
    · apply sum_congr rfl
      intro i hi
      rw [hj i hi]
    · rw [hw true,hw false,pow_add]
      norm_num [r]
      ring
  · rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [r]; positivity)
    have he := geom_sum_mul r N
    have hp : 0 ≤ r^N := by dsimp [r]; positivity
    dsimp [r] at *
    linarith

lemma step_bounds {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (x : ℕ) :
    x ≤ 2*T x ∧ T x ≤ 2*x ∧
    (x%2 = 1 → x ≤ T x) ∧ (x%2 = 1 ∨ x%3 ≠ 0 → T x%3 ≠ 0) := by
  rw [ht]
  split <;> omega

lemma suffix_three {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) {i j : ℕ} (hi : x i%2 = 1) (hij : i < j) :
    x j%3 ≠ 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [hs]
    apply (step_bounds ht _).2.2.2
    rcases (show i ≤ j by omega).eq_or_lt with e | e
    · exact .inl (e ▸ hi)
    exact .inr (ih e)

lemma shell_interval {a b : ℕ} (h : 3*2^b ≤ a) :
    let j := Nat.log 2 (a/3)
    b ≤ j ∧ 3*2^j ≤ a ∧ a < 6*2^j := by
  have hd : 2^b ≤ a/3 := by omega
  have hp : 0 < a/3 := lt_of_lt_of_le (by positivity) hd
  have hu := Nat.lt_pow_succ_log_self (b:=2) (by decide) (a/3)
  rw [pow_succ] at hu
  have hl := Nat.pow_log_le_self 2 hp.ne'
  exact ⟨Nat.le_log_of_pow_le (by decide) hd,by omega,by omega⟩

lemma clock_growth {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (J : ℕ → ℕ) {L : ℕ} (hj : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i))
    {i j : ℕ} (hi : x i%2 = 1) (he : i < j) (hl : j < L) : i + J i < j + J j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have u := (hj (j+1) hl).2
    have d := (hj j (by omega)).1
    have s := step_bounds ht (x j)
    rw [← hs] at s
    rcases (show i ≤ j by omega).eq_or_lt with e | e
    · subst j
      have hi' := s.2.2.1 hi
      have : J i ≤ J (i+1) := by
        by_contra! h
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show J (i+1)+1 ≤ J i by omega)
        rw [pow_succ] at p
        omega
      omega
    · have pr := ih e (by omega)
      have : J j ≤ J (j+1)+1 := by
        by_contra! h
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show J (j+1)+2 ≤ J j by omega)
        rw [pow_add] at p
        norm_num at p
        omega
      omega

lemma clock_inj {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {J : ℕ → ℕ} {L : ℕ} (hj : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i))
    {s : Finset ℕ} (hi : ∀ i ∈ s, i < L ∧ x i%2 = 1) :
    Set.InjOn (fun i => i+J i) ↑s := by
  intro i h j k e
  rcases lt_trichotomy i j with l | l | l
  · exact ((clock_growth ht hs J hj (hi i h).2 l (hi j k).1).ne e).elim
  · exact l
  exact ((clock_growth ht hs J hj (hi j k).2 l (hi i h).1).ne e.symm).elim

lemma path_iter {T x : ℕ → ℕ} (hs : ∀ i, x (i+1) = T (x i)) (i j : ℕ) :
    x (i+j) = T^[j] (x i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,hs,ih,iterate_succ_apply']

lemma fresh_inj {T x : ℕ → ℕ} (hs : ∀ i, x (i+1) = T (x i))
    {b L : ℕ} (hx : ∀ i < L, b ≤ x i) (hl : x L < b) :
    Set.InjOn x (↑(range L)) := by
  have go : ∀ i j, i < j → j < L → x i = x j → False := by
    intro i j h k e
    have eq := path_iter hs i (L-j)
    rw [e,← path_iter hs j, Nat.add_sub_of_le k.le] at eq
    exact hl.not_ge (eq ▸ hx (i+(L-j)) (by omega))
  intro i hi j hj e
  rcases lt_trichotomy i j with l | l | l
  · exact (go i j l (mem_range.mp hj) e).elim
  · exact l
  exact (go j i l (mem_range.mp hi) e.symm).elim

lemma recip_step {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {x : ℕ} (hx : 0 < x) :
    2*(1/(x:ℚ)) ≤ 1/(T x:ℚ) + 3/2 * (if x%2 = 1 then 1/(x:ℚ) else 0) := by
  have hu := step_bounds ht x
  have hy : 0 < T x := by omega
  have hu' : (T x:ℚ) ≤ 2*x := by exact_mod_cast hu.2.1
  by_cases h : x%2=1
  · rw [if_pos h]
    field_simp
    linarith
  rw [if_neg h]
  have he : (x:ℚ) = 2*T x := by
    exact_mod_cast (show x = 2*T x by rw [ht,if_pos (by omega)]; omega)
  field_simp
  linarith

lemma recip_all {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hx : ∀ i < L, 0 < x i) :
    (∑ i ∈ range L, 1/(x i:ℚ)) ≤ 1/(x L:ℚ) +
       3/2 * ∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ) := by
  rw [sum_filter]
  induction L with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ,hs l]
    linarith [ih (fun i h => hx i (by omega)),recip_step ht (hx l (by omega))]

lemma inner_total {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hp : ∀ i < L, 0 < x i) (hinj : Set.InjOn x ↑(range L))
    (J : ℕ → ℕ) (b : ℕ) (hJ : ∀ i < L, b+1 ≤ J i)
    (hx : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i))
    (s : Finset ℕ) (hi : ∀ i ∈ s, i < L ∧ x i%2 = 1)
    (h3 : ∀ i ∈ s, x i%3 ≠ 0) (he : ∀ i ∈ s, i+J i < L) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤
       (∑ i ∈ range L, 1/(x i:ℚ))/5 + 2*(6124/10000 : ℚ)*(483/500)^b*(500/17)/3 := by
  let w := fun c : Bool => if c then (6124:ℚ)/10000 else 3536/10000
  let W := fun i => ∏ k : Fin (J i), w (decide (T^[k.val] (x i)%2 = 1))
  let F := fun i => i + J i
  let g := fun i => 1/(x i:ℚ)
  have hw : (∑ i ∈ s, W i) ≤ 2*(6124/10000 : ℚ)*(483/500)^b*(500/17) :=
    all_shells ht (w:=w) (fun _ => rfl)
      (show Set.InjOn x ↑s from hinj.mono (fun i h => mem_range.mpr (hi i h).1))
      (fun i h => (hi i h).2) h3 J b (fun i h => hJ i (hi i h).1)
      (fun i h => hx i (hi i h).1)
  have hg : (∑ i ∈ s, g (F i)) ≤ ∑ i ∈ range L, g i :=
    bound_by_inj F g (clock_inj ht hs hx hi) (fun i h => mem_range.mpr (he i h))
      (fun i _ => by dsimp [g]; positivity)
  refine le_trans (b := ∑ i ∈ s, (g (F i)/5 + W i/3)) ?_ ?_
  · apply sum_le_sum
    intro i h
    have hz : 0 < T^[J i] (x i) := by rw [← path_iter hs i];exact hp _ (he i h)
    have e := one_charge ht (w:=w) (fun _ => rfl) (J i) (x i) (hx i (hi i h).1).1 hz
    change _ ≤ 1/(x (i+J i):ℚ)/5 + W i/3
    rw [path_iter hs i]
    change _ ≤ 1/(5*(T^[J i] (x i):ℚ)) + W i/3 at e
    rw [show 1/(T^[J i] (x i):ℚ)/5 = 1/(5*(T^[J i] (x i):ℚ)) by field_simp]
    exact e
  rw [sum_add_distrib,← sum_div,← sum_div]
  exact add_le_add (div_le_div_of_nonneg_right hg (by norm_num)) (div_le_div_of_nonneg_right hw (by norm_num))

lemma edge_term {x d j : ℕ} (hx : 3*2^j ≤ x) (hd : d ≤ j) (hj : 316 ≤ j) :
    1/(x:ℚ) ≤ (3/4:ℚ)^d / 2^158 := by
  have xp : (2:ℚ)^j ≤ x := by exact_mod_cast (show 2^j ≤ x by omega)
  have hxp : 0 < (x:ℚ) := lt_of_lt_of_le (by positivity) xp
  have hpow : (2:ℚ)^158 ≤ (3/2:ℚ)^j :=
    le_trans (b:=(3/2:ℚ)^316) (by
      rw [show (316:ℕ) = 2*158 by decide,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 158) (pow_le_pow_right₀ (by norm_num) hj)
  have h3 : (3/4:ℚ)^j ≤ (3/4:ℚ)^d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  rw [div_le_div_iff₀ hxp (by positivity), one_mul]
  calc
    _ ≤ (3/2:ℚ)^j := hpow
    _ = (3/4:ℚ)^j * 2^j := by rw [← mul_pow];norm_num
    _ ≤ _ := mul_le_mul h3 xp (by positivity) (by positivity)

lemma edges_sum {x J : ℕ → ℕ} {L : ℕ} {s : Finset ℕ}
    (hi : ∀ i ∈ s, i < L ∧ L ≤ i + J i)
    (hx : ∀ i ∈ s, 3*2^(J i) ≤ x i)
    (hj : ∀ i ∈ s, 316 ≤ J i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 4/(2:ℚ)^158 := by
  let r := (3:ℚ)/4
  refine le_trans (b:=∑ i ∈ s, r^(L-1-i) / 2^158) ?_ ?_
  · exact sum_le_sum fun i h => edge_term (hx i h) (by have := hi i h; omega) (hj i h)
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b:=∑ i ∈ range L, r^(L-1-i)) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun i h => mem_range.mpr (hi i h).1
    · intro i _ _; dsimp [r];positivity
  rw [sum_range_reflect (fun i => r^i)]
  have hg := geom_sum_mul r L
  have hp : 0 ≤ r^L := by dsimp [r];positivity
  dsimp [r] at *
  linarith

lemma threes_sum {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {s : Finset ℕ} (h : ∀ i ∈ s, x i%2 = 1 ∧ x i%3 = 0 ∧ 3*2^316 ≤ x i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 1/(2:ℚ)^158 := by
  have hu : Set.InjOn (fun _ : ℕ => 0) ↑s := by
    intro i hi j hj _
    rcases lt_trichotomy i j with l|l|l
    · exact (suffix_three ht hs (h i hi).1 l (h j hj).2.1).elim
    · exact l
    exact (suffix_three ht hs (h j hj).1 l (h i hi).2.1).elim
  have hg := bound_by_inj (t := {0}) (fun _ : ℕ => 0) (fun _ => 1/(2:ℚ)^158)
    hu (by simp) (fun i _ => by positivity)
  rw [sum_singleton] at hg
  refine le_trans (sum_le_sum ?_) hg
  intro i hi
  have he := edge_term (d:=0) (j:=316) (h i hi).2.2 (by decide) le_rfl
  rw [pow_zero] at he
  exact he

lemma block_number :
    2*(6124/10000 : ℚ)*(483/500)^315*(500/17)/3 ≤ 223/1000000 := by
  have h : (483/500:ℚ)^45 ≤ 2109/10000 := by norm_num
  have p := pow_le_pow_left₀ (by positivity) h 7
  rw [show (315:ℕ) = 45*7 by decide,pow_mul]
  linarith

lemma high_path {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) {L : ℕ}
    (hx : ∀ i < L, 3*2^316 ≤ x i) (he : x L < 3*2^316) :
    (∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ)) ≤ 32/100000 := by
  by_cases h0 : L = 0
  · subst L;norm_num
  have hp : ∀ i < L, 0 < x i := fun i h => lt_of_lt_of_le (by positivity) (hx i h)
  have hz : 1/(x L:ℚ) ≤ 1/(2:ℚ)^158 := by
    have h : x (L-1) ≤ 2*x L := by
      have h := (step_bounds ht (x (L-1))).1
      rw [← hs, Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
      exact h
    have hc : 2^158 ≤ x L := by have := hx (L-1) (by omega); omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hc)
  let J := fun i => Nat.log 2 (x i/3)
  have hj : ∀ i < L, 316 ≤ J i := fun i h => (shell_interval (hx i h)).1
  have hu : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i) :=
    fun i h => (shell_interval (hx i h)).2
  let s := (range L).filter (fun i => x i%2=1)
  let p := fun i => x i%3 ≠ 0
  let q := fun i => i+J i < L
  let f := fun i => 1/(x i:ℚ)
  have si : ∀ i ∈ s, i < L ∧ x i%2 = 1 := by simp [s]
  have sm : ∀ i ∈ s.filter p, i < L ∧ x i%2 = 1 := fun i h => si i (mem_filter.mp h).1
  have hbad : (∑ i ∈ s.filter (fun i => ¬p i), f i) ≤ 1/(2:ℚ)^158 := by
    apply threes_sum ht hs
    intro i hi
    have h := si i (mem_filter.mp hi).1
    exact ⟨h.2,not_not.mp (mem_filter.mp hi).2,hx i h.1⟩
  have hb : (∑ i ∈ (s.filter p).filter (fun i => ¬q i), f i) ≤ 4/(2:ℚ)^158 := by
    refine edges_sum (x:=x) (J:=J) (L:=L) ?_ ?_ ?_
    · exact fun i h => ⟨(sm i (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
    · exact fun i h => (hu i (sm i (mem_filter.mp h).1).1).1
    exact fun i h => hj i (sm i (mem_filter.mp h).1).1
  have hg := inner_total ht hs L hp (fresh_inj hs hx he) J 315 hj hu
    ((s.filter p).filter q) (fun i h => sm i (mem_filter.mp h).1)
    (fun i h => (mem_filter.mp (mem_filter.mp h).1).2) (fun i h => (mem_filter.mp h).2)
  have hs1 := sum_filter_add_sum_filter_not s p f
  have hs2 := sum_filter_add_sum_filter_not (s.filter p) q f
  have hr := recip_all ht hs L hp
  change (∑ i ∈ (s.filter p).filter q, f i) ≤ _ at hg
  change _ ≤ _ + 3/2 * ∑ i ∈ s, f i at hr
  change (∑ i ∈ s, f i) ≤ _
  have hnum := hg.trans (add_le_add le_rfl block_number)
  norm_num at hz hbad hb
  rw [← one_div] at hz
  linarith only [hr,hz,hbad,hb,hnum,hs1,hs2]

-- Adapted to finite ranges from @tharunekam, FleetCertificate.prod_one_add_mul_one_sub_sum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean#L3586-L3606 (via LTS Wiki)
lemma prod_one_add_mul_one_sub_sum (x : ℕ → ℚ)
    (nonnegative : ∀ q, 0 ≤ x q) (n : ℕ) :
    (∏ q ∈ range n, (1 + x q)) * (1 - ∑ q ∈ range n, x q) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := ∑ q ∈ range n, x q
    let p := ∏ q ∈ range n, (1 + x q)
    have hu : 0 ≤ u := sum_nonneg fun q _ => nonnegative q
    have hp : 0 ≤ p := prod_nonneg fun q _ => add_nonneg zero_le_one (nonnegative q)
    have step : (1 + x n) * (1 - (u + x n)) ≤ 1 - u := by
      nlinarith only [sq_nonneg (x n), mul_nonneg (nonnegative n) hu]
    rw [prod_range_succ,sum_range_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left step hp).trans ih

lemma medium_path {x : ℕ → ℕ} {m : ℕ} (hm : m ≤ 65536)
    (hx : ∀ i < m, 2^32 ≤ x i) :
    (∑ i ∈ (range m).filter (fun i => x i%2 = 1), 1/(x i:ℚ)) ≤ 1/65536 := by
  rw [sum_filter]
  refine le_trans (b := ∑ _i ∈ range m, 1/(2:ℚ)^32) ?_ ?_
  · apply sum_le_sum
    intro i h
    split
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx i (mem_range.mp h))
    positivity
  rw [sum_const,card_range,nsmul_eq_mul]
  have h : (m:ℚ) ≤ 65536 := by exact_mod_cast hm
  norm_num
  linarith

lemma combined_sum {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {l m : ℕ} (hx : ∀ i < l, 3*2^316 ≤ x i) (he : x l < 3*2^316)
    (hm : m ≤ 65536) (hu : ∀ i < m, 2^32 ≤ x (l+i)) :
    (∑ i ∈ range (l+m), (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3) ≤ 34/300000 := by
  have h1 := high_path ht hs hx he
  have h2 := medium_path (x:=fun i => x (l+i)) hm hu
  rw [sum_filter] at h1 h2
  rw [← sum_div,sum_range_add]
  linarith

lemma prefix_prod {x : ℕ → ℕ} {k : ℕ}
    (hb : (∑ i ∈ range k, (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3) ≤ 34/300000) :
    (∏ i ∈ range k, (1 + (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3)) * (1253/1000) ≤
      (2:ℚ)^61/(3^32*993) := by
  let f := fun i => (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3
  let p := ∏ i ∈ range k, (1 + f i)
  have hf : ∀ i, 0 ≤ f i := by intro i;dsimp [f];split <;> positivity
  have hp : 0 ≤ p := prod_nonneg fun i _ => add_nonneg zero_le_one (hf i)
  have hs : 1-34/300000 ≤ 1-∑ i ∈ range k, f i := sub_le_sub_left hb 1
  have ha : p*(1-34/300000) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs hp).trans (prod_one_add_mul_one_sub_sum f hf k)
  change p*(1253/1000) ≤ _
  linarith

lemma halves_step (x k : ℕ) : halvings x (k+1) =
    halvings (collatz x) k + (if x%2=0 then 1 else 0) := by
  unfold halvings
  rw [card_filter,card_filter,sum_range_succ']
  simp only [iterate_succ_apply,iterate_zero_apply]
  rfl

lemma shortcut_pair {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (he : collatz^[k] n = 1)
    (hf : ∀ i < k, collatz^[i] n ≠ 1) :
    ∃ j < k, 1 ≤ T n ∧ collatz^[j] (T n) = 1 ∧ (∀ i < j, collatz^[i] (T n) ≠ 1) ∧
      ((2:ℚ)^halvings n k / (3^(k-halvings n k)*n)) =
      ((2:ℚ)^halvings (T n) j / (3^(j-halvings (T n) j)*(T n))) *
        (1 + (if n%2 = 1 then 1/(n:ℚ) else 0)/3) := by
  have hp := (step_bounds ht n).1
  cases k with
  | zero => omega
  | succ k =>
    by_cases h : n%2=0
    · have ht' : collatz n = T n := by simp only [collatz,ht,h,if_true]
      refine ⟨k,by omega,by omega,?_,?_,?_⟩
      · rwa [iterate_succ_apply,ht'] at he
      · intro i hi
        simpa only [iterate_succ_apply,ht'] using hf (i+1) (by omega)
      rw [halves_step,if_pos h,ht',Nat.add_sub_add_right,pow_succ]
      have d : (n:ℚ) = 2*T n := by
        exact_mod_cast (show n = 2*T n by rw [ht,if_pos h];omega)
      rw [if_neg (by omega : ¬ n%2=1),d]
      have : 0 < T n := by omega
      field_simp
      ring
    have ha : collatz n = 3*n+1 := by rw [collatz,if_neg h]
    have hb : collatz n%2 = 0 := by omega
    have hc : collatz (collatz n) = T n := by
      rw [collatz,if_pos hb,ht,if_neg h,ha]
    cases k with
    | zero =>
      rw [iterate_succ_apply,iterate_zero_apply] at he
      omega
    | succ j =>
      refine ⟨j,by omega,by omega,?_,?_,?_⟩
      · rwa [iterate_succ_apply,iterate_succ_apply,hc] at he
      · intro i hi
        simpa only [iterate_succ_apply,hc] using hf (i+2) (by omega)
      rw [halves_step,if_neg h,add_zero,halves_step,if_pos hb,hc]
      have hu : halvings (T n) j ≤ j := by
        exact (card_filter_le _ _).trans (by rw [card_range])
      rw [show j.succ.succ - (halvings (T n) j + 1) = j-halvings (T n) j+1 by omega,
          pow_succ,pow_succ (3:ℚ),if_pos (show n%2=1 by omega)]
      have d : 2*(T n:ℚ) = 3*n + 1 := by
        exact_mod_cast (show 2*T n = 3*n+1 by rw [ht,if_neg h];omega)
      have : 0 < T n := by omega
      have : 0 < n := by omega
      field_simp
      linear_combination (norm := ring) d

lemma ordinary_to_shortcut {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n k : ℕ} (hn : 1 ≤ n) (he : collatz^[k] n = 1)
    (hf : ∀ i < k, collatz^[i] n ≠ 1) :
    ∃ l, T^[l] n = 1 ∧ (∀ i < l, T^[i] n ≠ 1) ∧
      ((2:ℚ)^halvings n k / (3^(k-halvings n k)*n)) =
      ∏ i ∈ range l, (1 + (if (T^[i] n)%2=1 then 1/((T^[i] n):ℚ) else 0)/3) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h : k = 0
    · subst k
      rw [iterate_zero_apply] at he
      subst n
      exact ⟨0,by simp,by simp,by simp [halvings]⟩
    obtain ⟨j,hj,htn,ej,fj,eq⟩ := shortcut_pair ht hn (by omega) he hf
    obtain ⟨l,el,fl,eq'⟩ := ih j hj htn ej fj
    refine ⟨l+1,by rwa [iterate_succ_apply],?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hf 0 (by omega)
      | succ i => rw [iterate_succ_apply];exact fl i (by omega)
    rw [eq,eq',prod_range_succ']
    simp only [iterate_succ_apply,iterate_zero_apply]
    rfl

lemma entry_bound {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 3*2^316 → ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32)
    (he : ∃ i, x i = 1) :
    ∃ d, x d < 2^32 ∧
      (∑ i ∈ range d, (if x i%2=1 then 1/(x i:ℚ) else 0)/3) ≤ 34/300000 := by
  have hh : ∃ i, x i < 3*2^316 := by
    obtain ⟨i,h⟩ := he
    have : 0 < (2:ℕ)^316 := by positivity
    exact ⟨i,by omega⟩
  let l := Nat.find hh
  have hl : x l < 3*2^316 := Nat.find_spec hh
  have hbig : ∀ i < l, 3*2^316 ≤ x i := fun i h => le_of_not_gt (Nat.find_min hh h)
  have ha : ∃ j, j ≤ 65536 ∧ x (l+j) < 2^32 := by
    by_cases h : x l < 2^32
    · exact ⟨0,by decide,h⟩
    obtain ⟨j,hj,hj'⟩ := h2 (x l) (by omega) hl
    exact ⟨j,hj,by rwa [path_iter hs]⟩
  let m := Nat.find ha
  have hm : m ≤ 65536 ∧ x (l+m) < 2^32 := Nat.find_spec ha
  have hu : ∀ i < m, 2^32 ≤ x (l+i) := by
    intro i hi
    exact le_of_not_gt (fun h => Nat.find_min ha hi ⟨le_trans hi.le hm.1,h⟩)
  exact ⟨l+m,hm.2,combined_sum ht hs hbig hl hm.1 hu⟩

lemma end_product {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (hn : 1 ≤ x 0)
    (h1 : ∀ n : ℕ, 1 ≤ n → n < 2^32 → ∃ k : ℕ, k ≤ 2048 ∧ T^[k] n = 1 ∧
      let r := ∏ i ∈ range k, (1 + (if T^[i] n%2 = 1 then 1/((T^[i] n):ℚ) else 0)/3)
      r ≤ (2:ℚ)^61/(3^32*993) ∧ (n%3 ≠ 0 → r ≤ 1253/1000))
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 3*2^316 → ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32)
    {r : ℕ} (he : x r = 1) (hf : ∀ i < r, x i ≠ 1) :
    (∏ i ∈ range r, (1 + (if x i%2=1 then 1/(x i:ℚ) else 0)/3)) ≤
      (2:ℚ)^61/(3^32*993) := by
  have hp : ∀ i, 1 ≤ x i := by
    intro i
    induction i with
    | zero => exact hn
    | succ i ih =>
      have hd := (step_bounds ht (x i)).1
      rw [hs]
      omega
  obtain ⟨d,hd,hb⟩ := entry_bound ht hs h2 ⟨r,he⟩
  obtain ⟨k,_,hk,htop,hbetter⟩ := h1 (x d) (hp d) hd
  have hdk : x (d+k) = 1 := by rwa [path_iter hs]
  have hr : r ≤ d+k := le_of_not_gt (fun h => hf (d+k) h hdk)
  let f : ℕ → ℚ := fun i => 1 + (if x i%2=1 then 1/(x i:ℚ) else 0)/3
  have fp : ∀ i, 1 ≤ f i := by
    intro i
    apply le_add_of_nonneg_right
    split <;> positivity
  have fn : ∀ i, 0 ≤ f i := fun i => zero_le_one.trans (fp i)
  have hle : (∏ i ∈ range r, f i) ≤ ∏ i ∈ range (d+k), f i :=
    prod_le_prod_of_subset_of_one_le (range_mono hr) (fun i _ => fn i) (fun i _ _ => fp i)
  apply hle.trans
  rw [prod_range_add]
  have eq : (∏ i ∈ range k, f (d+i)) =
      ∏ i ∈ range k, (1 + (if T^[i] (x d)%2=1 then 1/((T^[i] (x d)):ℚ) else 0)/3) := by
    apply prod_congr rfl
    intro i _
    dsimp [f]
    rw [path_iter hs d]
  rw [eq]
  by_cases h : x d%3 ≠ 0
  · exact (mul_le_mul_of_nonneg_left (hbetter h) (prod_nonneg fun i _ => fn i)).trans (prefix_prod hb)
  have ez : (∏ i ∈ range d, f i) = 1 := by
    apply prod_eq_one
    intro i hi
    have e : ¬ x i%2=1 := fun h' => h (suffix_three ht hs h' (mem_range.mp hi))
    simp [f,e]
  rw [ez,one_mul]
  exact htop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127789.main := by
  intro h1 h2 n k hn he hf
  let T : ℕ → ℕ := fun a => if a%2 = 0 then a/2 else (3*a+1)/2
  have ht : ∀ a, T a = if a%2 = 0 then a/2 else (3*a+1)/2 := fun _ => rfl
  obtain ⟨r,hr,hr',h⟩ := ordinary_to_shortcut ht hn he hf
  rw [h]
  exact end_product ht (x:=fun i => T^[i] n) (fun i => iterate_succ_apply' T i n) hn h1 h2 hr hr'

end OMA.R_oeis_a127789_R1
