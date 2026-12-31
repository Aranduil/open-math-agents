import OMAStatements.S_oeis_a381762

-- Reduction oeis-a381762.R1 of A381762: Numbers k such that S(k) sets a new record, where S(k) denotes the sum of the reciprocals of odd elements in the Collatz sequence 
-- Credit: @TheWaler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381762_R1

-- Two bounded arithmetic tests. H1 concerns the sum up to the first
-- arrival at 1, omitting the contribution from 1. H2 is a bounded
-- descent question. Both tests exclude multiples of 3.
-- The bridge also covers trajectories that never reach 1.
-- For the modulus 3 idea see math3matica in note 806789. We use
-- the infinite-value observation by futurum-dev in note 1600862.

open Finset Function OMA.S_oeis_a381762

def H1 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 0 < n → n < 2^32 → n%3 ≠ 0 →
    ∃ k ≤ 2048, T^[k] n = 1 ∧ (∀ i < k, 1 < T^[i] n) ∧
      (∑ i ∈ (range k).filter (fun i => T^[i] n%2=1), 1/(T^[i] n:ℚ)) ≤ 689504/1000000

def H2 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 2^32 ≤ n → n < 3*2^307 → n%3 ≠ 0 →
    ∃ k ≤ 65536, T^[k] n < 2^32

-- Adapted from our A127789 reduction, commit e13b8a1 on the TheWaler
-- fork of open-math-agents. The parity-block idea is inspired by
-- Nikzad, Frinkle and Bagherzadeh, Hexagon 2611.00033, §§2.1 and 2.2.
-- Here we absorb the affine term inside the odd weight while the orbit
-- stays high, charge a quarter of each endpoint, and permit arbitrary
-- prefixes of injective paths including ones that never return.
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
    {w : Bool → ℚ} (hw : ∀ b, w b = if b then 612373/1000000 else 353554/1000000)
    (j x : ℕ) (hx : ∀ i < j, 1000000 ≤ T^[i] x) :
    (T^[j] x : ℚ) ≤ (x:ℚ) * 4^j *
        (∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1)))^2 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let a := w (decide (x%2 = 1))
    have hstep : (T x : ℚ) ≤ 4*a^2*x := by
      have xp : 1000000 ≤ (x:ℚ) := by
        exact_mod_cast (show 1000000 ≤ x from hx 0 (by omega))
      dsimp [a]
      by_cases h : x%2=0
      · have hz : 2*(T x : ℚ) = x := by exact_mod_cast (show 2*T x = x by rw [ht, if_pos h]; omega)
        norm_num [h,hw]
        linarith
      · have hz : 2*(T x : ℚ) = 3*x+1 := by
          exact_mod_cast (show 2*T x = 3*x+1 by rw [ht,if_neg h]; omega)
        norm_num [show x%2=1 by omega,hw]
        linarith
    rw [iterate_succ_apply, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, iterate_zero_apply, iterate_succ_apply]
    refine (ih (T x) (fun i h => hx (i+1) (by omega))).trans ?_
    have hc := mul_le_mul_of_nonneg_right hstep (show 0 ≤ (4:ℚ)^j by positivity)
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
    dsimp [a]
    rw [pow_succ (4:ℚ)]
    exact le_of_eq (by ring!)

lemma charge_arith {x y W : ℚ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ W)
    (h : 9*y ≤ x^3*W^2) : 1/x ≤ 1/(4*y) + W*(77/300) := by
  let t := x*W*(77/300)
  have ht : 16*y ≤ 27*x*t^2 := by dsimp [t];linarith
  have hp : 27*t^2*(1-t) ≤ 4 := by
    linarith [mul_nonneg (sq_nonneg (3*t-2)) (show 0 ≤ 3*t+1 by dsimp [t];positivity)]
  have hb : 4*y*(1-t) ≤ x := by
    by_cases h1 : t ≤ 1
    · linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hp hx.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hx.le
  dsimp [t] at hb
  field_simp
  linarith

lemma one_charge {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b, w b = if b then 612373/1000000 else 353554/1000000)
    (j x : ℕ) (hx : 3*2^j ≤ x) (hy : 0 < T^[j] x)
    (hb : ∀ i < j, 1000000 ≤ T^[i] x) :
    1/(x:ℚ) ≤ 1/(4*(T^[j] x:ℚ)) +
      (∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1)))*(77/300) := by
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
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 xp.le) (sq_nonneg W)
  have hh : (T^[j] x:ℚ) ≤ (x:ℚ)*4^j*W^2 := short_iter_est ht hw j x hb
  change 9*(T^[j] x:ℚ) ≤ (x:ℚ)^3 * W^2
  linarith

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
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 612373/1000000 else 353554/1000000)
    {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (J : ℕ → ℕ) (b : ℕ) (hJ : ∀ i ∈ s, b+1 ≤ J i)
    (hx : ∀ i ∈ s, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i)) :
    (∑ i ∈ s, ∏ k : Fin (J i), w (decide (T^[k.val] (x i)%2 = 1))) ≤
        2*(612373/1000000 : ℚ)*(965927/1000000)^b*(1000000/34073) := by
  let r := (965927:ℚ)/1000000
  let N := s.sup J + 1
  let f := fun i => J i - (b+1)
  have hf : ∀ i ∈ s, f i ∈ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (le_sup hi)))
  have wp : ∀ c, 0 ≤ w c := by intro c; rw [hw]; split <;> norm_num
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (b := ∑ j ∈ range N, 2*(612373/1000000:ℚ)*r^b*r^j) ?_ ?_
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
    {x : ℕ} (hp : 1000000 ≤ x) :
    2*(1/(x:ℚ)) ≤ 1/(T x:ℚ) + 13334/10000 * (if x%2 = 1 then 1/(x:ℚ) else 0) := by
  have hx : 0 < x := by omega
  have hu := step_bounds ht x
  have hy : 0 < T x := by omega
  by_cases h : x%2=1
  · rw [if_pos h]
    have e : 2*(T x:ℚ) = 3*x+1 := by
      exact_mod_cast (show 2*T x = 3*x+1 by rw [ht,if_neg (by omega)];omega)
    have b : (1000000:ℚ) ≤ x := by exact_mod_cast hp
    field_simp
    linarith
  rw [if_neg h]
  have he : (x:ℚ) = 2*T x := by
    exact_mod_cast (show x = 2*T x by rw [ht,if_pos (by omega)]; omega)
  field_simp
  linarith

lemma recip_all {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hx : ∀ i < L, 1000000 ≤ x i) :
    (∑ i ∈ range L, 1/(x i:ℚ)) ≤ 1/(x L:ℚ) +
       13334/10000 * ∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ) := by
  rw [sum_filter]
  induction L with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ,hs l]
    linarith [ih (fun i h => hx i (by omega)),recip_step ht (hx l (by omega))]

lemma inner_total {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hp : ∀ i < L, 1000000 ≤ x i) (hinj : Set.InjOn x ↑(range L))
    (J : ℕ → ℕ) (b : ℕ) (hJ : ∀ i < L, b+1 ≤ J i)
    (hx : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i))
    (s : Finset ℕ) (hi : ∀ i ∈ s, i < L ∧ x i%2 = 1)
    (h3 : ∀ i ∈ s, x i%3 ≠ 0) (he : ∀ i ∈ s, i+J i < L) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤
       (∑ i ∈ range L, 1/(x i:ℚ))/4 + 2*(612373/1000000 : ℚ)*(965927/1000000)^b*(1000000/34073)*(77/300) := by
  let w := fun c : Bool => if c then (612373:ℚ)/1000000 else 353554/1000000
  let W := fun i => ∏ k : Fin (J i), w (decide (T^[k.val] (x i)%2 = 1))
  let F := fun i => i + J i
  let g := fun i => 1/(x i:ℚ)
  have hw : (∑ i ∈ s, W i) ≤ 2*(612373/1000000 : ℚ)*(965927/1000000)^b*(1000000/34073) :=
    all_shells ht (w:=w) (fun _ => rfl)
      (show Set.InjOn x ↑s from hinj.mono (fun i h => mem_range.mpr (hi i h).1))
      (fun i h => (hi i h).2) h3 J b (fun i h => hJ i (hi i h).1)
      (fun i h => hx i (hi i h).1)
  have hg : (∑ i ∈ s, g (F i)) ≤ ∑ i ∈ range L, g i :=
    bound_by_inj F g (clock_inj ht hs hx hi) (fun i h => mem_range.mpr (he i h))
      (fun i _ => by dsimp [g]; positivity)
  refine le_trans (b := ∑ i ∈ s, (g (F i)/4 + W i*(77/300))) ?_ ?_
  · apply sum_le_sum
    intro i h
    have hz : 0 < T^[J i] (x i) := by rw [← path_iter hs i];exact lt_of_lt_of_le (by decide : 0 < 1000000) (hp _ (he i h))
    have e := one_charge ht (w:=w) (fun _ => rfl) (J i) (x i) (hx i (hi i h).1).1 hz
      (by intro k hk;rw [← path_iter hs i];exact hp _ (by have := he i h;omega))
    change _ ≤ 1/(x (i+J i):ℚ)/4 + W i*(77/300)
    rw [path_iter hs i]
    change _ ≤ 1/(4*(T^[J i] (x i):ℚ)) + W i*(77/300) at e
    rw [show 1/(T^[J i] (x i):ℚ)/4 = 1/(4*(T^[J i] (x i):ℚ)) by field_simp]
    exact e
  rw [sum_add_distrib,← sum_div,← sum_mul]
  exact add_le_add (div_le_div_of_nonneg_right hg (by norm_num)) (mul_le_mul_of_nonneg_right hw (by norm_num))

lemma edge_term {x d j : ℕ} (hx : 3*2^j ≤ x) (hd : d ≤ j) (hj : 306 ≤ j) :
    1/(x:ℚ) ≤ (3/4:ℚ)^d / 2^153 := by
  have xp : (2:ℚ)^j ≤ x := by exact_mod_cast (show 2^j ≤ x by omega)
  have hxp : 0 < (x:ℚ) := lt_of_lt_of_le (by positivity) xp
  have hpow : (2:ℚ)^153 ≤ (3/2:ℚ)^j :=
    le_trans (b:=(3/2:ℚ)^306) (by
      rw [show (306:ℕ) = 2*153 by decide,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 153) (pow_le_pow_right₀ (by norm_num) hj)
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
    (hj : ∀ i ∈ s, 306 ≤ J i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 4/(2:ℚ)^153 := by
  let r := (3:ℚ)/4
  refine le_trans (b:=∑ i ∈ s, r^(L-1-i) / 2^153) ?_ ?_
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
    {s : Finset ℕ} (h : ∀ i ∈ s, x i%2 = 1 ∧ x i%3 = 0 ∧ 3*2^306 ≤ x i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 1/(2:ℚ)^153 := by
  have hu : Set.InjOn (fun _ : ℕ => 0) ↑s := by
    intro i hi j hj _
    rcases lt_trichotomy i j with l|l|l
    · exact (suffix_three ht hs (h i hi).1 l (h j hj).2.1).elim
    · exact l
    exact (suffix_three ht hs (h j hj).1 l (h i hi).2.1).elim
  have hg := bound_by_inj (t := {0}) (fun _ : ℕ => 0) (fun _ => 1/(2:ℚ)^153)
    hu (by simp) (fun i _ => by positivity)
  rw [sum_singleton] at hg
  refine le_trans (sum_le_sum ?_) hg
  intro i hi
  have he := edge_term (d:=0) (j:=306) (h i hi).2.2 (by decide) le_rfl
  rw [pow_zero] at he
  exact he

lemma block_number :
    2*(612373/1000000:ℚ)*(965927/1000000)^306*(1000000/34073)*(77/300) ≤ 2282/10000000 := by
  have h : (965927/1000000:ℚ)^51 ≤ 17068/100000 := by norm_num
  have p := pow_le_pow_left₀ (by positivity) h 6
  rw [show (306:ℕ) = 51*6 by decide,pow_mul]
  linarith

lemma high_path {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) {L : ℕ}
    (hx : ∀ i < L, 3*2^307 ≤ x i) (hinj : Set.InjOn x ↑(range L)) :
    (∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ)) ≤ 3425/10000000 := by
  by_cases h0 : L = 0
  · subst L;norm_num
  have hp : ∀ i < L, 1000000 ≤ x i := fun i h => by have := hx i h;omega
  have hz : 1/(x L:ℚ) ≤ 1/(2:ℚ)^153 := by
    have h : x (L-1) ≤ 2*x L := by
      have h := (step_bounds ht (x (L-1))).1
      rw [← hs, Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
      exact h
    have hc : 2^153 ≤ x L := by have := hx (L-1) (by omega); omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hc)
  let J := fun i => Nat.log 2 (x i/3)
  have hj : ∀ i < L, 307 ≤ J i := fun i h => (shell_interval (hx i h)).1
  have hu : ∀ i < L, 3*2^(J i) ≤ x i ∧ x i < 6*2^(J i) :=
    fun i h => (shell_interval (hx i h)).2
  let s := (range L).filter (fun i => x i%2=1)
  let p := fun i => x i%3 ≠ 0
  let q := fun i => i+J i < L
  let f := fun i => 1/(x i:ℚ)
  have si : ∀ i ∈ s, i < L ∧ x i%2 = 1 := by simp [s]
  have sm : ∀ i ∈ s.filter p, i < L ∧ x i%2 = 1 := fun i h => si i (mem_filter.mp h).1
  have hbad : (∑ i ∈ s.filter (fun i => ¬p i), f i) ≤ 1/(2:ℚ)^153 := by
    apply threes_sum ht hs
    intro i hi
    have h := si i (mem_filter.mp hi).1
    exact ⟨h.2,not_not.mp (mem_filter.mp hi).2,by have := hx i h.1;omega⟩
  have hb : (∑ i ∈ (s.filter p).filter (fun i => ¬q i), f i) ≤ 4/(2:ℚ)^153 := by
    refine edges_sum (x:=x) (J:=J) (L:=L) ?_ ?_ ?_
    · exact fun i h => ⟨(sm i (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
    · exact fun i h => (hu i (sm i (mem_filter.mp h).1).1).1
    exact fun i h => le_trans (by decide) (hj i (sm i (mem_filter.mp h).1).1)
  have hg := inner_total ht hs L hp hinj J 306 hj hu
    ((s.filter p).filter q) (fun i h => sm i (mem_filter.mp h).1)
    (fun i h => (mem_filter.mp (mem_filter.mp h).1).2) (fun i h => (mem_filter.mp h).2)
  have hs1 := sum_filter_add_sum_filter_not s p f
  have hs2 := sum_filter_add_sum_filter_not (s.filter p) q f
  have hr := recip_all ht hs L hp
  change (∑ i ∈ (s.filter p).filter q, f i) ≤ _ at hg
  change _ ≤ _ + 13334/10000 * ∑ i ∈ s, f i at hr
  change (∑ i ∈ s, f i) ≤ _
  have hnum := hg.trans (add_le_add le_rfl block_number)
  norm_num at hz hbad hb
  rw [← one_div] at hz
  linarith only [hr,hz,hbad,hb,hnum,hs1,hs2]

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

lemma add_head (f : ℕ → ENNReal) :
    (∑' i : ℕ, f i) = f 0 + ∑' i : ℕ, f (i+1) := by
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [sum_range_succ',add_comm]
      exact le_iSup (fun j => f 0 + ∑ i ∈ range j, f (i+1)) k
  refine iSup_le fun k => ?_
  rw [add_comm,← sum_range_succ']
  exact le_iSup (fun j => ∑ i ∈ range j, f i) (k+1)

lemma sum_start (n : ℕ) :
    reciprocalSum n = (if n%2=1 then (n:ENNReal)⁻¹ else 0) + reciprocalSum (step n) := by
  unfold reciprocalSum
  rw [add_head]
  simp only [iterate_zero_apply,iterate_succ_apply,Nat.odd_iff]

lemma sum_one : reciprocalSum 1 = 1 := by
  have z : reciprocalSum 0 = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    simp [iterate_fixed (show step 0 = 0 from rfl)]
  rw [sum_start,show step 1 = 0 from rfl,z]
  norm_num

lemma next_eq {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n : ℕ} (hn : 1 < n) :
    (n%2=0 → step n = T n) ∧
    (n%2=1 → step n%2 = 0 ∧ step (step n) = T n) := by
  have e : step n = if n%2 = 0 then n/2 else 3*n+1 := by
    simp only [step,if_neg hn.not_ge,Nat.even_iff]
  rw [e,ht]
  constructor
  · intro h;rw [if_pos h,if_pos h]
  intro h
  rw [if_neg (show n%2 ≠ 0 by omega),if_neg (show n%2 ≠ 0 by omega)]
  have he : (3*n+1)%2 = 0 := by omega
  exact ⟨he,by simp [step,Nat.even_iff,he,show ¬3*n+1 ≤ 1 by omega]⟩

lemma sum_next {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n : ℕ} (hn : 1 < n) :
    reciprocalSum n = (if n%2=1 then (n:ENNReal)⁻¹ else 0) + reciprocalSum (T n) := by
  rw [sum_start]
  by_cases he : n%2=0
  · rw [(next_eq ht hn).1 he]
  have h := (next_eq ht hn).2 (by omega)
  rw [sum_start (step n),h.1,h.2]
  norm_num

lemma sum_prefix {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hp : ∀ i < L, 1 < x i) :
    reciprocalSum (x 0) =
      ENNReal.ofReal ((∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ) : ℚ):ℝ) +
      reciprocalSum (x L) := by
  rw [sum_filter]
  induction L with
  | zero => simp
  | succ l ih =>
    have h := hp l (by omega)
    have hx : 0 < (x l:ℝ) := by exact_mod_cast (show 0 < x l by omega)
    rw [ih (fun i k => hp i (by omega)),sum_next ht h,hs l,sum_range_succ,
        Rat.cast_add,ENNReal.ofReal_add,add_assoc]
    · by_cases o : x l%2 = 1
      · rw [if_pos o,if_pos o,one_div,Rat.cast_inv,Rat.cast_natCast,
          ENNReal.ofReal_inv_of_pos hx,ENNReal.ofReal_natCast]
      rw [if_neg o,if_neg o,Rat.cast_zero,ENNReal.ofReal_zero]
    · apply Rat.cast_nonneg.mpr
      exact sum_nonneg fun _ _ => by split <;> positivity
    · apply Rat.cast_nonneg.mpr
      split <;> positivity

lemma scan_time {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (hp : ∀ i, 1 < x i) (k : ℕ) :
    ∃ m, k ≤ m ∧ step^[m] (x 0) = x k := by
  induction k with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨m,h,e⟩ := ih
    rw [hs]
    by_cases he : x k%2=0
    · refine ⟨m+1,by omega,?_⟩
      rw [iterate_succ_apply',e,(next_eq ht (hp k)).1 he]
    refine ⟨m+2,by omega,?_⟩
    rw [iterate_succ_apply',iterate_succ_apply',e,((next_eq ht (hp k)).2 (by omega)).2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma witness_data :
    let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
    T^[61] 993 = 1 ∧ (∀ i : Fin 61, 1 < T^[i.val] 993) ∧
    (689863:ℚ)/1000000 ≤ ∑ i ∈ (range 61).filter (fun i => T^[i] 993%2=1), 1/(T^[i] 993:ℚ) := by
  decide +kernel

lemma ordinary_prefix (n L : ℕ) :
    reciprocalSum n = (∑ i ∈ range L,
      if Odd (step^[i] n) then (step^[i] n:ENNReal)⁻¹ else 0) +
      reciprocalSum (step^[L] n) := by
  induction L with
  | zero => simp
  | succ l ih =>
    rw [ih,sum_start (step^[l] n),sum_range_succ,iterate_succ_apply',add_assoc]
    simp only [Nat.odd_iff]

lemma distinct_path {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (hp : ∀ i, 1 < x i)
    (hf : reciprocalSum (x 0) ≠ ⊤) : Injective x := by
  have fin : ∀ i, reciprocalSum (x i) ≠ ⊤ := by
    intro i
    have eq := sum_prefix ht hs i (fun j _ => hp j)
    exact (ENNReal.add_ne_top.mp (eq ▸ hf)).2
  have weak : ∀ i, reciprocalSum (x (i+1)) ≤ reciprocalSum (x i) := by
    intro i
    rw [hs,sum_next ht (hp i)]
    exact le_add_self
  have mono : Antitone (fun i => reciprocalSum (x i)) := antitone_nat_of_succ_le weak
  have jump : ∀ i, reciprocalSum (x i) ≤ reciprocalSum (x (i+1)) → x (i+1) < x i := by
    intro i h
    have hi := hp i
    by_cases h2 : x i%2=0
    · rw [hs,ht,if_pos h2]
      omega
    have ht' : 0 < (x i:ENNReal)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    have p := ENNReal.add_lt_add_right (fin (i+1)) ht'
    rw [zero_add,hs] at p
    rw [sum_next ht hi,if_pos (by omega),hs] at h
    exact (p.not_ge h).elim
  have go : ∀ i j, i < j → reciprocalSum (x i) ≤ reciprocalSum (x j) → x j < x i := by
    intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro h hj
      have e := jump j ((mono (show i ≤ j by omega)).trans hj)
      rcases (show i ≤ j by omega).eq_or_lt with he|he
      · exact he.symm ▸ e
      exact e.trans (ih he (hj.trans (weak j)))
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((go i j h (by rw [e])).ne e.symm).elim
  · exact h
  exact ((go j i h (by rw [e])).ne e).elim

lemma high_infinite {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (hp : ∀ i, 3*2^307 ≤ x i)
    (hf : reciprocalSum (x 0) ≠ ⊤) :
    reciprocalSum (x 0) ≤ ENNReal.ofReal (3425/10000000) := by
  have hi : ∀ i, 1 < x i := fun i => by have := hp i;omega
  have inj := distinct_path ht hs hi hf
  apply ENNReal.tsum_le_of_sum_range_le
  intro k
  obtain ⟨m,hm,he⟩ := scan_time ht hs hi k
  have ord := ordinary_prefix (x 0) m
  rw [he] at ord
  have f := (ENNReal.add_ne_top.mp (ord ▸ hf)).2
  have eq := (ENNReal.add_left_inj f).mp
    (ord.symm.trans (sum_prefix ht hs k (fun i _ => hi i)))
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono hm) (fun _ _ _ => zero_le)) ?_
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  have h := (Rat.cast_le (K:=ℝ)).mpr (high_path ht hs (L:=k) (fun i _ => hp i) inj.injOn)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

lemma witness_bound :
    ENNReal.ofReal (1689863/1000000) ≤ reciprocalSum 993 := by
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  let x := fun i : ℕ => T^[i] 993
  have hs : ∀ i, x (i+1) = T (x i) := fun i => iterate_succ_apply' _ _ _
  have h : x 61 = 1 ∧ (∀ i : Fin 61, 1 < x i.val) ∧
      (689863:ℚ)/1000000 ≤ ∑ i ∈ (range 61).filter (fun i => x i%2=1), 1/(x i:ℚ) :=
    witness_data
  have h₁ := sum_prefix (T:=T) (fun _ => rfl) hs 61 (fun i k => h.2.1 ⟨i,k⟩)
  change _ ≤ reciprocalSum (x 0)
  rw [h₁,h.1,sum_one]
  have b := ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr h.2.2)
  refine le_trans ?_ (add_le_add b (le_refl 1))
  rw [show (1689863:ℝ)/1000000 = 689863/1000000 + 1 by norm_num,
      ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma via_prefix {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (L : ℕ) (hp : ∀ i < L, 1 < x i) {b : ℚ}
    (hb : (∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ)) ≤ b)
    {d : ℝ} (hd : 0 ≤ d) (he : reciprocalSum (x L) ≤ ENNReal.ofReal d) :
    reciprocalSum (x 0) ≤ ENNReal.ofReal ((b:ℝ) + d) := by
  have hn : 0 ≤ b := le_trans (sum_nonneg (fun _ _ => by positivity)) hb
  rw [sum_prefix ht hs L hp,ENNReal.ofReal_add (by exact_mod_cast hn) hd]
  exact add_le_add (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hb)) he

lemma low_bound {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2)
    (h1 : ∀ n : ℕ, 0 < n → n < 2^32 → n%3 ≠ 0 →
      ∃ k ≤ 2048, T^[k] n = 1 ∧ (∀ i < k, 1 < T^[i] n) ∧
        (∑ i ∈ (range k).filter (fun i => T^[i] n%2=1), 1/(T^[i] n:ℚ)) ≤ 689504/1000000)
    {n : ℕ} (hn : 0 < n) (hb : n < 2^32) (h3 : n%3 ≠ 0) :
    reciprocalSum n ≤ ENNReal.ofReal (1689504/1000000) := by
  obtain ⟨k,_,he,hp,hs⟩ := h1 n hn hb h3
  have h := via_prefix ht (x:=fun i => T^[i] n) (fun i => iterate_succ_apply' T i n)
    k hp hs (d:=1) zero_le_one (by rw [he,sum_one,ENNReal.ofReal_one])
  rw [show (1689504:ℝ)/1000000 = ((689504/1000000:ℚ):ℝ) + 1 by norm_num]
  exact h

lemma mid_bound {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (hlo : ∀ n : ℕ, 0 < n → n < 2^32 → n%3 ≠ 0 →
        reciprocalSum n ≤ ENNReal.ofReal (1689504/1000000))
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 3*2^307 → n%3 ≠ 0 →
        ∃ k ≤ 65536, T^[k] n < 2^32)
    (hp : ∀ i, 0 < x i) (hm : ∀ i, x i%3 ≠ 0) {l : ℕ} (hl : x l < 3*2^307) :
    reciprocalSum (x l) ≤ ENNReal.ofReal (1/65536 + 1689504/1000000) := by
  have e : ∃ m, x (l+m) < 2^32 := by
    by_cases h : 2^32 ≤ x l
    · obtain ⟨k,_,hk⟩ := h2 _ h hl (hm l)
      exact ⟨k,by rw [path_iter hs];exact hk⟩
    exact ⟨0,by simpa using lt_of_not_ge h⟩
  let m := Nat.find e
  have hm' : ∀ i < m, 2^32 ≤ x (l+i) := fun i hi => le_of_not_gt (Nat.find_min e hi)
  have hc : m ≤ 65536 := by
    by_cases h : 2^32 ≤ x l
    · obtain ⟨k,hk,he⟩ := h2 _ h hl (hm l)
      exact le_trans (Nat.find_min' e (show x (l+k) < 2^32 by rw [path_iter hs];exact he)) hk
    exact le_trans (Nat.find_min' e (show x (l+0) < 2^32 from lt_of_not_ge h)) (by decide)
  have hb := via_prefix ht (x:=fun i => x (l+i))
    (fun i => by rw [← Nat.add_assoc,hs]) m
    (fun i hi => lt_of_lt_of_le (by decide) (hm' i hi))
    (medium_path (x:=fun i => x (l+i)) hc hm') (by norm_num : (0:ℝ) ≤ 1689504/1000000)
    (hlo _ (hp _) (Nat.find_spec e) (hm _))
  simpa only [Nat.add_zero,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hb

lemma nonthree_bound {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (hlo : ∀ n : ℕ, 0 < n → n < 2^32 → n%3 ≠ 0 →
        reciprocalSum n ≤ ENNReal.ofReal (1689504/1000000))
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 3*2^307 → n%3 ≠ 0 →
        ∃ k ≤ 65536, T^[k] n < 2^32)
    (h0 : 0 < x 0) (h3 : x 0%3 ≠ 0) (hf : reciprocalSum (x 0) ≠ ⊤) :
    reciprocalSum (x 0) ≤ ENNReal.ofReal (1689862/1000000) := by
  have hp : ∀ i, 0 < x i := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [hs];have := (step_bounds ht (x i)).1;omega
  have hm : ∀ i, x i%3 ≠ 0 := by
    intro i
    induction i with
    | zero => exact h3
    | succ i ih => rw [hs];exact (step_bounds ht _).2.2.2 (.inr ih)
  by_cases e : ∃ i, x i < 3*2^307
  · let l := Nat.find e
    have hl : ∀ i < l, 3*2^307 ≤ x i := fun i hi => le_of_not_gt (Nat.find_min e hi)
    have he : x l < 3*2^307 := Nat.find_spec e
    have bh := high_path ht hs hl (fresh_inj hs hl he)
    have bm := mid_bound ht hs hlo h2 hp hm he
    exact (via_prefix ht hs l (fun i hi => by have := hl i hi;omega)
      bh (by norm_num : (0:ℝ) ≤ 1/65536 + 1689504/1000000) bm).trans
      (ENNReal.ofReal_le_ofReal (by norm_num))
  exact (high_infinite ht hs (fun i => le_of_not_gt (fun h => e ⟨i,h⟩)) hf).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381762.main := by
  intro h1 h2
  by_cases htop : ∃ n, 0 < n ∧ reciprocalSum n = ⊤
  · obtain ⟨m,hm,he⟩ := htop
    refine (Set.finite_Iic m).subset ?_
    intro n hn
    exact le_of_not_gt fun h => (hn.2 m hm h).not_ge (he.symm ▸ (le_top : reciprocalSum n ≤ ⊤))
  let T : ℕ → ℕ := fun n => if n%2=0 then n/2 else (3*n+1)/2
  have ht : ∀ n, T n = if n%2=0 then n/2 else (3*n+1)/2 := fun _ => rfl
  have hlo : ∀ n : ℕ, 0 < n → n < 2^32 → n%3 ≠ 0 →
      reciprocalSum n ≤ ENNReal.ofReal (1689504/1000000) := fun _ => low_bound ht h1
  refine (Set.finite_Iic (2^32 : ℕ)).subset ?_
  intro n hn
  change n ≤ 2^32
  apply le_of_not_gt
  intro h
  have hg : 1 < n := by omega
  have eq := sum_next ht hg
  by_cases he : n%2=0
  · have he' : T n = n/2 := by rw [ht,if_pos he]
    have hlt := hn.2 (T n) (by omega) (by omega)
    rw [if_neg (show n%2 ≠ 1 by omega),zero_add] at eq
    exact hlt.ne eq.symm
  have ho : n%2=1 := by omega
  have htn : 0 < T n := lt_of_lt_of_le hn.1 ((step_bounds ht n).2.2.1 ho)
  have h3 : T n%3 ≠ 0 := (step_bounds ht n).2.2.2 (.inl ho)
  have hs : reciprocalSum (T n) ≤ ENNReal.ofReal (1689862/1000000) :=
    nonthree_bound ht (x:=fun i => T^[i] (T n)) (fun i => iterate_succ_apply' T i _)
      hlo h2 htn h3 (fun e => htop ⟨_,htn,e⟩)
  have hr : (n:ENNReal)⁻¹ ≤ ENNReal.ofReal (1/1000000) := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn.1
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_inv_of_pos hp,← one_div]
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1000000 ≤ n by omega))
  apply (hn.2 993 (by decide) (by omega)).not_ge
  rw [eq,if_pos ho]
  refine (add_le_add hr hs).trans (le_trans ?_ witness_bound)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end OMA.R_oeis_a381762_R1
