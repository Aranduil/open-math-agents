import OMAStatements.S_oeis_a334514
set_option maxHeartbeats 3000000 in
section
set_option maxRecDepth 10000 in
section

/-! Barker's conjectures for cyclic Rule 107. From width 17 onwards a pair
of off cells travels four places every four steps, with three intervening
patterns. The exact period is lcm(n,4). Smaller cycles are certified directly. -/

open OMA.S_oeis_a334514

/-- The exceptional cells in the first twelve stages, against the alternating
uniform background. Indices n-j represent negative offsets. -/
private def rule107Mask (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (i = 0)
  | 1, i => !decide (i = 0 ∨ i = 1)
  | 2, i => decide (i = n-1 ∨ i = 1 ∨ i = 2)
  | 3, i => !decide (i = n-1 ∨ i = 3)
  | 4, i => decide (i = n-2 ∨ i = n-1 ∨ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4)
  | 5, i => !decide (i = n-1 ∨ i = 3 ∨ i = 5)
  | 6, i => decide (i = n-2 ∨ i = n-1 ∨ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6)
  | 7, i => !decide (i = n-1 ∨ i = 7)
  | 8, i => decide (i = n-2 ∨ i = n-1 ∨ i = 0 ∨ i = 6 ∨ i = 7 ∨ i = 8)
  | 9, i => !decide (i = n-1 ∨ i = 1 ∨ i = 7 ∨ i = 9)
  | 10, i => decide (i = n-2 ∨ i = n-1 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 7 ∨ i = 9 ∨ i = 10)
  | _, i => !decide (i = 3 ∨ i = 11)

private lemma rule107_pred_val {n : ℕ} (i : Fin n) :
    (i.val+n-1) % n = if i.val = 0 then n-1 else i.val-1 := by
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val+n-1 = i.val-1+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma rule107_succ_val {n : ℕ} (i : Fin n) :
    (i.val+1) % n = if i.val+1 = n then 0 else i.val+1 := by
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma rule107_mask_step {n : ℕ} (hn : 17 ≤ n) (i : Fin n)
    (t : ℕ) (ht : t < 11) :
    step 107 n (fun j => rule107Mask n t j.val) i = rule107Mask n (t+1) i.val := by
  simp only [step, rule107_pred_val, rule107_succ_val]
  have hi := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
      i.val = 11 ∨ i.val = n-1 ∨ i.val = n-2 ∨ i.val = n-3 ∨
      (12 ≤ i.val ∧ i.val + 3 < n) := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|⟨h,h'⟩ <;> interval_cases t <;>
    simp (disch := omega) only [rule107Mask, if_pos, if_neg, true_or, or_true,
      decide_eq_true, decide_eq_false] <;> decide

private lemma rule107_state_mask {n : ℕ} (hn : 17 ≤ n) (t : ℕ) (ht : t ≤ 11) (i : Fin n) :
    state 107 n t i = rule107Mask n t i.val := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [state, show state 107 n t = fun j => rule107Mask n t j.val by
      funext j
      exact ih (by omega) j]
    exact rule107_mask_step hn i t (by omega)

private lemma rule107_seven {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    state 107 n 7 i = !decide (i.val = n-1 ∨ i.val = 7) :=
  rule107_state_mask hn 7 (by decide) i

private lemma rule107_eight {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    state 107 n 8 i = decide (i.val = n-2 ∨ i.val = n-1 ∨ i.val = 0 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8) :=
  rule107_state_mask hn 8 (by decide) i

private lemma rule107_nine {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    state 107 n 9 i = !decide (i.val = n-1 ∨ i.val = 1 ∨ i.val = 7 ∨ i.val = 9) :=
  rule107_state_mask hn 9 (by decide) i

private lemma rule107_ten {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    state 107 n 10 i = decide (i.val = n-2 ∨ i.val = n-1 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 9 ∨ i.val = 10) :=
  rule107_state_mask hn 10 (by decide) i

private lemma rule107_eleven {n : ℕ} [NeZero n] (hn : 17 ≤ n) (i : Fin n) :
    state 107 n 11 i = state 107 n 7 (i - 4) := by
  rw [rule107_state_mask hn 11 (by decide), rule107_seven hn]
  simp only [rule107Mask, Bool.not_inj_iff, decide_eq_decide, Fin.val_sub,
    show (4 : Fin n).val = 4 from Nat.mod_eq_of_lt (by omega : 4 < n)]
  by_cases hi : i.val < 4
  · rw [Nat.mod_eq_of_lt (by omega : n-4+i.val < n)]
    omega
  · rw [show n-4+i.val = i.val-4+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val-4 < n)]
    omega

open OMA.S_oeis_a334514

private lemma rule107_stabilizer {n : ℕ} [NeZero n] (hn : 17 ≤ n)
    (h7 : ∀ i : Fin n, state 107 n 7 i = !decide (i.val=n-1 ∨ i.val=7))
    (s : Fin n) (h : ∀ i : Fin n, state 107 n 7 (i+s) = state 107 n 7 i) :
    s = 0 := by
  apply Fin.ext
  change s.val = 0
  by_contra hs
  have hleft := h ⟨n-1, by omega⟩
  have hsub : (n-1+s.val)%n = s.val-1 := by
    rw [show n-1+s.val = s.val-1+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : s.val-1 < n)]
  simp only [h7, Fin.val_add, hsub, Bool.not_inj_iff, decide_eq_decide, true_or, iff_true] at hleft
  have hs8 : s.val = 8 := by omega
  have hright := h ⟨7,by omega⟩
  simp only [h7, Fin.val_add, hs8, show (7+8)%n = 15 from Nat.mod_eq_of_lt (by omega),
    Bool.not_inj_iff, decide_eq_decide, or_true, iff_true] at hright
  omega

/-- If a shifted configuration has three distinct holes, it cannot agree
with the seventh row, which has only two. -/
private lemma rule107_three_holes {n : ℕ} [NeZero n]
    (h7 : ∀ i : Fin n, state 107 n 7 i = !decide (i.val=n-1 ∨ i.val=7))
    (t : Fin n → Bool) (x y z : Fin n)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : t x = false) (hy : t y = false) (hz : t z = false)
    (s : Fin n) : ¬ ∀ i, t (i+s) = state 107 n 7 i := by
  intro h
  have hole (a : Fin n) (ha : t a = false) : (a-s).val = n-1 ∨ (a-s).val = 7 := by
    have hh : state 107 n 7 (a-s) = false := by rw [← h, sub_add_cancel, ha]
    simp [h7] at hh
    tauto
  have inj : Function.Injective (fun a : Fin n => (a-s).val) := by
    intro a b hab
    have he : a-s = b-s := Fin.ext hab
    simpa using he
  have h1 : (x-s).val ≠ (y-s).val := inj.ne hxy
  have h2 : (y-s).val ≠ (z-s).val := inj.ne hyz
  have h3 : (x-s).val ≠ (z-s).val := inj.ne hxz
  have := hole x hx
  have := hole y hy
  have := hole z hz
  omega

private lemma rule107_no_other_shift {n : ℕ} [NeZero n] (hn : 17 ≤ n)
    (h7 : ∀ i : Fin n, state 107 n 7 i = !decide (i.val=n-1 ∨ i.val=7))
    (h8 : ∀ i : Fin n, state 107 n 8 i = decide (i.val=n-2 ∨ i.val=n-1 ∨ i.val=0 ∨
      i.val=6 ∨ i.val=7 ∨ i.val=8))
    (h9 : ∀ i : Fin n, state 107 n 9 i = !decide (i.val=n-1 ∨ i.val=1 ∨ i.val=7 ∨ i.val=9))
    (h10 : ∀ i : Fin n, state 107 n 10 i = decide (i.val=n-2 ∨ i.val=n-1 ∨ i.val=1 ∨
      i.val=2 ∨ i.val=6 ∨ i.val=7 ∨ i.val=9 ∨ i.val=10)) :
    ∀ q : ℕ, 0 < q → q < 4 → ∀ s : Fin n, ¬ ∀ i, state 107 n (7+q) (i+s) = state 107 n 7 i := by
  intro q hq hq4 s
  interval_cases q
  · apply rule107_three_holes h7 (state 107 n 8) ⟨5,by omega⟩ ⟨11,by omega⟩ ⟨12,by omega⟩
      (by norm_num) (by norm_num) (by norm_num) _ _ _ s
    all_goals
      simp [h8]
      omega
  · apply rule107_three_holes h7 (state 107 n 9) ⟨1,by omega⟩ ⟨7,by omega⟩ ⟨9,by omega⟩
      (by norm_num) (by norm_num) (by norm_num) _ _ _ s
    all_goals simp [h9]
  · apply rule107_three_holes h7 (state 107 n 10) ⟨5,by omega⟩ ⟨11,by omega⟩ ⟨12,by omega⟩
      (by norm_num) (by norm_num) (by norm_num) _ _ _ s
    all_goals
      simp [h10]
      omega

open OMA.S_oeis_a334514 Fin.NatCast

private lemma rule107_prev {n : ℕ} [NeZero n] (hn : 17 ≤ n) (i : Fin n) :
    (⟨(i.val+n-1)%n, Nat.mod_lt _ (Fin.pos i)⟩ : Fin n) = i-1 := by
  apply Fin.ext
  simp only [Fin.sub_def, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1<n)]
  congr 1
  omega

private lemma rule107_step_shift {n : ℕ} [NeZero n] (hn : 17 ≤ n)
    (x : Fin n → Bool) (s i : Fin n) :
    step 107 n (fun j => x (j+s)) i = step 107 n x (i+s) := by
  have next (j : Fin n) : (⟨(j.val+1)%n, Nat.mod_lt _ (Fin.pos j)⟩ : Fin n) = j+1 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
  unfold step
  rw [rule107_prev hn i,rule107_prev hn (i+s),next i,next (i+s)]
  dsimp only
  rw [show i-1+s=(i+s)-1 by abel, show i+1+s=(i+s)+1 by abel]

private lemma rule107_orbit {n : ℕ} [NeZero n] (hn : 17 ≤ n)
    (shift : ∀ i : Fin n, state 107 n 11 i = state 107 n 7 (i-4))
    (stabilizer : ∀ s : Fin n, (∀ i, state 107 n 7 (i+s) = state 107 n 7 i) → s=0)
    (different : ∀ q : ℕ, 0 < q → q < 4 → ∀ s : Fin n,
      ¬ ∀ i, state 107 n (7+q) (i+s) = state 107 n 7 i) :
    a n = n * (4 / Nat.gcd n 4) := by
  let x := state 107 n
  have slide (t : ℕ) : ∀ i : Fin n, x (11+t) i = x (7+t) (i-4) := by
    induction t with
    | zero => simpa [x] using shift
    | succ t ih =>
      intro i
      change step 107 n (x (11+t)) i = step 107 n (x (7+t)) (i-4)
      rw [funext ih]
      simpa only [sub_eq_add_neg] using rule107_step_shift hn (x (7+t)) (-4) i
  have phases (q k : ℕ) : ∀ i : Fin n,
      x (7+(4*k+q)) i = x (7+q) (i-((4*k : ℕ):Fin n)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [show 7+(4*(k+1)+q) = 11+(4*k+q) by omega, slide, ih,
        show 4*(k+1)=4*k+4 by omega,Nat.cast_add]
      push_cast
      congr 1
      abel
  let L := Nat.lcm n 4
  have dn : n ∣ L := Nat.dvd_lcm_left _ _
  have d4 : 4 ∣ L := Nat.dvd_lcm_right _ _
  have pos : 0 < L := Nat.lcm_pos (by omega) (by decide)
  have hl : 4*(L/4) = L := Nat.mul_div_cancel' d4
  have zcast : ((L:ℕ):Fin n) = 0 := by
    apply Fin.ext
    simpa only [Fin.val_natCast,Fin.val_zero] using Nat.mod_eq_zero_of_dvd dn
  have per : Function.Periodic (fun j => x (7+j)) L := by
    intro j
    induction j with
    | zero =>
      simpa only [hl,zcast,add_zero,zero_add,sub_zero] using funext (phases 0 (L/4))
    | succ j ih =>
      change x (7+(j+1+L)) = x (7+(j+1))
      rw [show 7+(j+1+L)=(7+(j+L))+1 by omega]
      exact congrArg (step 107 n) ih
  let G := {p : ℕ | 0<p ∧ EventualPeriod 107 n p}
  have mem : L ∈ G := by
    refine ⟨pos,7,?_⟩
    intro t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa only [Nat.add_assoc] using per j
  have heq : L = n*(4/Nat.gcd n 4) := by
    have h := Nat.gcd_mul_lcm n 4
    have d := Nat.div_mul_cancel (Nat.gcd_dvd_right n 4)
    have nz : 0 < Nat.gcd n 4 := Nat.gcd_pos_of_pos_right n (by decide)
    apply Nat.eq_of_mul_eq_mul_left nz
    calc
      n.gcd 4 * L = n*4 := h
      _ = n*((4/n.gcd 4)*n.gcd 4) := congrArg (n*·) d.symm
      _ = n.gcd 4 * (n*(4/n.gcd 4)) := by ring
  rw [a,if_neg (by omega : n≠0),← heq]
  change sInf G = L
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨_,mem⟩ ?_)
  rintro r ⟨hr,U,hU⟩
  have hu : U ≤ 7+U*L := by nlinarith
  have p0 := per.nat_mul U 0
  have pr := per.nat_mul U r
  simp only [Nat.cast_id, zero_add, add_zero] at p0 pr
  have same : x (7+r) = x 7 := by
    calc
      _ = x (7+(r+U*L)) := pr.symm
      _ = x (7+U*L+r) := by congr 1; omega
      _ = x (7+U*L) := hU _ hu
      _ = _ := p0
  let k := r/4
  let q := r%4
  have split_r : r = 4*k+q := by dsimp [k,q]; omega
  rw [split_r] at same
  have trans0 (i : Fin n) : x (7+q) (i+ -((4*k:ℕ):Fin n)) = x 7 i := by
    simpa only [← sub_eq_add_neg] using (phases q k i).symm.trans (congrFun same i)
  have q0 : q=0 := by
    by_contra h
    exact different q (by omega) (by dsimp [q]; omega) _ trans0
  have fix := stabilizer (-((4*k:ℕ):Fin n)) (by simpa only [q0,add_zero] using trans0)
  have md := congrArg Fin.val (neg_eq_zero.mp fix)
  simp only [Fin.val_natCast,Fin.val_zero] at md
  have rk : r=4*k := by omega
  exact Nat.le_of_dvd hr (Nat.lcm_dvd ((rk ▸ Nat.dvd_of_mod_eq_zero md) : n ∣ r) ⟨k,rk⟩)

open OMA.S_oeis_a334514

-- Keep each layer as a list, so the finite checks reuse its cells.
private def layer (n : ℕ) : ℕ → List Bool :=
  Nat.rec (List.ofFn fun i : Fin n => decide (i.val=0))
    (fun _ v => List.ofFn (step 107 n fun i => v.getD i.val false))

private lemma cert {n T P : ℕ} (hn : n ≠ 0) (hp : 0 < P)
    (hc : layer n (T+P) = layer n T)
    (hd : ∀ j : Fin P, 0 < j.val → layer n (T+j.val) ≠ layer n T) : a n = P := by
  have tab (t : ℕ) : List.ofFn (state 107 n t) = layer n t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change _ = List.ofFn (step 107 n fun i => (layer n t).getD i.val false)
      rw [← ih]
      simp only [List.getD,List.getElem?_ofFn,dif_pos (Fin.isLt _),Option.getD_some]
      rfl
  rw [← tab,← tab] at hc
  have per : Function.Periodic (fun j => state 107 n (T+j)) P := by
    intro j
    induction j with
    | zero =>
      change state 107 n (T+(0+P)) = state 107 n (T+0)
      rw [zero_add, add_zero]; exact List.ofFn_injective hc
    | succ j ih =>
      change state 107 n (T + (j+1+P)) = state 107 n (T + (j+1))
      rw [show T+(j+1+P) = (T+(j+P))+1 by omega, show T+(j+1) = (T+j)+1 by omega]
      exact congrArg (step 107 n) ih
  have eventual : EventualPeriod 107 n P := by
    refine ⟨T, ?_⟩
    intro t ht
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa only [Nat.add_assoc] using per s
  let good := {p : ℕ | 0 < p ∧ EventualPeriod 107 n p}
  have mem : P ∈ good := ⟨hp,eventual⟩
  rw [a, if_neg hn]
  change sInf good = P
  refine le_antisymm (Nat.sInf_le mem) ?_
  apply le_csInf ⟨P, mem⟩
  rintro r ⟨hr, U, he⟩
  by_contra! small
  have hu : U ≤ T + U*P := by nlinarith
  have h0' := per.nat_mul U 0
  have hr' := per.nat_mul U r
  simp only [Nat.cast_id, zero_add, add_zero] at h0' hr'
  have same : state 107 n (T+r) = state 107 n T := by
    calc
      _ = state 107 n (T+(r+U*P)) := hr'.symm
      _ = state 107 n (T+U*P+r) := by congr 1; omega
      _ = state 107 n (T+U*P) := he _ hu
      _ = _ := h0'
  exact hd ⟨r,small⟩ hr (by rw [← tab,← tab]; exact congrArg List.ofFn same)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma rule107_small (n : ℕ) (hn : n < 17) :
    a n = ([0, 2, 2, 3, 2, 15, 2, 28, 2, 36, 20, 11, 12, 117, 28, 60, 8] : List ℕ).getD n 0 := by
  interval_cases n
  · rfl
  all_goals apply cert (T := 11) <;> decide +kernel

open OMA.S_oeis_a334514 PowerSeries

set_option maxHeartbeats 2600000 in
private lemma rule107_conclusion
    (hs : ∀ n : ℕ, n < 17 → a n = ([0,2,2,3,2,15,2,28,2,36,20,11,12,117,28,60,8] : List ℕ).getD n 0)
    (tailLaw : ∀ n : ℕ, 17 ≤ n → a n = n * (4 / Nat.gcd n 4)) :
    (∀ n : ℕ, 24 < n → (a n : ℤ) = 2 * a (n - 4) - a (n - 8)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      X * (2 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 4 - 2 * X ^ 5 + 22 * X ^ 6 -
           2 * X ^ 7 + 8 * X ^ 8 + 18 * X ^ 9 - 42 * X ^ 10 + 10 * X ^ 11 + 60 * X ^ 12 -
           10 * X ^ 13 + 66 * X ^ 14 - 14 * X ^ 15 - 130 * X ^ 16 - 33 * X ^ 18 +
           16 * X ^ 19 + 65 * X ^ 20 - 8 * X ^ 23) := by
  have hrec (n : ℕ) (hn : 24 < n) : (a n : ℤ) = 2 * a (n-4) - a (n-8) := by
    have g₄ := Nat.gcd_sub_self_left (show 4 ≤ n by omega)
    have g₈ : (n-8).gcd 4 = n.gcd 4 := by
      rw [show n-8 = (n-4)-4 by omega, Nat.gcd_sub_self_left (by omega), g₄]
    rw [tailLaw n (by omega), tailLaw (n-4) (by omega), tailLaw (n-8) (by omega), g₄, g₈]
    push_cast [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 8 ≤ n)]
    ring
  refine ⟨hrec, ?_⟩
  ring_nf
  ext n
  simp only [map_add,map_sub,map_neg,←map_ofNat C,coeff_mul_C,coeff_C_mul,
    coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_mk]
  by_cases large : 24 < n
  · simp (disch := omega) only [if_neg, if_pos, zero_mul, mul_zero,add_zero,sub_zero,neg_zero]
    linarith [hrec n large]
  · have val (k : ℕ) : a k = if k < 17 then
        ([0,2,2,3,2,15,2,28,2,36,20,11,12,117,28,60,8] : List ℕ).getD k 0
        else k * (4 / Nat.gcd k 4) := by
      by_cases h : k < 17
      · rw [if_pos h, hs _ h]
      · rw [if_neg h, tailLaw _ (by omega)]
    interval_cases n <;> norm_num [val, List.getD]

theorem OMA.solution : type_of% @OMA.S_oeis_a334514.main := by
  apply rule107_conclusion rule107_small
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  exact rule107_orbit hn (rule107_eleven hn) (rule107_stabilizer hn (rule107_seven hn))
    (rule107_no_other_shift hn (rule107_seven hn) (rule107_eight hn) (rule107_nine hn)
      (rule107_ten hn))
