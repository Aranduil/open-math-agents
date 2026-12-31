import OMAStatements.S_kolakoski_complement

-- Reduction kolakoski-complement.R1 of kolakoski-complement
-- Credit: @GTXFerrari

namespace OMA.R_kolakoski_complement_R1

open OMA.S_kolakoski_complement Filter Topology
open scoped Classical

/-!
# Complement closure and parity histories of actual cuts

For the cut map s let H(x,t) be the parity of s iterated t times
on x. All starting cuts x belong to the given sequence. The
following equivalence is proved in both directions.

* Every factor has a complemented copy.
* Every binary word occurs as an initial segment of H(x,·) for
  some x.
* Unboundedly many levels can be prescribed independently, and
  sampling arbitrary levels gives only a subexponential advantage
  in the number of histories compared to consecutive levels.

For the first implication we prove more. Take any occurring factor
and mark any position in it. A copy of that factor exists with any
prescribed finite history at the mark. Carry a guard on the left of
each expansion so that matching windows force exact run alignment.

For the converse it is enough to realize histories of the form
00...01. The first two even cuts force 12 and each additional even
cut increases the forced length. The odd cut gives a complemented
copy. No exclusion of infinite all-even trajectories is needed.
Finally, a missing d-word bounds the md-word count by (2^d-1)^m.

Source: the imported statement, credited to @nlhoahiep.
Compare Della Corte, https://arxiv.org/abs/2002.08306, Lemma 8
and Theorem 2, on regular prefixes and recurrence, and the
complement part of question (2) in https://arxiv.org/abs/2611.06878.
The cut convention starts at zero. Both hypotheses remain open.
-/

section Edges

variable {K s : ℕ → ℕ} (pos : ∀ n, 1 ≤ K n) (zero : s 0 = 0)
    (step : ∀ j, s (j+1) = s j + K j)
    (run : ∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2)

/- The cut and covering arguments adapt our earlier oeis-a249507.R2,
https://github.com/lefttosolve2/open-math-agents/blob/8b2be915ef9e9e599a2eb0e81900a791000cddd6/reductions/oeis-a249507.R2.lean -/
include pos step in
theorem inc : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [step]
  have := pos j
  omega

include pos zero step in
theorem cover (x : ℕ) : ∃ j, s j ≤ x ∧ x < s (j+1) := by
  have h : ∃ j, x < s (j+1) := ⟨x, (Nat.lt_succ_self x).trans_le ((inc pos step).id_le _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => omega
  | succ j => exact le_of_not_gt (Nat.find_min h (show j < Nat.find h by omega))

include pos step run in
theorem at_cut (j : ℕ) : K (s j) = if j%2=0 then 1 else 2 :=
  run j _ le_rfl (inc pos step (Nat.lt_succ_self _))

include pos zero step run

theorem letter (x : ℕ) : K x = 1 ∨ K x = 2 := by
  obtain ⟨j,h,h'⟩ := cover pos zero step x
  rw [run j _ h h']
  split <;> simp

theorem boundary (x : ℕ) : K x ≠ K (x+1) ↔ ∃ j > 0, s j = x+1 := by
  constructor
  · intro h
    obtain ⟨j,hx,hx'⟩ := cover pos zero step x
    refine ⟨j+1, by omega, ?_⟩
    by_contra he
    exact h ((run j _ hx hx').trans (run j (x+1) (by omega) (by omega)).symm)
  · rintro ⟨_ | j,hj,e⟩
    · omega
    have h : s j < s (j+1) := inc pos step (Nat.lt_succ_self j)
    rw [run j x (by omega) (by omega), ← e, at_cut pos step run]
    split_ifs <;> omega

theorem doubled (j : ℕ) : K (s j) = K (s j+1) ↔ K j = 2 := by
  have hj := letter pos zero step run j
  have hs := step j
  constructor
  · intro h
    by_contra he
    exact (boundary pos zero step run (s j)).2 ⟨j+1,by omega,by omega⟩ h
  · intro he
    rw [at_cut pos step run, run j (s j+1) (by omega) (by omega)]

/-- Adjacent equality bits recover run lengths. Keeping one letter to
the left forces the new window to have a cut in the same place. -/
theorem pull_back {i : ℕ} (hi : 0 < i) (n q : ℕ)
    (h : ∀ t ≤ 2*n+1, K (s i-1+t) = K (s i+t) ↔ K (q+t) = K (q+t+1)) :
    ∃ j > 0, s j = q+1 ∧ (∀ t < n, K (j+t) = K (i+t)) ∧
      ∀ t ≤ n, s (j+t) = q+1+(s (i+t)-s i) := by
  have hsi : i ≤ s i := (inc pos step).id_le i
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  have hd := (boundary pos zero step run (s i-1)).2 ⟨i,hi,by omega⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s i)] at hd
  obtain ⟨j,hj,e⟩ := (boundary pos zero step run q).1 (fun he => hd (h0.mpr he))
  have read (t : ℕ) (ht : t ≤ n)
      (he : s (j+t) = q+1+(s (i+t)-s i)) (hl : s (i+t) ≤ s i + 2*t) :
      K (j+t) = K (i+t) := by
    have g : s i ≤ s (i+t) := (inc pos step).monotone (Nat.le_add_right _ _)
    have u := h (s (i+t)-s i+1) (by omega)
    rw [show s i-1+(s (i+t)-s i+1) = s (i+t) by omega,
      show s i+(s (i+t)-s i+1) = s (i+t)+1 by omega,
      show q+(s (i+t)-s i+1) = s (j+t) by omega,
      doubled pos zero step run, doubled pos zero step run] at u
    have := letter pos zero step run (j+t)
    have := letter pos zero step run (i+t)
    omega
  have eq (t : ℕ) (ht : t ≤ n) :
      s (j+t) = q+1+(s (i+t)-s i) ∧ s (i+t) ≤ s i + 2*t := by
    induction t with
    | zero => simp [e]
    | succ t ih =>
      obtain ⟨he,hl⟩ := ih (by omega)
      have hw := read t (by omega) he hl
      have := letter pos zero step run (i+t)
      have hm : s i ≤ s (i+t) := (inc pos step).monotone (Nat.le_add_right _ _)
      rw [← Nat.add_assoc, ← Nat.add_assoc i, step (j+t), step (i+t)]
      omega
  exact ⟨j,hj,e,fun t ht => read t ht.le (eq t ht.le).1 (eq t ht.le).2,
    fun t ht => (eq t ht).1⟩

end Edges

section Marked

variable {K s : ℕ → ℕ} (pos : ∀ n, 1 ≤ K n) (zero : s 0 = 0)
    (step : ∀ j, s (j+1) = s j + K j)
    (run : ∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2)
variable (swap : ∀ i n : ℕ, ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t))

include pos zero step run swap

theorem phase_copy (i n p : ℕ) (hp : p < 2) :
    ∃ j > 0, j%2 = p ∧ ∀ t < n, K (j+t) = K (i+t) := by
  obtain ⟨u,h⟩ := swap 0 (i+n+1)
  have hu : 0 < u := by
    have hh := h 0 (by omega)
    have := letter pos zero step run 0
    by_contra! he
    rw [show u = 0 by omega, Nat.add_zero] at hh
    omega
  obtain ⟨v,hv⟩ := swap 0 (u+i+n)
  let a := v+(u+i)
  have ha : 0 < a := by unfold a; omega
  have agree (t : ℕ) (ht : t < n) : K (a+t) = K (i+t) := by
    have := letter pos zero step run (i+t)
    unfold a
    rw [Nat.add_assoc, hv (u+i+t) (by omega), Nat.zero_add,
      Nat.add_assoc u, h (i+t) (by omega), Nat.zero_add]
    omega
  by_cases he : a%2 = p
  · exact ⟨a,ha,he,agree⟩
  obtain ⟨q,hq⟩ := swap (s a-1) (2*n+3)
  have hs : a ≤ s a := (inc pos step).id_le a
  have ee (t : ℕ) (ht : t ≤ 2*n+1) :
      K (s a-1+t) = K (s a+t) ↔ K (q+t) = K (q+t+1) := by
    rw [Nat.add_assoc q, hq t (by omega), hq (t+1) (by omega),
      show s a-1+(t+1) = s a+t by omega]
    have := letter pos zero step run (s a-1+t)
    have := letter pos zero step run (s a+t)
    omega
  obtain ⟨j,hj,e,g,_⟩ := pull_back pos zero step run ha n q ee
  have cs := hq 1 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s a), ← e, at_cut pos step run,
    at_cut pos step run] at cs
  refine ⟨j,hj,?_,fun t ht => (g t ht).trans (agree t ht)⟩
  split_ifs at cs <;> omega

/-- The marked position may be anywhere in the window. This lets us
add a left guard before applying the induction hypothesis. -/
theorem marked (d : ℕ) (p : ℕ → Fin 2) (i n l : ℕ) (hl : l ≤ n) :
    ∃ j : ℕ, (∀ t < n, K (j+t) = K (i+t)) ∧
      ∀ t < d, (s^[t] (j+l)) % 2 = (p t).val := by
  induction d generalizing i n l p with
  | zero => exact ⟨i,fun _ _ => rfl,by simp⟩
  | succ d ih =>
    obtain ⟨a,ha,hp,ag⟩ := phase_copy pos zero step run swap i n
      (((p 0).val + l)%2) (by omega)
    have hs : a ≤ s a := (inc pos step).id_le a
    have ma : s a ≤ s (a+l) := (inc pos step).monotone (Nat.le_add_right _ _)
    let L := s (a+l) - s a + 1
    have ub : s (a+l) ≤ s a + 2*l := by
      suffices ∀ t, s (a+t) ≤ s a + 2*t from this l
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := letter pos zero step run (a+t)
        rw [← Nat.add_assoc, step (a+t)]
        omega
    obtain ⟨q,hq,ph⟩ := ih (fun t => p (t+1)) (s a-1) (2*n+3) L (by unfold L; omega)
    have ee (t : ℕ) (ht : t ≤ 2*n+1) :
        K (s a-1+t) = K (s a+t) ↔ K (q+t) = K (q+t+1) := by
      rw [Nat.add_assoc q, hq t (by omega), hq (t+1) (by omega),
        show s a-1+(t+1) = s a+t by omega]
    obtain ⟨j,_,e,g,hg⟩ := pull_back pos zero step run ha n q ee
    have cs := hq 1 (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s a), ← e, at_cut pos step run,
      at_cut pos step run] at cs
    refine ⟨j,fun t ht => (g t ht).trans (ag t ht),?_⟩
    intro t ht
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have hp' := (p 0).isLt
      split_ifs at cs <;> omega
    | succ t =>
      rw [Function.iterate_succ_apply, hg l hl,
        show q+1+(s (a+l)-s a) = q+L by unfold L; omega]
      exact ph t (by omega)

end Marked

section Expansion

variable {K s : ℕ → ℕ} (pos : ∀ n, 1 ≤ K n) (zero : s 0 = 0)
    (step : ∀ j, s (j+1) = s j + K j)
    (run : ∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2)

include pos zero step run

theorem seed : K 0 = 1 ∧ K 1 = 2 ∧ s 2 = 3 := by
  have h0 := at_cut pos step run 0
  rw [zero, if_pos rfl] at h0
  have s1 : s 1 = 1 := by simpa [zero,h0] using step 0
  have h1 := at_cut pos step run 1
  rw [s1, if_neg (by decide)] at h1
  refine ⟨h0,h1,?_⟩
  exact (step 1).trans (by rw [s1,h1])

theorem grow {n : ℕ} (hn : 2 ≤ n) : n+1 ≤ s n := by
  have h := (inc pos step).add_le_nat (n-2) 2
  rw [Nat.sub_add_cancel hn, (seed pos zero step run).2.2] at h
  omega

theorem expand {n x : ℕ} (h : ∀ t < n, K (x+t) = K t) (u : ℕ) (hu : u < s n) :
    K (s x+u) = if x%2 = 0 then K u else 3-K u := by
  have add (j : ℕ) (hj : j ≤ n) : s (x+j) = s x + s j := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      rw [← Nat.add_assoc, step (x+j), h j (by omega), step j, ih (by omega), Nat.add_assoc]
  obtain ⟨j,hj,hj'⟩ := cover pos zero step u
  have hjn : j < n := (inc pos step).lt_iff_lt.mp (hj.trans_lt hu)
  have h1 := add j hjn.le
  have h2 := add (j+1) hjn
  rw [← Nat.add_assoc] at h2
  rw [run (x+j) (s x+u) (by omega) (by omega), run j u hj hj']
  split_ifs <;> omega

/-- Two initial even cuts force 12 at the second image. Each further
even cut expands the forced initial word by at least one letter. -/
theorem even_chain (n x : ℕ) (h : ∀ i < n+2, s^[i] x % 2 = 0) :
    ∀ t < n+2, K (s^[n+2] x + t) = K t := by
  induction n with
  | zero =>
    have hx : x%2 = 0 := h 0 (by decide)
    have hs : s x%2 = 0 := h 1 (by decide)
    have hs' : s (s x+1) = s (s x)+1 := by rw [step, at_cut pos step run x, if_pos hx]
    obtain ⟨h0,h1,_⟩ := seed pos zero step run
    intro t ht
    change K (s (s x)+t) = K t
    interval_cases t
    · rw [Nat.add_zero,at_cut pos step run,if_pos hs,h0]
    · rw [← hs',at_cut pos step run,if_neg (by omega : (s x+1)%2 ≠ 0),h1]
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    intro t ht
    have he := expand pos zero step run e t (by
      have := grow pos zero step run (show 2 ≤ n+2 by omega)
      omega)
    rw [if_pos (h (n+2) (by omega))] at he
    change K (s^[n+2+1] x + t) = K t
    rw [Function.iterate_succ_apply']
    exact he

theorem from_exit
    (exitAt : ∀ n : ℕ, ∃ x, (∀ i < n+2, s^[i] x % 2 = 0) ∧ s^[n+2] x % 2 = 1) :
    ∀ i n : ℕ, ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t) := by
  intro i n
  obtain ⟨x,h,ho⟩ := exitAt (i+n)
  have e := even_chain pos zero step run (i+n) x h
  refine ⟨s (s^[i+n+2] x)+i,?_⟩
  intro t ht
  have g := expand pos zero step run e (i+t) (by
    have := grow pos zero step run (show 2 ≤ i+n+2 by omega)
    omega)
  rw [if_neg (by omega : s^[i+n+2] x % 2 ≠ 0)] at g
  rw [Nat.add_assoc]
  exact g

end Expansion

/-- The language of histories is closed under dropping initial
levels. Tile a long history with short ones to propagate any loss. -/
theorem block_count {s : ℕ → ℕ} {V : (d : ℕ) → ℕ → Fin d → Fin 2}
    (hist : ∀ d x t, (V d x t).val = s^[t.val] x % 2)
    (m d : ℕ) (hd : 0 < d) :
    (Set.range (V (m*d))).ncard ≤ (Set.range (V d)).ncard ^ m := by
  let A := Set.range (V (m*d))
  let B := Set.range (V d)
  let x : A → ℕ := fun a => Classical.choose a.property
  have hx (a : A) : V (m*d) (x a) = a.val := Classical.choose_spec a.property
  let split : A → (Fin m → B) := fun a i =>
    ⟨V d (s^[d*i.val] (x a)), s^[d*i.val] (x a), rfl⟩
  have inj : Function.Injective split := by
    intro a b e
    apply Subtype.ext
    rw [← hx, ← hx]
    funext t
    let i : Fin m := ⟨t.val / d,(Nat.div_lt_iff_lt_mul hd).mpr t.isLt⟩
    let j : Fin d := ⟨t.val % d,Nat.mod_lt _ hd⟩
    have h : V d (s^[d*i.val] (x a)) j = V d (s^[d*i.val] (x b)) j :=
      congrFun (congrArg Subtype.val (congrFun e i)) j
    have eq : j.val + d*i.val = t.val := Nat.mod_add_div _ _
    rw [Fin.ext_iff, hist, hist, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      eq] at h
    rwa [Fin.ext_iff, hist, hist]
  have h := Nat.card_le_card_of_injective split inj
  rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_fin] at h
  exact h

theorem all_bits (d : ℕ) :
    (Set.univ : Set (Fin d → Fin 2)).ncard = 2^d := by
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]

theorem amplify {a b : ℕ} (h : a < b) (v : ℕ) :
    ∃ k : ℕ, 0 < k ∧ v * a^k < b^k := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast show 0 < b by omega
  have small : (a:ℝ)/b < 1 := (div_lt_one hb).mpr (by exact_mod_cast h)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0:ℝ) < 1/(v+1:ℝ)) small
  have hk' : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega, pow_zero, lt_div_iff₀ (by positivity)] at hk
    linarith [Nat.cast_nonneg (α:=ℝ) v]
  refine ⟨k,hk',?_⟩
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have g : ((v:ℝ)+1)*(a:ℝ)^k < (b:ℝ)^k := by linarith
  have h' : (v+1)*a^k < b^k := by exact_mod_cast g
  exact (Nat.mul_le_mul_right _ (Nat.le_succ v)).trans_lt h'

/-- If some k-th power of a sampled count improves on the same
power of the contiguous count by more than 2^n, the loss is
exponential. Ruling this out for every fixed k suffices. -/
theorem maximal {s : ℕ → ℕ} {V : (d : ℕ) → ℕ → Fin d → Fin 2}
    (hist : ∀ d x t, (V d x t).val = s^[t.val] x % 2)
    (bound : ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
      (2^n)^k ≤ 2^n * (Set.range (V n)).ncard ^ k) (d : ℕ) (hd : 0 < d) :
    Set.range (V d) = Set.univ := by
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [all_bits]
  by_contra! h
  obtain ⟨k,hk,he⟩ := amplify h (2^d)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (bound k hk)
  let m := M+1
  have hm : 0 < m := Nat.succ_pos _
  have hl : M ≤ m*d := by
    have := Nat.mul_le_mul_left m (show 1 ≤ d from hd)
    rw [mul_one] at this
    exact (Nat.le_succ _).trans this
  have g := (hM _ hl).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (block_count hist m d hd) k))
  have e := pow_lt_pow_left₀ he (Nat.zero_le _) hm.ne'
  rw [Nat.mul_comm m d,pow_mul, ← pow_mul, Nat.mul_comm m k,pow_mul] at g
  rw [mul_pow, ← pow_mul (Set.range (V d)).ncard, Nat.mul_comm k m, pow_mul _ m k] at e
  exact (not_lt_of_ge g) e


section Criterion

variable {K s : ℕ → ℕ} (pos : ∀ n, 1 ≤ K n) (zero : s 0 = 0)
    (step : ∀ j, s (j+1) = s j + K j)
    (run : ∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2)
variable {P : (n : ℕ) → (Fin n → ℕ) → ℕ → Fin n → Fin 2}
    (hist : ∀ n u x t, (P n u x t).val = s^[u t] x % 2)

include pos zero step run hist

theorem full_histories_iff :
    (∀ i n : ℕ, ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t)) ↔
    ∀ n : ℕ, Set.range (P n (fun t => t.val)) = Set.univ := by
  constructor
  · intro swap n
    apply Set.eq_univ_of_forall
    intro v
    let p : ℕ → Fin 2 := fun t => if h : t < n then v ⟨t,h⟩ else 0
    obtain ⟨x,_,hx⟩ := marked pos zero step run swap n p 0 0 0 le_rfl
    refine ⟨x,?_⟩
    funext t
    rw [Fin.ext_iff,hist]
    simpa [p,t.isLt] using hx t.val t.isLt
  · intro full
    apply from_exit pos zero step run
    intro n
    let v : Fin (n+3) → Fin 2 := fun t => if t.val = n+2 then 1 else 0
    have hv : v ∈ Set.range (P (n+3) fun t => t.val) := by rw [full]; trivial
    obtain ⟨x,hx⟩ := hv
    have e (t : ℕ) (ht : t < n+3) : s^[t] x % 2 = (v ⟨t,ht⟩).val := by
      rw [← hx,hist]
    refine ⟨x,?_,?_⟩
    · intro t ht
      simpa [v,ht.ne] using e t (by omega)
    · simpa [v] using e (n+2) (by omega)

theorem criterion :
    (∀ i n : ℕ, ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t)) ↔
    (∀ n : ℕ, ∃ u : Fin n → ℕ, Set.range (P n u) = Set.univ) ∧
    (∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, ∀ u : Fin n → ℕ,
      (Set.range (P n u)).ncard ^ k ≤
        2^n * (Set.range (P n (fun t => t.val))).ncard ^ k) := by
  rw [full_histories_iff pos zero step run hist]
  constructor
  · intro h
    refine ⟨fun n => ⟨_,h n⟩,?_⟩
    intro k _
    refine Eventually.of_forall fun n u => ?_
    rw [h]
    have a := Nat.pow_le_pow_left (Set.ncard_le_ncard (Set.subset_univ (Set.range (P n u)))) k
    exact a.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rintro ⟨indep,cost⟩ n
    by_cases hn : 0 < n
    · apply maximal (s:=s) (V:=fun d => P d (fun t => t.val))
        (fun _ _ _ => hist _ _ _ _) _ _ hn
      intro k hk
      filter_upwards [cost k hk] with d hd
      obtain ⟨u,hu⟩ := indep d
      have h := hd u
      rwa [hu,all_bits] at h
    · apply Set.eq_univ_of_forall
      intro v
      exact ⟨0,funext fun t => by have := t.isLt; omega⟩

end Criterion

/-- Arbitrarily many independent levels. The levels can be as far
apart as needed, and are chosen before the binary pattern. -/
def H1 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ n, 1 ≤ K n) → s 0 = 0 → (∀ j, s (j+1) = s j + K j) →
    (∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2) →
    let P := fun (n : ℕ) (u : Fin n → ℕ) (x : ℕ) (t : Fin n) =>
      (⟨s^[u t] x % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
    ∀ n : ℕ, ∃ u : Fin n → ℕ, Set.range (P n u) = Set.univ

/-- Sampling arbitrary levels of the parity history gains at most
a subexponential factor over sampling the first n levels. The
inequality is the integer version of a ratio at most 2^(n/k). -/
def H2 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ n, 1 ≤ K n) → s 0 = 0 → (∀ j, s (j+1) = s j + K j) →
    (∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2) →
    let P := fun (n : ℕ) (u : Fin n → ℕ) (x : ℕ) (t : Fin n) =>
      (⟨s^[u t] x % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
    ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, ∀ u : Fin n → ℕ,
      (Set.range (P n u)).ncard ^ k ≤
        2^n * (Set.range (P n (fun t => t.val))).ncard ^ k

theorem exact_test :
    (∀ K, IsKolakoski K → ∀ i n : ℕ, ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t)) ↔
      H1 ∧ H2 := by
  have aux (K s : ℕ → ℕ) (pos : ∀ n, 1 ≤ K n) (zero : s 0 = 0)
      (step : ∀ j, s (j+1) = s j + K j)
      (run : ∀ j x, s j ≤ x → x < s (j+1) → K x = if j%2=0 then 1 else 2) :=
    criterion pos zero step run
      (P:=fun n u x t => ⟨s^[u t] x % 2, Nat.mod_lt _ (by decide)⟩)
      (fun _ _ _ _ => rfl)
  constructor
  · intro h
    constructor
    · intro K s pos hz step run
      exact ((aux K s pos hz step run).mp (h K ⟨pos,s,hz,step,run⟩)).1
    · intro K s pos hz step run
      exact ((aux K s pos hz step run).mp (h K ⟨pos,s,hz,step,run⟩)).2
  · rintro ⟨h₁,h₂⟩ K ⟨pos,s,hz,step,run⟩
    exact (aux K s pos hz step run).mpr
      ⟨h₁ K s pos hz step run,h₂ K s pos hz step run⟩

theorem main : H1 → H2 → type_of% @OMA.S_kolakoski_complement.main := by
  intro h₁ h₂
  exact exact_test.mpr ⟨h₁,h₂⟩

end OMA.R_kolakoski_complement_R1
