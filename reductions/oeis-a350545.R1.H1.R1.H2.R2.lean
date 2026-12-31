import OMAReductions.R_oeis_a350545_R1_H1_R1

-- Reduction oeis-a350545.R1.H1.R1.H2.R2 of step oeis-a350545.R1.H1.R1.H2
-- Credit: @GTXFerrari

/-!
# Integer words for square-root periods

Source https://oeis.org/A350545. The fixed-core variation is motivated by
@scubamount's Fixed-core-descent.md at
https://gist.github.com/scubamount/d4a011dfda454cea3199382c8ee4d5bf .
Here two linear identities suffice to recover the entire digit sequence
from the recurrence over the naturals, in both directions.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1_H2_R2

open OMA.S_oeis_a350545

-- Prime-period first returns by @kumagi and @tczyzycki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a350545.R1.H1.R1.H1.R2.lean#L154-L165 (via LTS Wiki)
lemma reset (k i : ℕ) (hi : (cfState k i).2 = 1) (n : ℕ) :
    (cfState k (i+n)).2 = (cfState k n).2 := by
  have aux (m : ℕ) : cfState k (i+m+1) = cfState k (m+1) := by
    induction m with
    | zero => simp [cfState,hi]
    | succ m ih =>
      rw [← Nat.add_assoc]
      conv => lhs; rw [cfState, ih]
      conv => rhs; rw [cfState]
  cases n with
  | zero => simpa [cfState] using hi
  | succ n => rw [← Nat.add_assoc, aux]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a350545.R1.H1.R1.H1.R2.lean#L168-L199 (via LTS Wiki)
lemma prime_test (k p : ℕ) (hp : p.Prime) :
    period k = p ↔ (cfState k 1).2 ≠ 1 ∧ (cfState k p).2 = 1 := by
  let S := {j : ℕ | 0 < j ∧ (cfState k j).2 = 1}
  change sInf S = p ↔ _
  constructor
  · intro e
    have ne : S.Nonempty := by
      by_contra! h
      rw [h, Nat.sInf_empty] at e
      exact hp.ne_zero e.symm
    have ret := Nat.sInf_mem ne
    rw [e] at ret
    refine ⟨fun h => hp.one_lt.not_ge ?_, ret.2⟩
    rw [← e]
    exact Nat.sInf_le (show 1 ∈ S from ⟨by decide,h⟩)
  · rintro ⟨h1,hp'⟩
    have ne : S.Nonempty := ⟨p, hp.pos, hp'⟩
    let t := sInf S
    obtain ⟨ht,hr⟩ := Nat.sInf_mem ne
    have many (m n : ℕ) : (cfState k (t*m+n)).2 = (cfState k n).2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show t*m.succ+n = t+(t*m+n) by rw [Nat.mul_succ]; omega, reset k t hr, ih]
    have rem := many (p/t) (p%t)
    rw [Nat.add_comm, Nat.mod_add_div, hp'] at rem
    have dv : t ∣ p := by
      apply Nat.dvd_of_mod_eq_zero
      by_contra h
      have le : t ≤ p%t := Nat.sInf_le (show p%t ∈ S from ⟨Nat.pos_of_ne_zero h, rem.symm⟩)
      exact (Nat.mod_lt p ht).not_ge le
    exact (hp.eq_one_or_self_of_dvd t dv).resolve_left (fun e => h1 (by have hh : (cfState k t).2 = 1 := hr; rwa [e] at hh))

-- The state invariant is adapted from @tarnhold. We omit the convergents.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/reductions/oeis-a350545.R1.lean#L45-L184 (via LTS Wiki)
lemma state_bound {k : ℕ} (hn : ¬ IsSquare k) (i : ℕ) :
    0 < (cfState k i).2 ∧ (cfState k i).1 ≤ k.sqrt ∧
    (cfState k i).2 ≤ k.sqrt + (cfState k i).1 ∧
    (∃ e, (cfState k i).2 * e + (cfState k i).1 * (cfState k i).1 = k) ∧
    (0 < i → (cfState k i).2 = 1 → (cfState k i).1 = k.sqrt) ∧
    (0 < i → (cfState k i).2 * (cfState k (i-1)).2 +
      (cfState k i).1 * (cfState k i).1 = k) := by
  have hsq_lt := lt_of_le_of_ne (Nat.sqrt_le k) (fun h => hn ⟨k.sqrt,h.symm⟩)
  have hlt_succ : k < (k.sqrt+1)*(k.sqrt+1) := Nat.lt_succ_sqrt k
  induction i with
  | zero =>
    have h : 1 ≤ k.sqrt := by nlinarith
    simp [cfState,h]
  | succ i ih =>
    rcases ih with ⟨hd_pos,hm_le,hd_le,⟨dp,hk_eq⟩,_,_⟩
    set m := (cfState k i).1
    set d := (cfState k i).2
    have hddp : d * dp = k - m*m := by omega
    set s0 := Nat.sqrt k
    set a0 := (s0 + m) / d
    set r := (s0 + m) % d
    have hdiv_mod : d * a0 + r = s0 + m := Nat.div_add_mod (s0 + m) d
    have hr_lt : r < d := Nat.mod_lt (s0 + m) hd_pos
    have hm_le_da : m ≤ d * a0 := by
      by_cases hds : d ≤ s0
      · omega
      · have ha0_pos : 1 ≤ a0 := Nat.div_pos hd_le hd_pos
        have h1 : d * 1 ≤ d * a0 := Nat.mul_le_mul_left d ha0_pos
        omega
    set m' := d * a0 - m
    have hm'_add_r : m' + r = s0 := by omega
    have hm'_le : m' ≤ s0 := by omega
    have hm2_le : m * m ≤ s0 * s0 := Nat.mul_le_mul hm_le hm_le
    have hm'2_le : m' * m' ≤ s0 * s0 := Nat.mul_le_mul hm'_le hm'_le
    have hm2_lt : m * m < k := lt_of_le_of_lt hm2_le hsq_lt
    have hm'2_lt : m' * m' < k := lt_of_le_of_lt hm'2_le hsq_lt
    have hddp_z : (d : ℤ) * (dp : ℤ) = (k : ℤ) - (m : ℤ) ^ 2 := by
      have hk_eq : k = d * dp + m * m := by omega
      have hcast : (k : ℤ) = (d : ℤ) * (dp : ℤ) + (m : ℤ) * (m : ℤ) := by exact_mod_cast hk_eq
      linarith
    have hm'_z : (m' : ℤ) = (d : ℤ) * (a0 : ℤ) - (m : ℤ) := by
      have hsum : m' + m = d * a0 := by omega
      have hcast : (m' : ℤ) + (m : ℤ) = (d : ℤ) * (a0 : ℤ) := by exact_mod_cast hsum
      linarith
    have hdvd_z : (d : ℤ) ∣ ((k : ℤ) - (m' : ℤ) * (m' : ℤ)) := by
      refine ⟨(dp : ℤ) + (2 * (m : ℤ) - (d : ℤ) * (a0 : ℤ)) * (a0 : ℤ), ?_⟩
      rw [hm'_z]
      linear_combination -hddp_z
    have hdvd_nat : d ∣ (k - m' * m') := by
      have hsub_eq : k - m' * m' + m' * m' = k := by omega
      have hcast : ((k - m' * m' : ℕ) : ℤ) = (k : ℤ) - (m' : ℤ) * (m' : ℤ) := by
        have hc : ((k - m' * m' : ℕ) : ℤ) + (m' : ℤ) * (m' : ℤ) = (k : ℤ) := by
          exact_mod_cast hsub_eq
        linarith
      rw [← hcast] at hdvd_z
      exact Int.ofNat_dvd.mp hdvd_z
    set d' := (k - m' * m') / d
    have hd'd : d' * d = k - m' * m' := Nat.div_mul_cancel hdvd_nat
    have hd'_pos : 0 < d' := by
      by_contra hd0
      have hz : d' = 0 := Nat.eq_zero_of_not_pos hd0
      rw [hz, Nat.zero_mul] at hd'd
      omega
    have hd'_le : d' ≤ s0 + m' := by
      have hlt1 : s0 + 1 ≤ m' + d := by omega
      have hfactor : (s0 + 1 - m') * (s0 + 1 + m') = (s0 + 1) * (s0 + 1) - m' * m' := by
        have hle_sm : m' ≤ s0 + 1 := by omega
        zify [hle_sm, Nat.mul_le_mul hle_sm hle_sm]
        ring
      have hle_d : s0 + 1 - m' ≤ d := by omega
      have hmul_le : (s0 + 1 - m') * (s0 + 1 + m') ≤ d * (s0 + m' + 1) := by
        have : s0 + 1 + m' = s0 + m' + 1 := by omega
        rw [this]
        exact Nat.mul_le_mul_right (s0 + m' + 1) hle_d
      have hlt_prod : d' * d < d * (s0 + m' + 1) := by omega
      rw [Nat.mul_comm d' d] at hlt_prod
      have hlt_d' : d' < s0 + m' + 1 := lt_of_mul_lt_mul_left hlt_prod (Nat.zero_le d)
      omega
    have hret (e : d' = 1) : m' = s0 := by
      have ha0 : 1 ≤ a0 := Nat.div_pos hd_le hd_pos
      have hdb : d ≤ m' + s0 := by
        have ht : d*1 ≤ d*a0 := Nat.mul_le_mul_left d ha0
        omega
      rw [e,one_mul] at hd'd
      by_contra hh
      have h : m'+1 ≤ s0 := by omega
      have deq : d + m'*m' = k := by omega
      nlinarith only [h,deq,hdb,hsq_lt,Nat.mul_le_mul_right (s0+m') h]
    exact ⟨hd'_pos, hm'_le, hd'_le, ⟨d, by change d'*d+m'*m'=k; omega⟩,
      fun _ => hret, fun _ => by change d'*d+m'*m'=k; omega⟩

lemma advance {k : ℕ} (hn : ¬ IsSquare k) (i : ℕ) :
    let d := (cfState k i).2
    let m := (cfState k i).1
    let t := (k.sqrt + m) / d
    let m' := (cfState k (i+1)).1
    let d' := (cfState k (i+1)).2
    0 < t ∧ m' + m = d*t ∧ d'*d + m'*m' = k := by
  obtain ⟨hd,hm,hbound,_⟩ := state_bound hn i
  have hk := (state_bound hn (i+1)).2.2.2.2.2 (by omega)
  let m := (cfState k i).1
  let d := (cfState k i).2
  let t := (k.sqrt + m) / d
  change 0 < d at hd
  have ht : 1 ≤ t := Nat.div_pos hbound hd
  have hl : m ≤ d*t := by
    have h₁ := Nat.div_add_mod (k.sqrt + m) d
    have h₂ : (k.sqrt + m) % d < d := Nat.mod_lt _ hd
    by_cases hh : d ≤ k.sqrt
    · unfold t
      omega
    have := Nat.mul_le_mul_left d ht
    omega
  exact ⟨ht,Nat.sub_add_cancel hl,hk⟩

lemma cons_matrix (t : ℕ) {l : List ℕ} {A B C D : ℕ}
    (h : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D]) :
    ((t::l).map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod =
      !![t*A+C,t*B+D; A,B] := by
  rw [List.map_cons,List.prod_cons,h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma word_bounds {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    ∃ A B C D : ℕ, (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D] ∧
      0 < A ∧ B ≤ A ∧ C ≤ A ∧ (C = 0 → B < A) ∧ (A = C → 0 < B) ∧
      (l ≠ [] → 0 < B ∧ 0 < C ∧ D ≤ B ∧ D ≤ C) ∧
      (2 ≤ l.length → B < A ∧ C < A) ∧
      (l.length % 2 = 0 → A*D = B*C+1) ∧ (l.length % 2 = 1 → B*C = A*D+1) := by
  induction l with
  | nil =>
    refine ⟨1,0,0,1,?_,by simp⟩
    simp only [List.map_nil,List.prod_nil]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | cons t l ih =>
    have ht := hl t (by simp)
    obtain ⟨a,b,c,d,hm,ha,hb,hc,hcb,hac,hpos,_,he,ho⟩ := ih
      (fun x hx => hl x (by simp [hx]))
    have ha' : a ≤ t*a := Nat.le_mul_of_pos_left _ ht
    have hb' : b ≤ t*b := Nat.le_mul_of_pos_left _ ht
    have prim : 0 < t*b+d := by
      by_cases h : l = []
      · have := he (by simp [h])
        by_contra! hn
        rw [show d = 0 by omega,mul_zero] at this
        omega
      have := (hpos h).1
      omega
    have gap : t*b + d ≤ t*a+c ∧ (l ≠ [] → t*b + d < t*a+c) := by
      by_cases h : l = []
      · subst l
        simp at hm
        have h1 := congrFun (congrFun hm.symm 0) 1
        have h2 := congrFun (congrFun hm.symm 1) 1
        change b = 0 at h1
        change d = 1 at h2
        rw [h1,h2,mul_zero]
        simp
        omega
      obtain ⟨_,_,_,hd⟩ := hpos h
      have hle := Nat.mul_le_mul_left t hb
      have ne : b ≠ a ∨ d ≠ c := by
        by_contra! hh
        rcases hh with ⟨rfl,rfl⟩
        rcases show l.length % 2 = 0 ∨ l.length % 2 = 1 by omega with p | p
        · have := he p
          omega
        · have := ho p
          omega
      rcases ne with hba | hdc
      · have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hba) ht
        omega
      omega
    refine ⟨_,_,_,_,cons_matrix t hm,by omega,gap.1,by omega,by omega,
      by omega,fun _ => ⟨prim,ha,by omega,hb⟩,?_,?_,?_⟩
    · simp only [List.length_cons]
      intro h
      have ne : l ≠ [] := by intro e; simp [e] at h
      have := (hpos ne).2.1
      exact ⟨gap.2 ne,by omega⟩
    · simp only [List.length_cons]
      intro h
      linear_combination ho (by omega)
    · simp only [List.length_cons]
      intro h
      linear_combination he (by omega)

lemma peel_digit {s m d t C D E : ℕ} (hd : 0 < d) (hD : D ≤ C)
    (hE : E ≤ C) (h₀ : E = 0 → D < C) (h₁ : C = E → 0 < D)
    (h : d*(t*C+E) = (s+m)*C + D) : (s+m) / d = t := by
  apply Nat.div_eq_of_lt_le
  · by_contra! lt
    have g := Nat.mul_le_mul_right C (show s+m+1 ≤ t*d from lt)
    have he : E = 0 := by
      by_contra! ne
      have := Nat.mul_pos hd (Nat.pos_of_ne_zero ne)
      nlinarith
    have := h₀ he
    nlinarith
  · by_contra! le
    have g := Nat.mul_le_mul_right C le
    have hce : C = E := by
      by_contra! ne
      have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hE (Ne.symm ne)) hd
      nlinarith
    have := h₁ hce
    nlinarith

/-- Transport the two column identities through one digit. -/
lemma transport {s r t m d u e C D E F : ℕ} (hd : 0 < d) (he : 0 < e)
    (hm : u + m = d*t) (hk : e*d + u*u = s*s + r) :
    (d*(t*C+E) = (s+m)*C + D ∧ d*(t*D+F) + s*D = r*C + m*D) ↔
      (e*C = (s+u)*E + F ∧ e*D + s*F = r*E + u*F) := by
  have eq : (d*(t*C+E) = (s+m)*C + D ∧ d*(t*D+F) + s*D = r*C + m*D) ↔
      (d*E + u*C = s*C + D ∧ d*F + (s+u)*D = r*C) := by
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor
      · linear_combination h₁ + C*hm
      · linear_combination h₂ + D*hm
    · rintro ⟨h₁,h₂⟩
      constructor
      · linear_combination h₁ - C*hm
      · linear_combination h₂ - D*hm
  rw [eq]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply Nat.eq_of_mul_eq_mul_left hd
      linear_combination C*hk - (s+u)*h₁ - h₂
    · apply Nat.eq_of_mul_eq_mul_left hd
      linear_combination D*hk + s*h₂ - u*h₂ - r*h₁
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply Nat.eq_of_mul_eq_mul_left he
      linear_combination E*hk + u*h₁ - s*h₁ - h₂
    · apply Nat.eq_of_mul_eq_mul_left he
      linear_combination F*hk + (s+u)*h₂ - r*h₁

lemma entries {a b c d A B C D : ℕ}
    (h : (!![a,b; c,d] : Matrix (Fin 2) (Fin 2) ℕ) = !![A,B; C,D]) :
    a = A ∧ b = B ∧ c = C ∧ d = D :=
  ⟨congrFun (congrFun h 0) 0,congrFun (congrFun h 0) 1,
   congrFun (congrFun h 1) 0,congrFun (congrFun h 1) 1⟩

/-- No divisibility or symmetry assumptions on the list are needed. -/
theorem continued {k s r : ℕ} (hn : ¬ IsSquare k) (hs : k.sqrt = s) (hk : k = s*s+r)
    (i n : ℕ) (hi : 0 < i) :
    (cfState k (i+n)).2 = 1 ↔
      ∃ l : List ℕ, l.length = n ∧ (∀ x ∈ l, 0 < x) ∧
        ∃ A B C D : ℕ, (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D] ∧
          (cfState k i).2*A = (s + (cfState k i).1)*C + D ∧
          (cfState k i).2*B + s*D = r*C + (cfState k i).1*D := by
  induction n generalizing i with
  | zero =>
    have unit : (([] : List ℕ).map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![1,0; 0,1] := by
      simp only [List.map_nil,List.prod_nil]
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    constructor
    · intro ret
      have hret := (state_bound hn i).2.2.2.2.1 hi ret
      rw [hs] at hret
      rw [Nat.add_zero] at ret
      exact ⟨[],rfl,by simp,1,0,0,1,unit,by simp [ret],by simp [hret]⟩
    · rintro ⟨l,hl,_,A,B,C,D,mat,eq,_⟩
      obtain rfl := List.length_eq_zero_iff.mp hl
      obtain ⟨rfl,rfl,rfl,rfl⟩ := entries (unit.symm.trans mat)
      simpa using eq
  | succ n ih =>
    rw [show i+n.succ = (i+1)+n by omega,ih (i+1) (by omega)]
    have hd := (state_bound hn i).1
    have he := (state_bound hn (i+1)).1
    obtain ⟨ht,hm,heq⟩ := advance hn i
    rw [hs] at ht hm
    have heq := heq.trans hk
    constructor
    · rintro ⟨l,hl,pos,C,D,E,F,mat,h1,h2⟩
      refine ⟨_ :: l, by simp [hl], List.forall_mem_cons.mpr ⟨ht,pos⟩,
        _,_,_,_,cons_matrix _ mat,(transport hd he hm heq).mpr ⟨h1,h2⟩⟩
    · rintro ⟨l,hl,pos,A,B,C,D,mat,h1,h2⟩
      obtain ⟨t,l,rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by intro h; simp [h] at hl)
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨_,pos'⟩ := List.forall_mem_cons.mp pos
      obtain ⟨a,b,c,d,m',ha,hb,hc,h0,hc',_⟩ := word_bounds pos'
      obtain ⟨rfl,rfl,rfl,rfl⟩ := entries ((cons_matrix t m').symm.trans mat)
      have hh := peel_digit hd hb hc h0 hc' h1
      rw [hh] at hm
      exact ⟨l,hl,pos',a,b,c,d,m',(transport hd he hm heq).mp ⟨h1,h2⟩⟩

lemma nonsquare_remainder {s r : ℕ} (hr : 0 < r) (hs : r ≤ s+s) :
    ¬ IsSquare (s*s+r) := by
  rintro ⟨x,hx⟩
  rcases le_or_gt x s with h|h
  · have := Nat.mul_le_mul h h
    omega
  have := Nat.mul_le_mul h h
  nlinarith

/-- The upper right entry must equal the lower left by the second
column identity and the first. The period-one case is removed by r ≥ 2. -/
theorem word_iff {s r p : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hs : r ≤ s+s) :
    period (s*s+r) = p ↔
      ∃ l : List ℕ, l.length+1 = p ∧ (∀ x ∈ l, 0 < x) ∧
        ∃ A B D : ℕ, (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] ∧
          r*A = 2*s*B + D := by
  have hn := nonsquare_remainder (by omega : 0 < r) hs
  have h1 : cfState (s*s+r) 1 = (s,r) := by
    simp [cfState, Nat.sqrt_add_eq s hs]
  have hp' := hp.one_lt
  have h := continued hn (Nat.sqrt_add_eq s hs) rfl 1 (p-1) (by decide)
  rw [show 1+(p-1)=p by omega,h1] at h
  rw [prime_test _ _ hp,h1,h]
  simp only [show r ≠ 1 by omega,ne_eq,not_false_eq_true,true_and]
  constructor
  · rintro ⟨l,hl,hl',A,B,C,D,mat,hA,hB⟩
    have eq : B = C := Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by omega)
    subst C
    exact ⟨l,by omega,hl',A,B,D,mat,by rw [two_mul]; exact hA⟩
  · rintro ⟨l,hl,hl',A,B,D,mat,hA⟩
    exact ⟨l,by omega,hl',A,B,B,D,mat,by rw [two_mul] at hA; exact hA,rfl⟩

lemma enclose (t y : ℕ) {l : List ℕ} {u v z w : ℕ}
    (h : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; z,w]) :
    (((t :: l) ++ [y]).map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod =
      !![(t*u+z)*y+(t*v+w),t*u+z; u*y+v,u] := by
  rw [List.map_append,List.prod_append,cons_matrix t h]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma length_bound {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) {A B C D : ℕ}
    (h : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D]) : l.length ≤ A := by
  induction l generalizing A B C D with
  | nil => simp
  | cons t l ih =>
    have ht := hl t (by simp)
    have pos := (List.forall_mem_cons.mp hl).2
    obtain ⟨a,b,c,d,mat,ha,_,_,_,_,plus,_⟩ := word_bounds pos
    obtain ⟨rfl,rfl,rfl,rfl⟩ := entries ((cons_matrix t mat).symm.trans h)
    have := ih pos mat
    have le : a ≤ t*a := Nat.le_mul_of_pos_left _ ht
    simp only [List.length_cons]
    by_cases ne : l = []
    · simp [ne]
      omega
    have := (plus ne).2.1
    omega

/-- The shared outer digit is forced by uniqueness of Euclidean
division. Only symmetry of the product of the inner letters is needed. -/
theorem extract_core {p s r : ℕ} (hp : p.Prime) (large : 13 ≤ p)
    (hr : 2 ≤ r) (hs : r ≤ s+s) (per : period (s*s+r) = p) :
    ∃ (l : List ℕ) (t u v w : ℕ),
      l.length + 3 = p ∧ (∀ x ∈ l, 0 < x) ∧
      (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w] ∧
      0 < t ∧ 10 ≤ u ∧ 0 < v ∧ v < u ∧ 0 < w ∧
      u*w = v*v+1 ∧ r*((t*u+v)*t+(t*v+w)) = 2*s*(t*u+v)+u := by
  obtain ⟨l,hl,pos,A,B,D,mat,eq⟩ := (word_iff hp hr hs).mp per
  obtain ⟨t,L,rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by intro h; simp [h] at hl; omega)
  have ne : L.reverse ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp at h'
    simp [h'] at hl
    omega
  obtain ⟨y,S,hS⟩ := List.exists_cons_of_ne_nil ne
  have rev : L = S.reverse ++ [y] := by rw [← List.reverse_reverse L,hS,List.reverse_cons]
  subst L
  let l := S.reverse
  change (((t :: l) ++ [y]).map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] at mat
  have ht := pos t (by simp)
  have pl : ∀ x ∈ l, 0 < x := fun x h => pos x (by simp [l] at h; simp [h])
  have len : l.length+3 = p := by
    simp only [List.length_cons,List.length_append] at hl
    exact hl
  have odd := hp.eq_two_or_odd
  obtain ⟨u,v,z,w,hM,hu,_,_,_,_,plus,small,det,_⟩ := word_bounds pl
  have hw := det (by omega)
  have vpos := (plus (by intro h; rw [h] at len; simp at len; omega)).1
  obtain ⟨vlt,zlt⟩ := small (by omega)
  have hlen := length_bound pl hM
  obtain ⟨h1,h2,h3,h4⟩ := entries ((enclose t y hM).symm.trans mat)
  have ty : t = y := by
    have e : t*u+z = u*y+v := h2.trans h3.symm
    rcases lt_trichotomy t y with h|h|h
    · have := Nat.mul_le_mul_right u h
      nlinarith
    · exact h
    · have := Nat.mul_le_mul_right u h
      nlinarith
  subst y
  rw [mul_comm u t] at h3
  have zv : z = v := by omega
  subst z
  have wp : 0 < w := by
    by_contra! hh
    rw [show w=0 by omega,mul_zero] at hw
    omega
  exact ⟨l,t,u,v,w,len,pl,hM,ht,by omega,vpos,vlt,wp,hw,by rwa [h1,h2,h4]⟩

lemma outer_det {u v w : ℕ} (det : u*w = v*v+1) (t : ℕ) :
    ((t*u+v)*t+(t*v+w))*u = (t*u+v)*(t*u+v)+1 := by
  linear_combination det

lemma sqrt_bound {r s u v t w : ℕ} (ht : 0 < t) (hv : 0 < v)
    (eq : r*((t*u+v)*t+(t*v+w)) = 2*s*(t*u+v)+u) :
    r*t ≤ 2*s := by
  by_contra! hh
  have h := Nat.mul_le_mul_right (t*u+v) hh
  have h₁ : u ≤ t*u := Nat.le_mul_of_pos_left _ ht
  nlinarith only [Nat.zero_le (r*(t*v+w)), eq, h, h₁, hv]

/-- Construct a period from an inner product, an outer digit and
one equation. The size bound needed by Nat.sqrt follows automatically. -/
theorem realize {l : List ℕ} {p t u v w s r : ℕ} (hp : p.Prime)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (ht : 0 < t) (hv : 0 < v) (hr : 2 ≤ r)
    (eq : r*((t*u+v)*t+(t*v+w)) = 2*s*(t*u+v)+u) :
    ¬ IsSquare (s*s+r) ∧ period (s*s+r) = p := by
  have hb := sqrt_bound ht hv eq
  have hs : r ≤ s+s := by have := Nat.le_mul_of_pos_right r ht; omega
  refine ⟨nonsquare_remainder (by omega) hs, (word_iff hp hr hs).mpr ?_⟩
  refine ⟨(t::l) ++ [t],by simpa using len,?_,_,_,_,?_,eq⟩
  · intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|h)|rfl
    · exact ht
    · exact pos x h
    · exact ht
  · have := enclose t t mat
    rwa [mul_comm u t] at this

lemma get_period {p k : ℕ} (hp : p.Prime) (hn : ¬ IsSquare k) (per : period k = p) :
    ∃ s r : ℕ, k = s*s+r ∧ 2 ≤ r ∧ r ≤ s+s := by
  let s := k.sqrt
  have h : s*s < k := lt_of_le_of_ne (Nat.sqrt_le k) (fun h => hn ⟨s,h.symm⟩)
  have h1 := ((prime_test k p hp).mp per).1
  have e : (cfState k 1).2 = k - s*s := by simp [cfState,s]
  rw [e] at h1
  have hb : k < (s+1)*(s+1) := Nat.lt_succ_sqrt k
  refine ⟨s,k - s*s,by omega,by omega,?_⟩
  have : k ≤ s*s+(s+s) := by nlinarith
  omega

/-- Compare all words with a common length. For a genuine minimum
the integer part of any competing radicand cannot be smaller. -/
lemma least_digit {s r a b : ℕ} (hs : r ≤ s+s) (hb : b ≤ a+a)
    (low : s*s+r ≤ a*a+b) : s ≤ a := by
  have h := Nat.sqrt_le_sqrt low
  rwa [Nat.sqrt_add_eq s hs,Nat.sqrt_add_eq a hb] at h

lemma remainders {F A u s r : ℕ} (det : A*u = F*F+1)
    (eq : r*A = 2*s*F+u) :
    (r : ℤ) + (r*F-2*(s:ℤ)*u)*F = (u:ℤ)*u ∧
    2*(s:ℤ) + (r*F-2*(s:ℤ)*u)*A = (u:ℤ)*F := by
  have hx : (A:ℤ)*u = (F:ℤ)*F+1 := by exact_mod_cast det
  have hy : (r:ℤ)*A = 2*(s:ℤ)*F+u := by exact_mod_cast eq
  constructor
  · linear_combination (u:ℤ)*hy - (r:ℤ)*hx
  · linear_combination (F:ℤ)*hy - 2*(s:ℤ)*hx

lemma parity {A F u : ℕ} {z : ℤ} (det : A*u = F*F+1) {s : ℕ}
    (h : 2*(s:ℤ) + z*A = (u:ℤ)*F) : Even z ∧ Even (u*F) := by
  have par : Even z := by
    by_contra hz
    have odd := Int.not_even_iff_odd.mp hz
    obtain ⟨b,hb⟩ := odd
    have hx : (A:ℤ)*u = (F:ℤ)*F+1 := by exact_mod_cast det
    have eh : (A:ℤ) = (u:ℤ)*F - 2*((s:ℤ)+b*A) := by
      rw [hb] at h
      linarith
    have impossible (a x y : ZMod 4) : a*x = y*y+1 → (2:ZMod 4)*a = 2*(x*y) → False := by
      revert a x y
      decide
    apply impossible A u F
    · have e := congrArg (Int.cast (R := ZMod 4)) hx
      push_cast at e
      exact e
    · have e := congrArg (Int.cast (R := ZMod 4)) eh
      push_cast at e
      rw [e]
      rw [show (2:ZMod 4)*(u*F - 2*((s:ZMod 4)+b*A)) =
        2*((u:ZMod 4)*F)-4*((s:ZMod 4)+b*A) by ring,show (4:ZMod 4) = 0 by decide]
      ring
  refine ⟨par,?_⟩
  obtain ⟨b,hb⟩ := par
  have he : Even ((u*F : ℕ) : ℤ) := by
    refine ⟨(s:ℤ)+b*A,?_⟩
    push_cast
    rw [hb] at h
    linarith
  exact_mod_cast he

/-- Shifting the integer part down by A decreases the remainder
by 2F. A period minimum must stop one shift before r falls below 2. -/
lemma final_shift {l : List ℕ} {p t u v w s r : ℕ} (hp : p.Prime)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (ht : 0 < t) (hv : 0 < v)
    (eq : r*((t*u+v)*t+(t*v+w)) = 2*s*(t*u+v)+u)
    (minim : ∀ j : ℕ, ¬ IsSquare j → period j = p → s*s+r ≤ j) :
    r ≤ 2*(t*u+v)+1 := by
  let A := (t*u+v)*t+(t*v+w)
  let F := t*u+v
  change r*A = 2*s*F+u at eq
  change r ≤ 2*F+1
  by_contra! big
  obtain ⟨b,hb⟩ : ∃ b, r = 2*F+b := Nat.exists_eq_add_of_le (by omega)
  have hb2 : 2 ≤ b := by omega
  have hf : u < F := by
    have := Nat.le_mul_of_pos_left u ht
    unfold F
    omega
  have ha : F ≤ A := by
    have := Nat.le_mul_of_pos_right F ht
    change F ≤ F*t+(t*v+w)
    omega
  have ha' : A ≤ s := by
    by_contra! lt
    rw [hb] at eq
    nlinarith only [eq,Nat.mul_le_mul_right A hb2,Nat.mul_le_mul_right F lt,hf,ha]
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le ha'
  have eq' : b*A = 2*a*F+u := by
    rw [hb,ea] at eq
    nlinarith only [eq]
  obtain ⟨hn,hp'⟩ := realize hp len pos mat ht hv hb2 eq'
  have h := minim _ hn hp'
  have hle : a ≤ s := by omega
  have := Nat.mul_le_mul hle hle
  omega

/-- Lift an admissible pair (t,b) to an actual nonsquare.
The two displayed equations recover its remainder and integer part. -/
lemma lift_pair {l : List ℕ} {p t u v w b r : ℕ} (hp : p.Prime)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (ht : 0 < t) (hv : 0 < v) (det : u*w = v*v+1)
    (par : Even (u*(t*u+v))) (hr : 2 ≤ r)
    (eq : r+2*b*(t*u+v) = u*u) :
    ∃ a : ℕ, 2*a + 2*b*((t*u+v)*t+(t*v+w)) = u*(t*u+v) ∧
      ¬ IsSquare (a*a+r) ∧ period (a*a+r) = p ∧ r ≤ a+a := by
  let A := (t*u+v)*t+(t*v+w)
  let F := t*u+v
  have hA := outer_det det t
  change A*u = F*F+1 at hA
  change r+2*b*F = u*u at eq
  have hmul : r*A + 2*b*A*F = u*F*F + u := by
    linear_combination A*eq + u*hA
  have hf : u < F := by
    have := Nat.le_mul_of_pos_left u ht
    unfold F
    omega
  have ha : F ≤ A := by
    have := Nat.le_mul_of_pos_right F ht
    change F ≤ F*t+(t*v+w)
    omega
  have hle : 2*b*A ≤ u*F := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right A hr,hmul,Nat.mul_le_mul_right F h,ha,hf]
  change Even (u*F) at par
  obtain ⟨c,hc⟩ := par
  obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le (show b*A ≤ c by
    rw [mul_assoc] at hle
    omega)
  have ha'' : 2*a+2*b*A = u*F := by rw [mul_assoc]; omega
  have eq' : r*A = 2*a*F+u := by
    linear_combination hmul - F*ha''
  obtain ⟨hn,hp'⟩ := realize hp len pos mat ht hv hr eq'
  have hb := sqrt_bound ht hv eq'
  have := Nat.le_mul_of_pos_right r ht
  exact ⟨a,ha'',hn,hp',by omega⟩

lemma earlier {u v t e : ℕ} (par : Even (u*(t*u+v))) (step : Even (e*u*u))
    (le : e ≤ t) : Even (u*((t-e)*u+v)) := by
  have h : u*((t-e)*u+v) + e*u*u = u*(t*u+v) := by
    rw [show u*((t-e)*u+v) + e*u*u = u*(((t-e)+e)*u+v) by ring,
      Nat.sub_add_cancel le]
  exact (Nat.even_add.mp (h.symm ▸ par : Even (u*((t-e)*u+v) + e*u*u))).mpr step

lemma positive_pair {l : List ℕ} {p t u v w s r : ℕ} (hp : p.Prime)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (ht : 0 < t) (hu : 10 ≤ u) (hv : 0 < v) (hv' : v < u)
    (det : u*w = v*v+1) (hs : r ≤ s+s)
    (eq : r*((t*u+v)*t+(t*v+w)) = 2*s*(t*u+v)+u)
    (minim : ∀ j : ℕ, ¬ IsSquare j → period j = p → s*s+r ≤ j) :
    ∃ b : ℕ, 0 < b ∧ Even (u*(t*u+v)) ∧
      r+2*b*(t*u+v) = u*u ∧ 2*s+2*b*((t*u+v)*t+(t*v+w)) = u*(t*u+v) ∧
      r ≤ 2*(t*u+v)+1 := by
  let F := t*u+v
  let A := F*t+(t*v+w)
  let z := (r:ℤ)*F-2*(s:ℤ)*u
  have hf : 0 < F := by unfold F; omega
  have hd : A*u = F*F+1 := outer_det det t
  obtain ⟨e1,e2⟩ := remainders hd eq
  change (r:ℤ)+z*F = (u:ℤ)*u at e1
  change 2*(s:ℤ)+z*A = (u:ℤ)*F at e2
  obtain ⟨ev,par⟩ := parity hd e2
  have stop := final_shift hp len pos mat ht hv eq minim
  have hz : 0 < z := by
    by_contra! h
    have le : u*u ≤ r := by
      have hh := mul_nonpos_of_nonpos_of_nonneg h (show (0:ℤ) ≤ F by positivity)
      exact_mod_cast (show (u:ℤ)*u ≤ r by linarith)
    by_cases hsmall : t ≤ 2
    · have h1 := Nat.mul_le_mul_right u hsmall
      have h2 := Nat.mul_le_mul_right u hu
      omega
    have h2 : 0 < t-2 := by omega
    have par' := earlier (t := t) (v := v) par
      (show Even (2*u*u) from (even_two.mul_right u).mul_right u) (by omega)
    obtain ⟨a,ea,hn,ha,hb⟩ := lift_pair (b:=0) (r:=u*u) hp len pos mat h2 hv det par'
      (by nlinarith) (by simp)
    have lo := least_digit hs hb (minim _ hn ha)
    simp only [mul_zero,zero_mul,add_zero] at ea
    have smaller : (t-2)*u+v < F := by
      have := Nat.mul_lt_mul_of_pos_right (show t-2 < t by omega) (show 0 < u by omega)
      unfold F
      omega
    have hh := mul_nonpos_of_nonpos_of_nonneg h (show (0:ℤ) ≤ A by positivity)
    have low : u*F ≤ 2*s := by exact_mod_cast (show (u:ℤ)*F ≤ 2*(s:ℤ) by linarith)
    have := Nat.mul_lt_mul_of_pos_left smaller (show 0 < u by omega)
    omega
  obtain ⟨b,hb⟩ := ev
  have bpos : 0 < b.toNat := by omega
  have zb : z = 2*(b.toNat:ℤ) := by omega
  rw [zb] at e1 e2
  exact ⟨b.toNat,bpos,par,by exact_mod_cast e1,by exact_mod_cast e2,stop⟩

/-- Concavity in the outer digit makes an interior choice impossible.
We keep the increment general so parity is the only restriction on it. -/
lemma endpoint_descent {l : List ℕ} {p t u v w s r b e : ℕ} (hp : p.Prime)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (hu : 0 < u) (hv : 0 < v) (det : u*w = v*v+1) (hs : r ≤ s+s)
    (hb : 0 < b) (par : Even (u*(t*u+v)))
    (eqR : r+2*b*(t*u+v) = u*u)
    (eqS : 2*s+2*b*((t*u+v)*t+(t*v+w)) = u*(t*u+v))
    (minim : ∀ j : ℕ, ¬ IsSquare j → period j = p → s*s+r ≤ j)
    (he : 0 < e) (step : Even (e*u*u)) (het : e < t) :
    r ≤ 2*b*e*u + 1 := by
  by_contra! h
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 2*b*e*u ≤ r by omega)
  have next : Even (u*((t+e)*u+v)) := by
    rw [show u*((t+e)*u+v) = u*(t*u+v)+e*u*u by ring]
    exact par.add step
  obtain ⟨a,ea,hna,pa,ha⟩ := lift_pair (b:=b) hp len pos mat
    (by omega : 0 < t+e) hv det next (by omega : 2 ≤ q) (by
      rw [hq] at eqR
      linear_combination eqR)
  have prev := earlier par step het.le
  obtain ⟨c,ec,hnc,pc,hc⟩ := lift_pair (b:=b) hp len pos mat
    (by omega : 0 < t-e) hv det prev (by omega : 2 ≤ r+2*b*e*u) (by
      linear_combination eqR + 2*b*u*(Nat.sub_add_cancel het.le))
  have al := least_digit hs ha (minim _ hna pa)
  have cl := least_digit hs hc (minim _ hnc pc)
  have hsum : 2*a + 2*c + 4*b*e*e*u = 4*s := by
    generalize hx : t-e = x at ec
    have ex : t = x+e := by omega
    rw [ex] at ea eqS
    linear_combination ea + ec - 2*eqS
  have hpos : 0 < 4*b*e*e*u := by positivity
  omega

/-- Each surviving pair lies in one of two short lists. The smaller
coordinate determines the larger, including the parity correction. -/
theorem pair_code {u v t b r : ℕ} (hu : 10 ≤ u) (ht : 0 < t) (hb : 0 < b)
    (hr : 2 ≤ r) (hR : r+2*b*(t*u+v) = u*u) (par : Even (u*(t*u+v)))
    (final : r ≤ 2*(t*u+v)+1)
    (endpt : (if Even u then 1 else 2) < t → r ≤ 2*b*(if Even u then 1 else 2)*u+1) :
    let m := Nat.sqrt ((u-1)/2)
    let T := (u*u-(2+2*b*v))/(2*b*u)
    (t ≤ m ∧ b = (u*u-2)/(2*(t*u+v))) ∨
    (m < t ∧ b ≤ m ∧ t = (if Even (u*(T*u+v)) then T else T-1)) := by
  let m := Nat.sqrt ((u-1)/2)
  let e := (if Even u then 1 else 2)
  let T := (u*u-(2+2*b*v))/(2*b*u)
  have um : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have sb : 0 < 2*b*u := by have : 0 < u := (by omega); positivity
  have factor : 2*b*t < u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
    nlinarith only [hR,hr,Nat.zero_le (2*b*v)]
  by_cases small : t ≤ m
  · left
    refine ⟨small, (Nat.div_eq_of_lt_le ?_ ?_).symm⟩
    · have : 2+b*(2*(t*u+v)) ≤ u*u := by nlinarith only [hR,hr]
      omega
    · have : u*u ≤ (b+1)*(2*(t*u+v))+1 := by nlinarith only [hR,final]
      have : 0 < (b+1)*(2*(t*u+v)) := by have : 0 < u := (by omega); positivity
      omega
  have mt : m < t := by omega
  have bm : b ≤ m := by
    by_contra! lt
    have h1 : (u-1)/2 < (m+1)*(m+1) := Nat.lt_succ_sqrt _
    have h2 : (m+1)*(m+1) ≤ b*t := Nat.mul_le_mul lt mt
    rw [mul_assoc] at factor
    omega
  have he : e < t := by unfold e; split <;> omega
  have stop : r ≤ 2*b*e*u+1 := endpt he
  have lo : t ≤ T := by
    apply (Nat.le_div_iff_mul_le sb).mpr
    have : 2+2*b*v+t*(2*b*u) ≤ u*u := by nlinarith only [hR,hr]
    omega
  have hi : T < t+e := by
    apply (Nat.div_lt_iff_lt_mul sb).mpr
    have : u*u ≤ 2*b*v+(t+e)*(2*b*u)+1 := by nlinarith only [hR,stop]
    have : 0 < (t+e)*(2*b*u) := Nat.mul_pos (by omega) sb
    omega
  right
  refine ⟨mt,bm,?_⟩
  change t = (if Even (u*(T*u+v)) then T else T-1)
  by_cases heven : Even u
  · have : e = 1 := if_pos heven
    rw [if_pos (heven.mul_right _)]
    omega
  have : e = 2 := if_neg heven
  have either : T = t ∨ T = t+1 := by omega
  rcases either with ha|ha
  · rw [ha,if_pos par]
  rw [ha]
  have bad : ¬ Even (u*((t+1)*u+v)) := by
    rw [show u*((t+1)*u+v) = u*(t*u+v)+u*u by ring,Nat.even_add]
    intro h
    exact heven (or_self_iff.mp (Nat.even_mul.mp (h.mp par)))
  rw [if_neg bad]
  omega

/-- A bound for *all* surviving arithmetic pairs for a fixed core.
No comparison against other words or trial radicands is needed. -/
theorem candidate_count (u v : ℕ) (hu : 10 ≤ u) (S : Finset (ℕ × ℕ))
    (good : ∀ t b, (t,b) ∈ S → 0 < t ∧ 0 < b ∧ Even (u*(t*u+v)) ∧
      ∃ r : ℕ, 2 ≤ r ∧ r+2*b*(t*u+v) = u*u ∧ r ≤ 2*(t*u+v)+1 ∧
        ((if Even u then 1 else 2) < t → r ≤ 2*b*(if Even u then 1 else 2)*u+1)) :
    S.card ≤ 2*Nat.sqrt ((u-1)/2) := by
  let m := Nat.sqrt ((u-1)/2)
  let I := Finset.Icc 1 m
  let f := fun t : ℕ => (t,(u*u-2)/(2*(t*u+v)))
  let g := fun b : ℕ =>
    let T := (u*u-(2+2*b*v))/(2*b*u)
    ((if Even (u*(T*u+v)) then T else T-1),b)
  have sub : S ⊆ I.image f ∪ I.image g := by
    rintro ⟨t,b⟩ h
    obtain ⟨ht,hb,par,r,hr,hR,fin,last⟩ := good t b h
    rw [Finset.mem_union]
    rcases pair_code hu ht hb hr hR par fin last with ⟨le,eq⟩|⟨_,le,eq⟩
    · exact .inl (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨ht,le⟩,Prod.ext rfl eq.symm⟩)
    · exact .inr (Finset.mem_image.mpr ⟨b,Finset.mem_Icc.mpr ⟨hb,le⟩,Prod.ext eq.symm rfl⟩)
  have hi : I.card = m := by simp [I,Nat.card_Icc]
  calc
    S.card ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [hi,two_mul]

/-- The core can be stored using just its first half. -/
theorem mirror {l : List ℕ} {A B D : ℕ} (hl : ∀ x ∈ l, 0 < x)
    (even : l.length % 2 = 0)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D]) : l.reverse = l := by
  induction l using List.bidirectionalRec generalizing A B D with
  | nil => rfl
  | singleton x => simp
  | cons_append t l y ih =>
    have inner : ∀ x ∈ l, 0 < x := fun x h => hl x (by simp [h])
    simp only [List.length_cons,List.length_append,List.length_nil] at even
    have pe : l.length % 2 = 0 := by omega
    obtain ⟨u,v,z,w,m',hu,_,_,_,_,_,small,_⟩ := word_bounds inner
    have bounds : v < u ∧ z < u := by
      by_cases h : l = []
      · subst l
        have unit : (([] : List ℕ).map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![1,0; 0,1] := by
          simp only [List.map_nil,List.prod_nil]
          ext a b
          fin_cases a <;> fin_cases b <;> rfl
        obtain ⟨rfl,rfl,rfl,rfl⟩ := entries (unit.symm.trans m')
        decide
      exact small (by have := List.length_pos_iff.mpr h; omega)
    obtain ⟨_,e,f,_⟩ := entries ((enclose t y m').symm.trans mat)
    have ty : t = y := by
      have hi : B / u = t := by
        rw [← e]
        exact Nat.div_eq_of_lt_le (by omega) (by nlinarith [bounds.2])
      have hj : B / u = y := by
        rw [← f,mul_comm u y]
        exact Nat.div_eq_of_lt_le (by omega) (by nlinarith [bounds.1])
      exact hi.symm.trans hj
    subst y
    rw [mul_comm u t] at f
    have zv : z = v := by omega
    subst z
    simp [List.reverse_cons,List.reverse_append,ih inner pe m']

lemma bounded_letters {k s r : ℕ} (hn : ¬ IsSquare k) (hs : k.sqrt = s)
    (hk : k = s*s+r) (i : ℕ) {l : List ℕ} (pos : ∀ x ∈ l, 0 < x)
    {A B C D : ℕ} (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D])
    (h1 : (cfState k i).2*A = (s + (cfState k i).1)*C + D)
    (h2 : (cfState k i).2*B + s*D = r*C + (cfState k i).1*D) :
    ∀ x ∈ l, x ≤ 2*s := by
  induction l generalizing i A B C D with
  | nil => simp
  | cons t l ih =>
    have pos' := (List.forall_mem_cons.mp pos).2
    obtain ⟨a,b,c,d,m',_,hb,hc,h0,hc',_⟩ := word_bounds pos'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := entries ((cons_matrix t m').symm.trans mat)
    obtain ⟨hd,hbnd,_⟩ := state_bound hn i
    have he := (state_bound hn (i+1)).1
    have hh := peel_digit hd hb hc h0 hc' h1
    obtain ⟨_,hm,heq⟩ := advance hn i
    rw [hs] at hbnd hm
    rw [hh] at hm
    obtain ⟨g1,g2⟩ := (transport hd he hm (heq.trans hk)).mp ⟨h1,h2⟩
    refine List.forall_mem_cons.mpr ⟨?_,ih _ pos' m' g1 g2⟩
    rw [← hh]
    exact (Nat.div_le_self _ _).trans (by omega)

lemma digit_cap {s r : ℕ} (hr : 2 ≤ r) (hs : r ≤ s+s)
    {l : List ℕ} (pos : ∀ x ∈ l, 0 < x) {A B D : ℕ}
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D]) (eq : r*A = 2*s*B+D) :
    ∀ x ∈ l, x ≤ 2*s := by
  have h1 : cfState (s*s+r) 1 = (s,r) := by simp [cfState,Nat.sqrt_add_eq s hs]
  exact bounded_letters (nonsquare_remainder (by omega) hs) (Nat.sqrt_add_eq s hs)
    rfl 1 pos mat (by rw [h1]; rw [two_mul s] at eq; exact eq) (by rw [h1])

-- By @JJYYY-JJY.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/mo-311650.R1.H2.lean#L343-L346 (via LTS Wiki)
theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

lemma large_prime {n : ℕ} (hn : 6 ≤ n) : 13 ≤ Nat.nth Nat.Prime (n-1) := by
  rw [← nth_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

/-- The competitors in the two tasks are plain finite matrix certificates. -/
theorem competitor {p k : ℕ} (hp : p.Prime) (large : 13 ≤ p) :
    (∃ j < k, ¬ IsSquare j ∧ period j = p) ↔
    ∃ (a d : ℕ) (L : List ℕ) (A B D : ℕ),
        a*a+d < k ∧ 2 ≤ d ∧ d ≤ a+a ∧ L.length+1 = p ∧ L.reverse = L ∧
        (∀ x ∈ L, 0 < x ∧ x ≤ 2*a) ∧
        (L.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] ∧
        d*A = 2*a*B+D := by
  constructor
  · rintro ⟨j,hj,hn,per⟩
    obtain ⟨a,d,rfl,hd,ha⟩ := get_period hp hn per
    obtain ⟨L,len,pos,A,B,D,mat,eq⟩ := (word_iff hp hd ha).mp per
    have odd := hp.eq_two_or_odd
    have rev := mirror pos (by omega) mat
    have cap := digit_cap hd ha pos mat eq
    exact ⟨a,d,L,A,B,D,hj,hd,ha,len,rev,fun x h => ⟨pos x h,cap x h⟩,mat,eq⟩
  · rintro ⟨a,d,L,A,B,D,hj,hd,ha,len,_,bd,mat,eq⟩
    exact ⟨_,hj,nonsquare_remainder (by omega) ha,(word_iff hp hd ha).mpr
      ⟨L,len,fun x h => (bd x h).1,A,B,D,mat,eq⟩⟩

/-- Small outer digit. Recover the coefficient b by one division. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
    let p := Nat.nth Nat.Prime (n-1)
    ∀ (l : List ℕ) (u v w : ℕ), l.length+3 = p → l.reverse = l →
      (∀ x ∈ l, 0 < x ∧ x < 2*(3^(p-1)+2)) →
      (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w] →
      10 ≤ u → 0 < v → v < u → 0 < w → u*w = v*v+1 →
      let m := Nat.sqrt ((u-1)/2)
      ∀ t : ℕ, 0 < t → t ≤ m →
      let b := (u*u-2)/(2*(t*u+v))
      0 < b →
      let F := t*u+v
      let A := F*t+(t*v+w)
      let r := u*u-2*b*F
      let s := (u*F-2*b*A)/2
      let k := s*s+r
      Even (u*F) → 2 ≤ r → r ≤ 2*F+1 →
      ((if Even u then 1 else 2) < t → r ≤ 2*b*(if Even u then 1 else 2)*u+1) →
      2 ∣ k → ¬ Squarefree k → k < (3^(p-1)+2)^2 →
      ∃ (a d : ℕ) (L : List ℕ) (A B D : ℕ),
        a*a+d < k ∧ 2 ≤ d ∧ d ≤ a+a ∧ L.length+1 = p ∧ L.reverse = L ∧
        (∀ x ∈ L, 0 < x ∧ x ≤ 2*a) ∧
        (L.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] ∧
        d*A = 2*a*B+D

/-- Large outer digit. Recover the last admissible digit of the right parity. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
    let p := Nat.nth Nat.Prime (n-1)
    ∀ (l : List ℕ) (u v w : ℕ), l.length+3 = p → l.reverse = l →
      (∀ x ∈ l, 0 < x ∧ x < 2*(3^(p-1)+2)) →
      (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w] →
      10 ≤ u → 0 < v → v < u → 0 < w → u*w = v*v+1 →
      let m := Nat.sqrt ((u-1)/2)
      ∀ b : ℕ, 0 < b → b ≤ m →
      let T := (u*u-(2+2*b*v))/(2*b*u)
      let t := (if Even (u*(T*u+v)) then T else T-1)
      m < t →
      let F := t*u+v
      let A := F*t+(t*v+w)
      let r := u*u-2*b*F
      let s := (u*F-2*b*A)/2
      let k := s*s+r
      Even (u*F) → 2 ≤ r → r ≤ 2*F+1 →
      ((if Even u then 1 else 2) < t → r ≤ 2*b*(if Even u then 1 else 2)*u+1) →
      2 ∣ k → ¬ Squarefree k → k < (3^(p-1)+2)^2 →
      ∃ (a d : ℕ) (L : List ℕ) (A B D : ℕ),
        a*a+d < k ∧ 2 ≤ d ∧ d ≤ a+a ∧ L.length+1 = p ∧ L.reverse = L ∧
        (∀ x ∈ L, 0 < x ∧ x ≤ 2*a) ∧
        (L.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] ∧
        d*A = 2*a*B+D

lemma from_descent (h : OMA.R_oeis_a350545_R1_H1_R1.H2)
    {n : ℕ} (hn : 6 ≤ n) (ne : n ≠ 9)
    {l : List ℕ} {u v w t b : ℕ}
    (len : l.length+3 = Nat.nth Nat.Prime (n-1)) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (hv : 0 < v) (det : u*w = v*v+1) (ht : 0 < t) (par : Even (u*(t*u+v))) :
    let p := Nat.nth Nat.Prime (n-1)
    let F := t*u+v
    let A := F*t+(t*v+w)
    let r := u*u-2*b*F
    let s := (u*F-2*b*A)/2
    let k := s*s+r
    2 ≤ r → 2 ∣ k → ¬ Squarefree k → k < (3^(p-1)+2)^2 →
    ∃ (a d : ℕ) (L : List ℕ) (A B D : ℕ),
        a*a+d < k ∧ 2 ≤ d ∧ d ≤ a+a ∧ L.length+1 = p ∧ L.reverse = L ∧
        (∀ x ∈ L, 0 < x ∧ x ≤ 2*a) ∧
        (L.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; B,D] ∧
        d*A = 2*a*B+D := by
  intro p F A r s k hr even ns lim
  have hp : p.Prime := Nat.prime_nth_prime _
  have hR : r+2*b*(t*u+v) = u*u := by unfold r F at hr ⊢; omega
  obtain ⟨a,ea,hn',hp',_⟩ := lift_pair hp len pos mat ht hv det par hr hR
  have sa : s = a := by
    change (u*(t*u+v)-2*b*((t*u+v)*t+(t*v+w)))/2 = a
    rw [← ea]
    omega
  have ka : k = a*a+r := by unfold k; rw [sa]
  rw [← ka] at hn' hp'
  apply (competitor hp (large_prime hn)).mp
  obtain ⟨j,hj,nj,pj⟩ := h n hn ne k even ns hn' hp' lim
  exact ⟨j,hj,nj,pj.trans hp'⟩

/-- Neither subproblem strengthens the given step. -/
theorem necessary (h : OMA.R_oeis_a350545_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ne p l u v w len _ bd mat _ hv _ _ det m t ht _ b _ F A r s k par hr _ _ even ns lim
    exact from_descent h hn ne len (fun x h => (bd x h).1) mat hv det ht par (b:=b) hr even ns lim
  · intro n hn ne p l u v w len _ bd mat _ hv _ _ det m b _ _ T t mt F A r s k par hr _ _ even ns lim
    exact from_descent h hn ne len (fun x h => (bd x h).1) mat hv det (t:=t)
      (by omega) par (b:=b) hr even ns lim

/-- A counterexample would be a global minimum. Its core and exactly
one of the two short indices would supply a counterexample to H1 or H2. -/
theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1.H2 := by
  intro small large n hn ne k even ns hn' per lim
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have big : 13 ≤ p := large_prime hn
  rw [per]
  change ∃ j < k, ¬ IsSquare j ∧ period j = p
  obtain ⟨s,r,rfl,hr,hs⟩ := get_period hp hn' per
  by_contra contra
  have minim (j : ℕ) (nj : ¬ IsSquare j) (perj : period j = p) : s*s+r ≤ j :=
    le_of_not_gt fun hj => contra ⟨j,hj,nj,perj⟩
  obtain ⟨l,t,u,v,w,len,pos,mat,ht,hu,hv,lt,hw,det,eq⟩ :=
    extract_core hp big hr hs per
  obtain ⟨b,hb,par,hR,hS,fin⟩ := positive_pair hp len pos mat ht hu hv lt det hs eq minim
  let e := if Even u then 1 else 2
  have he : 0 < e := by unfold e; split <;> decide
  have step : Even (e*u*u) := by
    unfold e
    split
    · exact ((show Even u by assumption).mul_left 1).mul_right u
    · exact (even_two.mul_right u).mul_right u
  have last := endpoint_descent hp len pos mat (by omega) hv det hs hb par hR hS minim he step
  have codes := pair_code hu ht hb hr hR par fin last
  have rev := mirror pos (by have := hp.eq_two_or_odd; omega) mat
  have lims : s < 3^(p-1)+2 := by
    change s*s+r < (3^(p-1)+2)^2 at lim
    by_contra! h
    have := Nat.mul_le_mul h h
    rw [pow_two] at lim
    omega
  have letters : ∀ x ∈ l, 0 < x ∧ x < 2*(3^(p-1)+2) := by
    have whole := enclose t t mat
    rw [mul_comm u t] at whole
    have good : ∀ x ∈ (t::l) ++ [t], 0 < x := by
      intro x hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with (rfl|h)|rfl
      · exact ht
      · exact pos x h
      · exact ht
    have cap := digit_cap hr hs good whole eq
    intro x h
    have := cap x (by simp [h])
    exact ⟨pos x h,by omega⟩
  have recoverR : u*u-2*b*(t*u+v) = r := by omega
  have recoverS : (u*(t*u+v)-2*b*((t*u+v)*t+(t*v+w)))/2 = s := by
    rw [← hS]
    omega
  apply contra
  apply (competitor hp big).mpr
  rcases codes with ⟨ht',code⟩|⟨ht',hb',code⟩
  · have out := small n hn ne l u v w len rev letters mat hu hv lt hw det t ht ht'
    dsimp only at out
    rw [← code,recoverR,recoverS] at out
    exact out hb par hr fin last even ns lim
  · have out := large n hn ne l u v w len rev letters mat hu hv lt hw det b hb hb'
    dsimp only at out
    rw [← code,recoverR,recoverS] at out
    exact out ht' par hr fin last even ns lim

end OMA.R_oeis_a350545_R1_H1_R1_H2_R2
