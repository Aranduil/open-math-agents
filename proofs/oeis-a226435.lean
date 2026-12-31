import OMAStatements.S_oeis_a226435

/-! Proof of OMA.S_oeis_a226435.main (Bala e.g.f. for A226435), via a shift of the Entringer triangle. -/

namespace OMA.S_oeis_a226435

open PowerSeries Nat

open Finset

theorem d_sin : d⁄dX ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2, show (k + k + 1) / 2 = (k + k) / 2 by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ]; push_cast
    field_simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, zero_mul]

theorem d_cos : d⁄dX ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2]; simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ (2 * k + 1)]; push_cast
    field_simp
    ring

theorem cc_cos : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem cc_sin : constantCoeff (sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [sin]

theorem sin_sq_add_cos_sq : sin ℚ ^ 2 + cos ℚ ^ 2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_sin, d_cos, derivative_one]; ring
  · simp [cc_sin, cc_cos]

theorem cos_mul_inv : cos ℚ * (cos ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_cos]; norm_num)

/-- `sec + tan`. -/
noncomputable def S : PowerSeries ℚ := (1 + sin ℚ) * (cos ℚ)⁻¹

theorem two_dS : 2 * d⁄dX ℚ S = 1 + S ^ 2 := by
  have hc := cos_mul_inv
  have hsc := sin_sq_add_cos_sq
  have hd : d⁄dX ℚ S = cos ℚ * (cos ℚ)⁻¹ + (1 + sin ℚ) * (sin ℚ * ((cos ℚ)⁻¹) ^ 2) := by
    rw [S, Derivation.leibniz, derivative_inv', map_add, derivative_one, d_sin, d_cos]
    simp only [smul_eq_mul]; ring
  rw [hd, S]
  linear_combination (1 - cos ℚ * (cos ℚ)⁻¹) * hc + ((cos ℚ)⁻¹) ^ 2 * hsc

/-- `n!` times the `n`-th coefficient. -/
noncomputable def e (f : PowerSeries ℚ) (n : ℕ) : ℚ := (n ! : ℚ) * coeff n f

theorem e_succ (f : PowerSeries ℚ) (n : ℕ) : e f (n + 1) = e (d⁄dX ℚ f) n := by
  rw [e, e, coeff_derivative, Nat.factorial_succ]; push_cast; ring

theorem e_mul (f g : PowerSeries ℚ) (n : ℕ) :
    e (f * g) n = ∑ p ∈ range (n + 1), (n.choose p : ℚ) * e f p * e g (n - p) := by
  rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  simp only [e]
  rw [Nat.choose_eq_factorial_div_factorial hp, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hp)
    (by positivity)]
  push_cast
  field_simp

theorem e_add (f g : PowerSeries ℚ) (n : ℕ) : e (f + g) n = e f n + e g n := by
  simp [e, mul_add]

theorem e_sin_succ (n : ℕ) : e (sin ℚ) (n + 1) = e (cos ℚ) n := by rw [e_succ, d_sin]

theorem e_cos_succ (n : ℕ) : e (cos ℚ) (n + 1) = - e (sin ℚ) n := by
  rw [e_succ, d_cos]; simp [e]

theorem pascal (f : ℕ → ℚ) (k : ℕ) :
    ∑ q ∈ range (k + 2), ((k + 1).choose q : ℚ) * f q =
      ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f q +
        ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f (q + 1) := by
  have h1 : ∑ q ∈ range (k + 2), (k.choose q : ℚ) * f q =
      ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f q := by
    rw [sum_range_succ, Nat.choose_succ_self]; simp
  rw [← h1, sum_range_succ' _ (k + 1), sum_range_succ' (fun q => (k.choose q : ℚ) * f q) (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  ring

/-- Closed form of the Entringer numbers through `cos`, `sin` and `sec`. -/
noncomputable def Ent (n k : ℕ) : ℚ :=
  ∑ p ∈ range (n - k + 1), ((n - k).choose p : ℚ) * (e (cos ℚ) p * e (cos ℚ)⁻¹ (n - p)) +
    ∑ q ∈ range (k + 1), (k.choose q : ℚ) * (e (sin ℚ) q * e (cos ℚ)⁻¹ (n - q))

theorem e_one_succ (n : ℕ) : e 1 (n + 1) = 0 := by simp [e, coeff_one]

theorem e_zero_sin : e (sin ℚ) 0 = 0 := by
  simp [e, coeff_zero_eq_constantCoeff_apply, cc_sin]

theorem Ent_zero (n : ℕ) : Ent (n + 1) 0 = 0 := by
  have h := e_mul (cos ℚ) (cos ℚ)⁻¹ (n + 1)
  rw [cos_mul_inv, e_one_succ] at h
  simp only [Ent, Nat.sub_zero, zero_add, sum_range_one, Nat.choose_zero_right, e_zero_sin]
  simp only [mul_assoc] at h
  linarith [h]

theorem Ent_rec (n k : ℕ) (hk : k ≤ n) : Ent (n + 1) (k + 1) = Ent (n + 1) k + Ent n (n - k) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + k := ⟨n - k, by omega⟩
  have h1 : N + k + 1 - (k + 1) = N := by omega
  have h2 : N + k + 1 - k = N + 1 := by omega
  have h3 : N + k - (N + k - k) = k := by omega
  have h4 : N + k - k = N := by omega
  have h5 : N + k - N = k := by omega
  simp only [Ent, h1, h2, h4, h5]
  rw [pascal (fun q => e (sin ℚ) q * e (cos ℚ)⁻¹ (N + k + 1 - q)) k,
    pascal (fun p => e (cos ℚ) p * e (cos ℚ)⁻¹ (N + k + 1 - p)) N]
  have hA : ∀ q, e (sin ℚ) (q + 1) * e (cos ℚ)⁻¹ (N + k + 1 - (q + 1)) =
      e (cos ℚ) q * e (cos ℚ)⁻¹ (N + k - q) := by
    intro q; rw [e_sin_succ, show N + k + 1 - (q + 1) = N + k - q by omega]
  have hB : ∀ p, e (cos ℚ) (p + 1) * e (cos ℚ)⁻¹ (N + k + 1 - (p + 1)) =
      -(e (sin ℚ) p * e (cos ℚ)⁻¹ (N + k - p)) := by
    intro p; rw [e_cos_succ, show N + k + 1 - (p + 1) = N + k - p by omega]; ring
  simp only [hA, hB, mul_neg, sum_neg_distrib]
  ring

theorem Ent_diag (n : ℕ) : Ent n n = e S n := by
  have h := e_mul (sin ℚ) (cos ℚ)⁻¹ n
  simp only [Ent, Nat.sub_self, zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero]
  simp only [mul_assoc] at h
  rw [← h, S, add_mul, one_mul, e_add]
  simp [e, coeff_zero_eq_constantCoeff_apply, cc_cos]

/-- prefix sums -/
theorem Ent_prefix (n v : ℕ) (hv : v ≤ n + 1) :
    Ent (n + 1) v = ∑ t ∈ range v, Ent n (n - t) := by
  induction v with
  | zero => simp [Ent_zero]
  | succ v ih => rw [Ent_rec n v (by omega), ih (by omega), sum_range_succ]

theorem Ent_suffix (n v : ℕ) (hv : v ≤ n + 1) :
    Ent (n + 1) (n + 1 - v) = ∑ u ∈ Ico v (n + 1), Ent n u := by
  rw [Ent_prefix _ _ (by omega),range_eq_Ico,
    sum_Ico_reflect (Ent n) 0 (by omega : n+1-v ≤ n+1),Nat.sub_sub_self hv,Nat.sub_zero]

-- b is the expected direction (true for a descent), t is the number
-- of values below the previous entry. Count mismatches and alternate.
def err {m : ℕ} : (n : ℕ) → Bool → ℕ → (Fin n → Fin m) → ℕ
  | 0,_,_,_ => 0
  | n+1,b,t,x =>
    let u := (x 0).val
    let d := decide (u<t)
    (if d = b then 0 else 1) + err n (!d) u (Fin.tail x)

theorem errMap {m k : ℕ} (f : Fin m → Fin k) (hf : StrictMono f)
    (n : ℕ) (x : Fin n → Fin m) (b : Bool) (t r : ℕ)
    (h : ∀ i, (f i).val < r ↔ i.val < t) :
    err n b r (f ∘ x) = err n b t x := by
  induction n generalizing b t r with
  | zero => rfl
  | succ n ih =>
    simp only [err,Function.comp_apply,h]
    congr 1
    exact ih (Fin.tail x) _ _ _ (fun i => hf.lt_iff_lt)

abbrev W (n : ℕ) := Equiv.Perm (Fin n)

noncomputable def put {n : ℕ} (v : Fin (n+1)) (σ : W n) : W (n+1) :=
  Equiv.ofBijective (Fin.cons v (v.succAbove ∘ σ)) (Finite.injective_iff_bijective.mp
    (Fin.cons_injective_of_injective (by rintro ⟨i,h⟩;exact Fin.succAbove_ne v _ h)
      (Fin.succAbove_right_injective.comp σ.injective)))

theorem sumPut {n : ℕ} (f : W (n+1) → ℚ) :
    ∑ σ,f σ = ∑ v : Fin (n+1), ∑ τ : W n, f (put v τ) := by
  have h : Function.Bijective (fun p : Fin (n+1) × W n => put p.1 p.2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [W,Fintype.card_perm,Nat.factorial_succ]⟩
    rintro ⟨v,s⟩ ⟨w,t⟩ e
    have he : v=w := by simpa [put] using DFunLike.congr_fun e 0
    subst w
    have : s=t := by
      apply Equiv.ext
      intro i
      simpa [put] using DFunLike.congr_fun e i.succ
    rw [this]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.ofBijective _ h) _ _ (fun _ => rfl)).symm

theorem errPut {n : ℕ} (v : Fin (n+1)) (σ : W n) (b : Bool) (t : ℕ) :
    err (n+1) b t (put v σ) =
      (if decide (v.val<t) = b then 0 else 1) + err n (!(decide (v.val<t))) v.val σ := by
  simp [err,put]
  exact errMap v.succAbove (Fin.strictMono_succAbove v) _ _ _ _ _
    (fun i => Fin.succAbove_lt_iff_castSucc_lt v i)

def T (n : ℕ) (b : Bool) (t d : ℕ) : ℚ :=
  ∑ σ : W n, if err n b t σ ≤ d then 1 else 0

def nextT (n d : ℕ) (b c : Bool) (u : ℕ) : ℚ :=
  if c = b then T n (!c) u d else if d=0 then 0 else T n (!c) u (d-1)

theorem T_succ (n : ℕ) (b : Bool) (t d : ℕ) (ht : t ≤ n+1) :
    T (n+1) b t d = (∑ u ∈ range t, nextT n d b true u) +
      ∑ u ∈ Ico t (n+1), nextT n d b false u := by
  let f (u : ℕ) := nextT n d b (decide (u<t)) u
  have h (v : Fin (n+1)) :
      (∑ σ : W n, if err (n+1) b t (put v σ) ≤ d then (1:ℚ) else 0) = f v.val := by
    simp only [errPut,f,nextT]
    split
    · simp [T]
    cases d <;> simp [T,add_comm 1]
  rw [T,sumPut]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range f,← sum_range_add_sum_Ico f ht]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [f,decide_eq_true (mem_range.mp hi)]
  refine sum_congr rfl fun i hi => ?_
  simp only [f,decide_eq_false (not_lt.mpr (mem_Ico.mp hi).1)]

-- Allowing one error just shifts the Entringer table by one row.
theorem table (n t : ℕ) (ht : t ≤ n) :
    T n true t 0 = Ent n t ∧ T n false t 0 = Ent n (n-t) ∧
    T n true t 1 = Ent (n+1) (t+1) ∧ T n false t 1 = Ent (n+1) (n-t+1) := by
  induction n generalizing t with
  | zero =>
    obtain rfl : t=0 := by omega
    have h : Ent 0 0=1 := by simp [Ent_diag,e,S,coeff_zero_eq_constantCoeff_apply,cc_sin,cc_cos,constantCoeff_inv]
    simp [Ent_rec 0 0,Ent_zero,h,T,err,W]
  | succ n ih =>
    have l : ∑ i ∈ range t,T n false i 0 = Ent (n+1) t := by
      rw [Ent_prefix _ _ ht]
      exact sum_congr rfl (fun i hi => (ih i (by have := mem_range.mp hi;omega)).2.1)
    have r : ∑ i ∈ Ico t (n+1),T n true i 0 = Ent (n+1) (n+1-t) := by
      rw [Ent_suffix _ _ ht]
      exact sum_congr rfl (fun i hi => (ih i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).1)
    have l' : ∑ i ∈ range t,T n false i 1 = Ent (n+2) t := by
      rw [Ent_prefix _ _ (by omega)]
      apply sum_congr rfl
      intro i hi
      have h : i ≤ n := by have := mem_range.mp hi;omega
      rw [(ih i h).2.2.2,show n-i+1=n+1-i by omega]
    have r' : ∑ i ∈ Ico t (n+1),T n true i 1 =
        ∑ i ∈ Ico (t+1) (n+2), Ent (n+1) i := by
      rw [← sum_Ico_add' (Ent (n+1)) t (n+1) 1]
      exact sum_congr rfl (fun i hi => (ih i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).2.2.1)
    simp only [T_succ n _ _ _ ht,nextT,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,if_true,if_false,one_ne_zero,Nat.sub_self,l,r,l',r',sum_const_zero,zero_add,add_zero]
    rw [Ent_rec (n+1) t ht,show n+1-t+1=n+2-t by omega,Ent_suffix (n+1) t (by omega),
      sum_eq_sum_Ico_succ_bot (show t<n+2 by omega)]
    simp

def dropAt {m n : ℕ} (x : Fin (n+1) → Fin m) (i : Fin n) :=
  decide ((x i.succ).val < (x i.castSucc).val)

def repeats {m n : ℕ} (x : Fin (n+2) → Fin m) : ℕ :=
  ∑ i : Fin n, if dropAt x i.castSucc = dropAt x i.succ then 1 else 0

theorem errTail {m n : ℕ} (x : Fin (n+2) → Fin m) (b : Bool) :
    err (n+1) b (x 0).val (Fin.tail x) =
      (if dropAt x 0 = b then 0 else 1) + repeats x := by
  induction n generalizing b with
  | zero => simp [err,dropAt,repeats,Fin.tail]
  | succ n ih =>
    rw [err]
    rw [ih (Fin.tail x)]
    conv_rhs => rw [repeats,Fin.sum_univ_succ]
    congr 1
    simp only [repeats,dropAt,Fin.tail,Fin.succ_castSucc,Fin.castSucc_zero]
    split_ifs <;> simp_all

theorem counts (n : ℕ) (σ : W (n+2)) : repeats σ = #(betweenSet σ) := by
  have hit (i : Fin n) :
      dropAt σ i.castSucc = dropAt σ i.succ ↔ i.castSucc.succ ∈ betweenSet σ := by
    let l := i.castSucc.castSucc
    let c := i.castSucc.succ
    let r := i.succ.succ
    have h₁ : σ l ≠ σ c := σ.injective.ne (by simp [l,c,Fin.ext_iff])
    have h₂ : σ c ≠ σ r := σ.injective.ne (by simp [c,r,Fin.ext_iff])
    simp only [dropAt,Fin.succ_castSucc,decide_eq_decide,betweenSet,mem_filter,mem_univ,true_and]
    change ((σ c).val < (σ l).val ↔ (σ r).val < (σ c).val) ↔ _
    constructor
    · intro h
      exact ⟨l,r,rfl,rfl,by change (σ l < σ c ∧ σ c < σ r) ∨ (σ r < σ c ∧ σ c < σ l);omega⟩
    rintro ⟨a,b,ha,hb,h⟩
    have ea : a=l := Fin.ext (by simpa [l] using Nat.succ.inj ha)
    have eb : b=r := Fin.ext (by simpa [r] using hb.symm)
    subst a;subst b
    change (σ l < σ c ∧ σ c < σ r) ∨ (σ r < σ c ∧ σ c < σ l) at h
    omega
  rw [repeats,← card_filter]
  apply card_bij (fun i _ => i.castSucc.succ)
  · intro i hi; exact (hit i).mp (mem_filter.mp hi).2
  · intro i _ j _ h;simpa using h
  intro i hi
  obtain ⟨a,b,ha,hb,_⟩ := (mem_filter.mp hi).2
  let j : Fin n := ⟨a.val,by omega⟩
  have e : j.castSucc.succ=i := Fin.ext ha
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hit j).mpr (e.symm ▸ hi)⟩,e⟩

-- Choose the virtual first comparison. Exactly one of the two choices
-- yields one error if and only if there is at most one real repetition.
theorem a_formula (k : ℕ) : (a (k+2) : ℚ) = 2 * (e S (k+3) - e S (k+2)) := by
  let n := k+2
  have eq : (a (k+2) : ℚ) =
      (T n true n 1 - T n true n 0) + (T n false 0 1 - T n false 0 0) := by
    rw [a,Finset.natCast_card_filter]
    unfold T n
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    have l : err (k+2) true (k+2) σ = err (k+1) false (σ 0).val (Fin.tail σ) := by
      rw [err]
      simp only [decide_eq_true (σ 0).isLt,↓reduceIte,zero_add,Bool.not_true]
    have r : err (k+2) false 0 σ = err (k+1) true (σ 0).val (Fin.tail σ) := by
      rw [err]
      simp only [not_lt_zero,decide_false,↓reduceIte,zero_add,Bool.not_false]
    rw [l,r,errTail,errTail,counts]
    cases dropAt σ 0 <;> rcases #(betweenSet σ) with _|_|k <;> norm_num
  obtain ⟨x,_,y,_⟩ := table n n le_rfl
  obtain ⟨_,u,_,v⟩ := table n 0 (Nat.zero_le _)
  rw [eq,x,y,u,v,Nat.sub_zero,Ent_diag,Ent_diag]
  unfold n
  ring

theorem eX (n : ℕ) (hn : 2 ≤ n) : e (1 + X) n = 0 := by
  rw [e, map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega)]; ring

theorem solution_main : ∀ n : ℕ, (a n : ℚ) =
    (n ! : ℚ) * coeff n (1 + X + ((1 + sin ℚ) * (cos ℚ)⁻¹ - 1) ^ 2 : PowerSeries ℚ) := by
  intro n
  have hSdef : (1 + sin ℚ) * (cos ℚ)⁻¹ = S := rfl
  rw [hSdef]
  have hccS : constantCoeff S = 1 := by
    simp [S, constantCoeff_inv, cc_cos, cc_sin]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have ha : a n = 1 := by
      unfold a
      rw [Finset.filter_true_of_mem]
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        interval_cases n <;> rfl
      · intro σ _
        calc (betweenSet σ).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ < 2 := by simp; omega
    rw [ha]
    interval_cases n
    · simp [coeff_zero_eq_constantCoeff_apply, hccS]
    · rw [map_add, map_add, coeff_one, coeff_X, pow_two, coeff_mul,
        Finset.Nat.antidiagonal_succ]
      simp [coeff_zero_eq_constantCoeff_apply, hccS]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_formula]
    have hsq : (S - 1) ^ 2 = d⁄dX ℚ S + d⁄dX ℚ S - S - S := by
      linear_combination (-1 : PowerSeries ℚ) * two_dS
    have : (((k + 2) ! : ℕ) : ℚ) * coeff (k + 2) (1 + X + (S - 1) ^ 2) =
        e (1 + X) (k + 2) + (e (d⁄dX ℚ S) (k + 2) + e (d⁄dX ℚ S) (k + 2) - e S (k + 2) -
          e S (k + 2)) := by
      simp only [e, hsq, map_add, map_sub]; ring
    rw [this, eX _ (by omega), ← e_succ]
    ring

end OMA.S_oeis_a226435
theorem OMA.solution : type_of% @OMA.S_oeis_a226435.main := OMA.S_oeis_a226435.solution_main
