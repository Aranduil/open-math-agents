import OMAStatements.S_mo_86224_c2

open OMA.S_mo_86224_c2
open Finset Filter
open scoped Topology

private noncomputable def disk (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n)).filter
    (fun p => Real.pi * ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) ≤ (n : ℝ) ^ 2)

private theorem disk_mem (n : ℕ) (x y : ℤ) :
    (x, y) ∈ disk n ↔
      -(n : ℤ) ≤ x ∧ x ≤ n ∧ -(n : ℤ) ≤ y ∧ y ≤ n ∧
      Real.pi * ((x : ℝ)^2 + (y : ℝ)^2) ≤ (n : ℝ)^2 := by
  simp only [disk, mem_filter, mem_product, mem_Icc, Int.cast_add, Int.cast_pow]
  tauto

private theorem count_disk (n : ℕ) : pts n = (disk n).card := by
  classical
  unfold pts
  apply card_bij (fun p _ => ((p.1 : ℤ) - n, (p.2 : ℤ) - n))
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    rw [disk_mem]
    push_cast at h ⊢
    refine ⟨by omega, by omega, by omega, by omega, h.2⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega⟩
  · rintro ⟨x,y⟩ h
    rw [disk_mem] at h
    have hx : (((x + (n : ℤ)).toNat : ℕ) : ℤ) = x + n := Int.toNat_of_nonneg (by omega)
    have hy : (((y + (n : ℤ)).toNat : ℕ) : ℤ) = y + n := Int.toNat_of_nonneg (by omega)
    refine ⟨((x + n).toNat, (y + n).toNat), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hx, hy]
      push_cast
      simpa using h.2.2.2.2
    · simp only [hx, hy, add_sub_cancel_right]

private theorem count_mod (n : ℕ) : ∃ k : ℕ, pts n = 4 * k + 1 := by
  classical
  let A := (disk n).filter (fun p => 0 < p.1 ∧ 0 ≤ p.2)
  let B := (disk n).filter (fun p => p.1 ≤ 0 ∧ 0 < p.2)
  let C := (disk n).filter (fun p => p.1 < 0 ∧ p.2 ≤ 0)
  let D := (disk n).filter (fun p => 0 ≤ p.1 ∧ p.2 < 0)
  let E : Finset (ℤ × ℤ) := {(0,0)}
  have rot (x y : ℤ) : (-y,x) ∈ disk n ↔ (x,y) ∈ disk n := by
    simp only [disk_mem, Int.cast_neg, neg_sq]
    rw [add_comm ((y : ℝ)^2)]
    constructor <;> rintro ⟨ha,hb,hc,hd,hh⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, hh⟩
  have card_rot (U V : Finset (ℤ × ℤ))
      (h : ∀ x y : ℤ, (-y,x) ∈ V ↔ (x,y) ∈ U) : U.card = V.card := by
    apply card_bij (fun p _ => (-p.2,p.1))
    · rintro ⟨x,y⟩ hp
      exact (h x y).2 hp
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ he
      simp only [Prod.mk.injEq, neg_inj] at he ⊢
      exact he.symm
    · rintro ⟨x,y⟩ hp
      exact ⟨(y,-x), (h y (-x)).1 (by simpa using hp), by simp⟩
  have hAB := card_rot A B (by
    intro x y
    simp only [A, B, mem_filter, rot]
    constructor <;> rintro ⟨hm,ha,hb⟩ <;> exact ⟨hm,by omega,by omega⟩)
  have hBC := card_rot B C (by
    intro x y
    simp only [B, C, mem_filter, rot]
    constructor <;> rintro ⟨hm,ha,hb⟩ <;> exact ⟨hm,by omega,by omega⟩)
  have hCD := card_rot C D (by
    intro x y
    simp only [C, D, mem_filter, rot]
    constructor <;> rintro ⟨hm,ha,hb⟩ <;> exact ⟨hm,by omega,by omega⟩)
  have he : (0,0) ∈ disk n := by
    rw [disk_mem]
    simp [sq_nonneg]
  have hu : disk n = A ∪ B ∪ C ∪ D ∪ E := by
    ext ⟨x,y⟩
    simp only [A, B, C, D, E, mem_union, mem_filter, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hs : (0 < x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ 0 < y) ∨ (x < 0 ∧ y ≤ 0) ∨
          (0 ≤ x ∧ y < 0) ∨ (x = 0 ∧ y = 0) := by omega
      rcases hs with ha | hb | hc | hd | hz
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h,ha⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h,hb⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h,hc⟩))
      · exact Or.inl (Or.inr ⟨h,hd⟩)
      · exact Or.inr hz
    · rintro ((((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨rfl,rfl⟩)
      all_goals assumption
  have dAB : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨x,y⟩
    simp only [A, B, mem_filter]
    omega
  have dC : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    rintro ⟨x,y⟩
    simp only [A, B, C, mem_union, mem_filter]
    omega
  have dD : Disjoint (A ∪ B ∪ C) D := by
    rw [disjoint_left]
    rintro ⟨x,y⟩
    simp only [A, B, C, D, mem_union, mem_filter]
    omega
  have dE : Disjoint (A ∪ B ∪ C ∪ D) E := by
    rw [disjoint_left]
    rintro ⟨x,y⟩
    simp only [A, B, C, D, E, mem_union, mem_filter, mem_singleton, Prod.mk.injEq]
    omega
  refine ⟨A.card, ?_⟩
  rw [count_disk, hu, card_union_of_disjoint dE, card_union_of_disjoint dD,
    card_union_of_disjoint dC, card_union_of_disjoint dAB]
  simp only [E, card_singleton]
  omega

private theorem bounds (k : ℕ) :
    (2*k+1)^2 ≤ pts (3*k) ∧ pts (3*k) ≤ (4*k+1)^2 := by
  classical
  let box (r : ℕ) : Finset (ℤ × ℤ) := Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r
  have cb (r : ℕ) : (box r).card = (2*r+1)^2 := by
    simp only [box, card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [count_disk, ← cb k, show 4*k+1 = 2*(2*k)+1 by omega, ← cb (2*k)]
  have hp := Real.pi_gt_three
  have hq := Real.pi_lt_four
  constructor <;> apply card_le_card <;> rintro ⟨x,y⟩ h
  · simp only [box, mem_product, mem_Icc] at h
    rw [disk_mem]
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := h
    have hkr : (0 : ℝ) ≤ k := by positivity
    have hx : (x : ℝ)^2 ≤ (k : ℝ)^2 := by
      have ha' : -(k : ℝ) ≤ x := by exact_mod_cast ha
      have hb' : (x : ℝ) ≤ k := by exact_mod_cast hb
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr ha')]
    have hy : (y : ℝ)^2 ≤ (k : ℝ)^2 := by
      have hc' : -(k : ℝ) ≤ y := by exact_mod_cast hc
      have hd' : (y : ℝ) ≤ k := by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hc')]
    push_cast
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (add_nonneg (sq_nonneg (x : ℝ)) (sq_nonneg (y : ℝ)))]
  · rw [disk_mem] at h
    simp only [box, mem_product, mem_Icc]
    have hs : 3 * ((x : ℝ)^2 + (y : ℝ)^2) ≤ (3 * (k : ℝ))^2 := by
      have hh := h.2.2.2.2
      push_cast at hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (add_nonneg (sq_nonneg (x : ℝ)) (sq_nonneg (y : ℝ)))]
    have hk : (0 : ℝ) ≤ k := by positivity
    have hx : (x : ℝ)^2 ≤ (2 * (k : ℝ))^2 := by nlinarith [sq_nonneg (y : ℝ)]
    have hy : (y : ℝ)^2 ≤ (2 * (k : ℝ))^2 := by nlinarith [sq_nonneg (x : ℝ)]
    have lim (z : ℤ) (hz : (z : ℝ)^2 ≤ (2 * (k : ℝ))^2) :
        -(↑(2*k) : ℤ) ≤ z ∧ z ≤ (↑(2*k) : ℤ) := by
      have hh : |(z : ℝ)| ≤ 2 * (k : ℝ) := (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by simpa using hz)
      obtain ⟨ha,hb⟩ := abs_le.mp hh
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
    exact ⟨lim x hx, lim y hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_86224_c2.main := by
  rintro ⟨P,N,h⟩
  have hbound (k : ℕ) (hk : N ≤ 3*k) :
      (2*(k : ℝ)+1)^2 ≤ P.eval (3*(k : ℝ)) ∧
        P.eval (3*(k : ℝ)) ≤ (4*(k : ℝ)+1)^2 := by
    have hh := h (3*k) hk
    push_cast at hh
    rw [← hh]
    exact_mod_cast bounds k
  let Q : Polynomial ℝ := Polynomial.X ^ 2
  have hQd : Q.degree = 2 := by simp [Q, Polynomial.degree_X_pow]
  have hQc : Q.leadingCoeff = 1 := by simp [Q]
  have hQe (x : ℝ) : Q.eval x = x^2 := by simp [Q]
  have ht : Tendsto (fun k : ℕ => 3 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  let f (k : ℕ) := P.eval (3*(k : ℝ)) / Q.eval (3*(k : ℝ))
  have hf : ∀ᶠ k in atTop, (1/3 : ℝ) ≤ f k ∧ f k ≤ 17/9 := by
    filter_upwards [eventually_ge_atTop (max N 10)] with k hk
    have hh := hbound k (by omega)
    have hk' : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have hpos : 0 < (3 * (k : ℝ))^2 := by positivity
    dsimp [f]
    rw [hQe, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> nlinarith [sq_nonneg (k : ℝ),
      mul_nonneg (show 0 ≤ (k : ℝ) - 10 by linarith) (show 0 ≤ (k : ℝ) by positivity)]
  have hd' : P.degree = Q.degree := by
    rcases lt_trichotomy P.degree Q.degree with hlt | heq | hgt
    · have hf0 : Tendsto f atTop (𝓝 0) :=
        (Polynomial.div_tendsto_atTop_zero_of_degree_lt P Q hlt).comp ht
      have hh : (1/3 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hf0 (hf.mono fun _ hh => hh.1)
      norm_num at hh
    · exact heq
    · rcases le_or_gt 0 (P.leadingCoeff / Q.leadingCoeff) with hnonneg | hneg
      · have hQne : Q ≠ 0 := by intro hh; simp [hh] at hQc
        have hab : Tendsto f atTop atTop :=
          (Polynomial.div_tendsto_atTop_of_degree_gt P Q hgt hQne hnonneg).comp ht
        obtain ⟨k,hk,hk'⟩ := (hf.and (hab.eventually_ge_atTop 2)).exists
        linarith [hk.2]
      · have hab : Tendsto f atTop atBot :=
          (Polynomial.div_tendsto_atBot_of_degree_gt' P Q hgt hneg).comp ht
        obtain ⟨k,hk,hk'⟩ := (hf.and (hab.eventually_le_atBot 0)).exists
        linarith [hk.1]
  have hd : P.natDegree = 2 := by
    exact Polynomial.natDegree_eq_of_degree_eq_some (hd'.trans hQd)
  have hlim : Tendsto f atTop (𝓝 (P.coeff 2)) := by
    have heq : P.coeff 2 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    rw [heq, ← div_one P.leadingCoeff, ← hQc]
    exact (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q hd').comp ht
  have hc : 0 < P.coeff 2 ∧ P.coeff 2 < 2 := by
    have hlo : (1/3 : ℝ) ≤ P.coeff 2 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hf.mono fun _ hh => hh.1)
    have hhi : P.coeff 2 ≤ (17/9 : ℝ) :=
      le_of_tendsto_of_tendsto hlim tendsto_const_nhds (hf.mono fun _ hh => hh.2)
    constructor <;> linarith
  obtain ⟨n,hn⟩ := count_mod N
  obtain ⟨m,hm⟩ := count_mod (N+1)
  obtain ⟨l,hl⟩ := count_mod (N+2)
  have he (x : ℝ) : P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x^2 := by
    rw [Polynomial.eval_eq_sum_range]
    simp [hd, Finset.sum_range_succ]
  have h₀ := h N le_rfl
  have h₁ := h (N+1) (by omega)
  have h₂ := h (N+2) (by omega)
  rw [hn, he] at h₀
  rw [hm, he] at h₁
  rw [hl, he] at h₂
  push_cast at h₀ h₁ h₂
  have hz : 2 * P.coeff 2 = 4 * ((l : ℝ) - 2*m + n) := by nlinarith
  have hi : 0 < (l : ℤ) - 2*m + n ∧ (l : ℤ) - 2*m + n < 1 := by
    constructor
    · exact_mod_cast (show 0 < (l : ℝ) - 2*m + n by linarith [hc.1])
    · exact_mod_cast (show (l : ℝ) - 2*m + n < 1 by linarith [hc.2])
  omega
