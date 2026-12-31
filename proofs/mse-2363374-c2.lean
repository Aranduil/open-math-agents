import OMAStatements.S_mse_2363374_c2

open OMA.S_mse_2363374_c2
open MvPolynomial

private abbrev Exp := Fin 2 →₀ ℕ
private abbrev SeqPoly := MvPolynomial (Fin 2) ℤ

private noncomputable def exponent (a b : ℕ) : Exp :=
  Finsupp.single 0 (2 * a) + Finsupp.single 1 b

private theorem exponent_add (a b c d : ℕ) :
    exponent a b + exponent c d = exponent (a+c) (b+d) := by
  ext i
  fin_cases i <;> simp [exponent, Finsupp.add_apply, Finsupp.single_apply] <;> omega

private theorem exponent_inj {a b c d : ℕ} (h : exponent a b = exponent c d) :
    a = c ∧ b = d := by
  have h0 := congrArg (fun x : Exp => x 0) h
  have h1 := congrArg (fun x : Exp => x 1) h
  simp [exponent, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
  omega

private def Positive (p : SeqPoly) : Prop := ∀ d, 0 ≤ p.coeff d

private theorem mem_add {p q : SeqPoly} (hp : Positive p) (hq : Positive q) (d : Exp) :
    d ∈ (p + q).support ↔ d ∈ p.support ∨ d ∈ q.support := by
  simp only [mem_support_iff, coeff_add]
  have h := hp d
  have h' := hq d
  omega

private theorem positive_add {p q : SeqPoly} (hp : Positive p) (hq : Positive q) :
    Positive (p+q) := fun d => by rw [coeff_add]; exact add_nonneg (hp d) (hq d)

private theorem positive_mul {p q : SeqPoly} (hp : Positive p) (hq : Positive q) :
    Positive (p*q) := fun d => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

private theorem mem_mul {p q : SeqPoly} (hp : Positive p) (hq : Positive q) (d : Exp) :
    d ∈ (p*q).support ↔ ∃ u v : Exp, u + v = d ∧ u ∈ p.support ∧ v ∈ q.support := by
  classical
  rw [mem_support_iff, coeff_mul]
  have hn : ∀ i ∈ Finset.HasAntidiagonal.antidiagonal d, 0 ≤ p.coeff i.1 * q.coeff i.2 :=
    fun i _ => mul_nonneg (hp i.1) (hq i.2)
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hn]
  simp [Finset.mem_antidiagonal, mem_support_iff, mul_eq_zero, not_or]

private def Shape (p : SeqPoly) (w k : ℕ) : Prop :=
  Positive p ∧ ∀ d : Exp, d ∈ p.support ↔
    ∃ a b : ℕ, d = exponent a b ∧ 0 < a+b ∧ w*a+b ≤ k

private theorem split_weight (w k a b : ℕ) (hw : w = 1 ∨ w = 2)
    (hlo : w*k < w*a+b) (hhi : w*a+b ≤ 2*(w*k)) :
    ∃ c d : ℕ, c ≤ a ∧ d ≤ b ∧
      0 < c+d ∧ 0 < (a-c)+(b-d) ∧
      w*c+d ≤ w*k ∧ w*(a-c)+(b-d) ≤ w*k := by
  by_cases h : k ≤ a
  · refine ⟨k, 0, h, Nat.zero_le _, ?_⟩
    rcases hw with rfl | rfl <;> omega
  · refine ⟨a, w*(k-a), le_rfl, ?_⟩
    rcases hw with rfl | rfl <;> omega

private theorem shape_step {p q : SeqPoly} {v w k l : ℕ}
    (hp : Shape p v l) (hq : Shape q w (w*k))
    (hw : w = 1 ∨ w = 2)
    (hin : ∀ a b : ℕ, v*a+b ≤ l → w*a+b ≤ 2*(w*k))
    (hout : ∀ a b : ℕ, w*a+b ≤ w*k → v*a+b ≤ l) :
    Shape (p+q^2) w (2*(w*k)) := by
  rw [pow_two]
  refine ⟨positive_add hp.1 (positive_mul hq.1 hq.1), fun d => ?_⟩
  rw [mem_add hp.1 (positive_mul hq.1 hq.1), hp.2, mem_mul hq.1 hq.1]
  constructor
  · rintro (⟨a,b,rfl,ha,hb⟩ | ⟨u,v,huv,hu,hv⟩)
    · exact ⟨a,b,rfl,ha,hin a b hb⟩
    · obtain ⟨a,b,rfl,hab,hab'⟩ := (hq.2 u).mp hu
      obtain ⟨c,e,rfl,hce,hce'⟩ := (hq.2 v).mp hv
      refine ⟨a+c,b+e,huv.symm.trans (exponent_add a b c e),by omega,?_⟩
      rw [Nat.mul_add]
      omega
  · rintro ⟨a,b,rfl,hab,hbound⟩
    by_cases h : w*a+b ≤ w*k
    · exact Or.inl ⟨a,b,rfl,hab,hout a b h⟩
    · obtain ⟨c,e,hc,he,hce,hr,hce',hr'⟩ :=
        split_weight w k a b hw (by omega) hbound
      refine Or.inr ⟨exponent c e, exponent (a-c) (b-e), ?_,
        (hq.2 _).mpr ⟨c,e,rfl,hce,hce'⟩,
        (hq.2 _).mpr ⟨a-c,b-e,rfl,hr,hr'⟩⟩
      rw [exponent_add, Nat.add_sub_of_le hc, Nat.add_sub_of_le he]

private theorem positive_mono (e : Exp) : Positive (monomial e (1 : ℤ)) := by
  classical
  intro d
  rw [coeff_monomial]
  split <;> norm_num

private theorem mem_mono (e d : Exp) : d ∈ (monomial e (1 : ℤ)).support ↔ d = e := by
  classical
  simp [mem_support_iff, coeff_monomial, eq_comm]

private theorem seq_three :
    seq 3 = monomial (exponent 0 1) 1 + monomial (exponent 1 0) 1 := by
  rw [seq, seq, seq, X_pow_eq_monomial, X]
  simp [exponent]

private theorem seq_four : seq 4 = seq 3 + monomial (exponent 0 2) 1 := by
  rw [seq, seq, X_pow_eq_monomial]
  simp [exponent]

private theorem shape_three : Shape (seq 3) 1 1 := by
  rw [seq_three]
  refine ⟨positive_add (positive_mono _) (positive_mono _), fun d => ?_⟩
  rw [mem_add (positive_mono _) (positive_mono _), mem_mono, mem_mono]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,1,rfl,by decide,by decide⟩
    · exact ⟨1,0,rfl,by decide,by decide⟩
  · rintro ⟨a,b,rfl,hab,h⟩
    have h' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

private theorem shape_four : Shape (seq 4) 2 2 := by
  rw [seq_four]
  refine ⟨positive_add shape_three.1 (positive_mono _), fun d => ?_⟩
  rw [mem_add shape_three.1 (positive_mono _), shape_three.2, mem_mono]
  constructor
  · rintro (⟨a,b,rfl,hab,h⟩ | rfl)
    · exact ⟨a,b,rfl,hab,by omega⟩
    · exact ⟨0,2,rfl,by decide,by decide⟩
  · rintro ⟨a,b,rfl,hab,h⟩
    by_cases h' : a+b ≤ 1
    · exact Or.inl ⟨a,b,rfl,hab,by omega⟩
    · have hh : a = 0 ∧ b = 2 := by omega
      rcases hh with ⟨rfl,rfl⟩
      exact Or.inr rfl

private theorem shape_five : Shape (seq 5) 1 2 := by
  rw [seq]
  exact shape_step (k := 1) shape_four shape_three (Or.inl rfl)
    (by intro a b h; omega) (by intro a b h; omega)

private theorem shapes (t : ℕ) :
    Shape (seq (2*t+4)) 2 (2*2^t) ∧ Shape (seq (2*t+5)) 1 (2*2^t) := by
  induction t with
  | zero => exact ⟨shape_four,shape_five⟩
  | succ t ih =>
    have he : Shape (seq (2*(t+1)+4)) 2 (2*2^(t+1)) := by
      rw [show 2*(t+1)+4 = (2*t+3)+3 by omega,
        show seq ((2*t+3)+3) = seq (2*t+5) + seq (2*t+4)^2 from rfl,
        pow_succ (2 : ℕ) t,
        show 2*(2^t*2) = 2*(2*2^t) by ring]
      exact shape_step ih.2 ih.1 (Or.inr rfl)
        (by intro a b h; omega) (by intro a b h; omega)
    refine ⟨he, ?_⟩
    rw [show 2*(t+1)+5 = (2*t+4)+3 by omega,
      show seq ((2*t+4)+3) = seq (2*t+6) + seq (2*t+5)^2 from rfl,
      show 2*t+6 = 2*(t+1)+4 by omega, pow_succ (2 : ℕ) t,
      show 2*(2^t*2) = 2*(1*(2*2^t)) by ring]
    have hq : Shape (seq (2*t+5)) 1 (1*(2*2^t)) := by simpa using ih.2
    exact shape_step he hq (Or.inl rfl)
      (by rw [pow_succ]; intro a b h; omega) (by rw [pow_succ]; intro a b h; omega)

private theorem card_shape {p : SeqPoly} {w k : ℕ} (hw : 0 < w) (h : Shape p w (w*k)) :
    2*(p.support.card+1) = (k+1)*(w*k+2) := by
  classical
  let e : (Σ _ : ℕ, ℕ) ↪ Exp :=
    ⟨fun ab => exponent ab.1 ab.2, by
      rintro ⟨a,b⟩ ⟨c,d⟩ he
      obtain ⟨rfl,rfl⟩ := exponent_inj he
      rfl⟩
  let s := (Finset.range (k+1)).sigma (fun a => Finset.range (w*(k-a)+1))
  have hzero : exponent 0 0 ∈ s.map e := by
    apply Finset.mem_map.mpr
    exact ⟨⟨0,0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_range.mpr (by dsimp; omega)⟩, rfl⟩
  have hs : p.support = (s.map e).erase (exponent 0 0) := by
    ext d
    rw [h.2, Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨a,b,rfl,hab,hb⟩
      have ha : a ≤ k := by
        by_contra! hn
        have := Nat.mul_lt_mul_of_pos_left hn hw
        omega
      have hm : w*(k-a) = w*k-w*a := Nat.mul_sub_left_distrib w k a
      refine ⟨fun hz => ?_, ⟨⟨a,b⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, rfl⟩⟩
      obtain ⟨rfl,rfl⟩ := exponent_inj hz
      omega
    · rintro ⟨hz,⟨⟨a,b⟩,hab,rfl⟩⟩
      obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp hab
      simp only [Finset.mem_range] at ha hb
      have hm : w*(k-a) = w*k-w*a := Nat.mul_sub_left_distrib w k a
      have hle : w*a ≤ w*k := Nat.mul_le_mul_left _ (by omega)
      refine ⟨a,b,rfl,?_,by omega⟩
      by_contra! hn
      have ha' : a = 0 := by omega
      have hb' : b = 0 := by omega
      exact hz (by subst a; subst b; rfl)
  have hc := Finset.card_erase_add_one hzero
  rw [← hs, Finset.card_map, Finset.card_sigma] at hc
  rw [hc]
  simp only [Finset.card_range]
  have hre := Finset.sum_range_reflect (fun i => w*i+1) (k+1)
  simp only [Nat.add_sub_cancel] at hre
  rw [hre]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hh := congrArg (fun v : ℕ => w*v) (Finset.sum_range_id_mul_two (k+1))
  simp only [Nat.add_sub_cancel] at hh
  nlinarith

private theorem card_even (t : ℕ) :
    (seq (2*t+4)).support.card = 2^t * (2^t+2) := by
  have h := card_shape (by decide : 0 < (2 : ℕ)) (shapes t).1
  nlinarith

private theorem card_odd (t : ℕ) :
    (seq (2*t+5)).support.card = 2^t * (2^(t+1)+3) := by
  have h := card_shape (k := 2*2^t) (by decide : 0 < (1 : ℕ))
    (by simpa using (shapes t).2)
  rw [pow_succ]
  simp only [one_mul] at h
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_2363374_c2.main := by
  have h7 := card_odd 1
  norm_num at h7
  refine ⟨h7, by rw [h7]; decide, ?_, ?_, ?_⟩
  · intro m hm
    have h : 2*(m-1)+4 = 2*m+2 := by omega
    simpa only [h] using card_even (m-1)
  · intro m hm
    have h : 2*(m-1)+5 = 2*m+3 := by omega
    have h' : m-1+1 = m := by omega
    simpa only [h,h'] using card_odd (m-1)
  · intro n hn
    have casesN : n = 6 ∨ (∃ t : ℕ, n = 2*t+7) ∨ (∃ t : ℕ, n = 2*t+8) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · by_cases h' : n = 6
        · exact Or.inl h'
        · exact Or.inr (Or.inr ⟨(n-8)/2,by omega⟩)
      · exact Or.inr (Or.inl ⟨(n-7)/2,by omega⟩)
    rcases casesN with rfl | ⟨t,rfl⟩ | ⟨t,rfl⟩
    · have h := card_shape (k := 1) (by decide : 0 < (1 : ℕ)) shape_three
      norm_num at h
      have h3 : (seq 3).support.card = 2 := by omega
      have h4 := card_even 0
      have h5 := card_odd 0
      have h6 := card_even 1
      norm_num at h4 h5 h6
      norm_num [h3,h4,h5,h6]
    · rw [show 2*t+7 = 2*(t+1)+5 by omega,
        show 2*(t+1)+5-1 = 2*(t+1)+4 by omega,
        show 2*(t+1)+5-2 = 2*t+5 by omega,
        show 2*(t+1)+5-3 = 2*t+4 by omega,
        card_odd,card_even,card_odd,card_even]
      push_cast
      simp only [pow_succ, Nat.cast_ofNat]
      ring
    · rw [show 2*t+8 = 2*(t+2)+4 by omega,
        show 2*(t+2)+4-1 = 2*(t+1)+5 by omega,
        show 2*(t+2)+4-2 = 2*(t+1)+4 by omega,
        show 2*(t+2)+4-3 = 2*t+5 by omega,
        card_even,card_odd,card_even,card_odd]
      push_cast
      simp only [pow_succ, Nat.cast_ofNat]
      ring
