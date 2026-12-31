import OMAStatements.S_oeis_a106228

-- Source: https://oeis.org/A106228
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

open OMA.S_oeis_a106228 PowerSeries
open Finset hiding mk

-- Extend by zero, so both halves of a split have ordinary natural indices.
private structure G (n : ℕ) (b : ℕ → ℕ) where
  v : ℕ → ℕ
  lt : ∀ i < n, v i < b i
  tail : ∀ i, n ≤ i → v i = 0
  ok : ∀ i j k, i < j → j < k → k < n → v j < v i → v k < v i

private lemma extG {n b} {u w : G n b} (h : ∀ i < n, u.v i = w.v i) : u = w := by
  have e : u.v = w.v := by
    funext i
    exact if hi : i < n then h i hi else (u.tail i (by omega)).trans (w.tail i (by omega)).symm
  cases u; cases w; congr

private def asFin (n : ℕ) (b : ℕ → ℕ) : G n b ≃
    {e : (i : Fin n) → Fin (b i) //
      ∀ i j k : Fin n, i < j → j < k → ¬ ((e j : ℕ) < e i ∧ (e i : ℕ) ≤ e k)} where
  toFun e := ⟨fun i => ⟨e.v i,e.lt i i.isLt⟩,fun i j k h g t =>
    (e.ok i j k h g k.isLt t.1).not_ge t.2⟩
  invFun e := by
    refine ⟨fun i => if h : i < n then e.val ⟨i,h⟩ else 0,?_,?_,?_⟩
    · intro i hi; simp [hi]
    · intro i hi; simp [hi.not_gt]
    intro i j k a d f
    have t := e.property ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,f⟩ a d
    simp only [dif_pos (show i < n by omega),dif_pos (show j < n by omega),dif_pos f]
    omega
  left_inv e := extG fun i h => dif_pos h
  right_inv e := Subtype.ext (funext fun i => Fin.ext (dif_pos i.isLt))

private noncomputable instance (n b) : Fintype (G n b) := Fintype.ofEquiv _ (asFin n b).symm

private abbrev Parts (n : ℕ) (b : ℕ → ℕ) :=
  Σ (c : Fin (b 0)) (i : Fin (n+1)), G i (fun t => b (t+1)-c) × G (n-i) (fun _ => c)

private def joinG {n b} (hb : Monotone b) : Parts n b → G (n+1) b
  | ⟨c,i,u,w⟩ => by
    refine ⟨fun j => if j = 0 then c.val else if j ≤ i then u.v (j-1)+c else w.v (j-1-i),?_,?_,?_⟩
    · intro j h
      split_ifs with e t
      · simp [e]
      · have a := u.lt (j-1) (by omega)
        rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at a
        omega
      · exact (w.lt _ (by omega)).trans (c.isLt.trans_le (hb (Nat.zero_le j)))
    · intro j h
      rw [if_neg (by omega),if_neg (by omega),w.tail _ (by omega)]
    intro j k l a d h
    have f := u.ok (j-1) (k-1) (l-1)
    have g := w.ok (j-1-i) (k-1-i) (l-1-i)
    have r : i.val < l → w.v (l-1-i) < c := fun _ => w.lt _ (by omega)
    split_ifs <;> omega

private lemma bijG {n b} (hb : Monotone b) : Function.Bijective (joinG (n:=n) hb) := by
  constructor
  · rintro ⟨c,i,u,w⟩ ⟨d,j,x,y⟩ h
    have e (k : ℕ) := congrArg (fun z => z.v k) h
    have : c = d := Fin.ext (by simpa [joinG] using e 0)
    subst d
    have : i = j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with a|a|a
      · have t := e (i.val+1)
        simp [joinG, show i.val+1 ≤ j.val by omega] at t
        have := w.lt 0 (by omega)
        omega
      · exact a
      · have t := e (j.val+1)
        simp [joinG,show j.val+1 ≤ i.val by omega] at t
        have := y.lt 0 (by omega)
        omega
    subst j
    have eu : u = x := by
      apply extG
      intro k hk
      simpa [joinG,show k+1 ≤ i.val by omega] using e (k+1)
    have ew : w = y := by
      apply extG
      intro k hk
      simpa [joinG,show ¬ k+i.val+1 ≤ i.val by omega] using e (k+i.val+1)
    rw [eu,ew]
  intro e
  let c := e.v 0
  have h : ∃ i, i = n ∨ e.v (i+1) < c := ⟨n,.inl rfl⟩
  let i := Nat.find h
  have hi : i ≤ n := Nat.find_min' h (.inl rfl)
  have hl (j) (hj : j < i) : c ≤ e.v (j+1) :=
    le_of_not_gt fun t => Nat.find_min h hj (.inr t)
  have hr (j) (hj : j < n-i) : e.v (j+i+1) < c := by
    have a : e.v (i+1) < c := (Nat.find_spec h).resolve_left (by omega)
    by_cases z : j = 0
    · simpa [z] using a
    exact e.ok 0 (i+1) (j+i+1) (by omega) (by omega) (by omega) a
  let u : G i (fun t => b (t+1)-c) := {
    v := fun j => e.v (j+1)-c
    lt := fun j hj => by have := e.lt (j+1) (by omega); have := hl j hj; omega
    tail := fun j hj => by
      by_cases l : j < n
      · have := hr (j-i) (by omega)
        rw [Nat.sub_add_cancel hj] at this
        omega
      rw [e.tail _ (by omega),Nat.zero_sub]
    ok := fun j k l a d t s => by
      have := hl k (by omega)
      have := e.ok (j+1) (k+1) (l+1) (by omega) (by omega) (by omega) (by omega)
      omega }
  let w : G (n-i) (fun _ => c) := {
    v := fun j => e.v (j+i+1)
    lt := hr
    tail := fun _ _ => e.tail _ (by omega)
    ok := fun j k l _ _ _ => e.ok _ _ _ (by omega) (by omega) (by omega) }
  refine ⟨⟨⟨c,e.lt 0 (by omega)⟩,⟨i,by omega⟩,u,w⟩,extG ?_⟩
  rintro (_|j) hj
  · simp [joinG,c]
  simp only [joinG,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,u,w]
  split
  · exact Nat.sub_add_cancel (hl j (by omega))
  · rw [Nat.sub_add_cancel (show i ≤ j by omega)]

private noncomputable def P (b : ℕ → ℕ) : ℤ⟦X⟧ := mk fun i => (Fintype.card (G i b) : ℤ)
private noncomputable def U (r : ℕ) := P fun _ => r
private noncomputable def S (k : ℕ) := P fun j => j+k+1

private lemma recP (b : ℕ → ℕ) (hb : Monotone b) :
    P b = 1 + X * ∑ c ∈ range (b 0), P (fun t => b (t+1)-c) * U c := by
  ext n
  cases n with
  | zero =>
    have h : Fintype.card (G 0 b) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨fun _ => 0,by simp,by simp,by simp⟩,fun _ => extG (by simp)⟩
    rw [P,coeff_mk,h,map_add,coeff_zero_X_mul,coeff_one]
    simp
  | succ n =>
    have h := Fintype.card_congr (Equiv.ofBijective _ (bijG (n:=n) hb)).symm
    simp only [Parts,Fintype.card_sigma,Fintype.card_prod] at h
    simp only [P,U,coeff_mk,h,map_add,coeff_succ_X_mul,coeff_one,map_sum]
    simp only [Nat.succ_ne_zero,↓reduceIte,zero_add,Nat.cast_sum,Nat.cast_mul]
    rw [sum_range]
    refine sum_congr rfl fun c _ => ?_
    rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range]
    simp

private noncomputable def geom : ℤ⟦X⟧⟦X⟧ := mk fun _ => 1

private lemma convP (F : ℕ → ℤ⟦X⟧) (r : ℕ) :
    coeff r ((mk F - C (F 0)) * mk U) =
      ∑ i ∈ range r, F (r-i) * U i := by
  rw [sub_mul,map_sub,coeff_C_mul,coeff_mk,mul_comm (mk F),coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp [mul_comm]

private lemma outerU : mk U = geom + C X * ((mk U - C (U 0)) * mk U) := by
  refine PowerSeries.ext fun r => ?_
  rw [map_add,coeff_C_mul,convP,geom,coeff_mk,coeff_mk]
  exact recP (fun _ => r) monotone_const

private lemma outerS : X * mk S = X * geom + C X * ((mk S - C (S 0)) * mk U) := by
  refine PowerSeries.ext fun r => ?_
  rw [map_add,coeff_C_mul,convP]
  cases r with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,geom,coeff_mk,coeff_mk,S,
      recP _ (fun i j h => by omega),Nat.zero_add,add_right_inj]
    apply congrArg (X * ·)
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.mp hc
    have e : (fun t => t+1+k+1-c) = (fun t => t+(k+1-c)+1) := by funext; omega
    rw [e]
    rfl

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_oeis_a106228.main := by
  intro A _ h n
  let W := PowerSeries.invOfUnit (1-X*A^2) 1
  have w : W*(1-X*A^2) = 1 := invOfUnit_mul _ _ (by simp)
  have a : A - 1 = X*A*W := by linear_combination W*h - (A-1)*w
  have q : W = A + X*(W-1)*W := by
    linear_combination (1-X*W)*w + (X*A*W-1)*a
  -- Evaluate the outer variable at XW. The coefficient ring remains ℤ⟦X⟧.
  let _ : UniformSpace ℤ := ⊥
  have hy : HasEval (X*W) :=
    PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp)
  let E := eval₂Hom (φ := RingHom.id (ℤ⟦X⟧)) continuous_id hy
  have ex : E X = X*W := by simp [E,coe_eval₂Hom]
  have ec (r : ℤ⟦X⟧) : E (C r) = r := by simp [E,coe_eval₂Hom]
  have eg : E geom = A := by
    have v := congrArg E (show (1-X)*geom = 1 by
      rw [sub_mul,one_mul]
      ext (_|i) <;> simp [geom,coeff_one])
    rw [map_mul,map_sub,map_one,ex] at v
    exact (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1-X*W)) by simp)).mul_left_cancel
      (by linear_combination v - a)
  have eu : E (mk U) = W := by
    have z : U 0 = 1 := by simpa [U] using recP (fun _ => 0) monotone_const
    have t := congrArg E outerU
    simp only [map_add,map_mul,map_sub,ec,eg,z] at t
    have i : IsUnit (1-X*(E (mk U)+W-1)) := isUnit_iff_constantCoeff.mpr (by simp)
    apply i.mul_left_cancel
    linear_combination t - q
  have s := congrArg E outerS
  simp only [map_add,map_mul,map_sub,ec,ex,eg,eu] at s
  have e : A = S 0 := by
    apply X_mul_cancel
    linear_combination -(1-X*A^2)*s - X*(A-S 0)*w
  rw [e,S,P,coeff_mk,Fintype.card_congr (asFin _ _)]
  congr 1
  exact Fintype.card_of_subtype _ (fun _ => by simp)
