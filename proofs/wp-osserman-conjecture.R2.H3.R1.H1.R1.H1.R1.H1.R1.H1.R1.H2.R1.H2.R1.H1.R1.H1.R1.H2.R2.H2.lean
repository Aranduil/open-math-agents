import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-
Ten symmetric anticommuting involutions P_s on a real space of dimension 32 = 21 + 10 + 1.
1. The 1024 ordered products of the P_s are orthogonal for the trace form, so they are a basis (parseval).
2. This gives the quadrilinear Fierz identity (fierz) with the volume element Om = P_0 ... P_9.
3. In geo the Fierz identity at (o, o, d, d), (X, X, o, d), (X, X, P_z1 o, d) gives
   P_z1 o = - k P_y Om o, and at (X', d, o, P_z1 o) it gives the vanishing for all X' in V_+(y).
4. Bw writes the given matrices A_s and vectors v_(a,s) as the block form of such P_s; gram gets the
   normal block from the trace condition.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2

open scoped BigOperators Matrix


namespace Cl
def bt (n : ℕ) (s : Fin 10) : Bool := n.testBit s.val
def cs (n : ℕ) (t s : Fin 10) : ℤ := if bt n s = true ∧ s ≠ t then -1 else 1
def sg (n : ℕ) (t : Fin 10) : ℤ := ((List.finRange 10).map (cs n t)).prod
def tau (n : ℕ) : List (Fin 10) → ℤ
  | [] => 1
  | s :: l => tau n l * (if bt n s = true then (l.map (cs n s)).prod else 1)
def sgP (n : ℕ) : ℤ := ((List.finRange 10).map (sg n)).prod
def kap (n : ℕ) : ℤ := ((List.finRange 10).map (sg n)).sum

theorem dec_inj : ∀ n : Fin 1024, n.val =
    ((List.finRange 10).map fun s => if sg n.val s * sgP n.val = -1 then 2 ^ s.val else 0).sum := by
  decide +kernel
theorem dec_pm : ∀ n : Fin 1024, ∀ t : Fin 10, sg n.val t * sg n.val t = 1 := by decide +kernel
theorem dec_tau : ∀ n : Fin 1024, tau n.val (List.finRange 10) = 1 ∨ tau n.val (List.finRange 10) = -1 := by
  decide +kernel
theorem dec_main : ∀ n : Fin 1024, tau n.val (List.finRange 10) = 1 →
    kap n.val * (1 - sgP n.val) =
      ((List.finRange 10).map fun s => (if n.val = 2 ^ s.val then (-16 : ℤ) else 0) +
        (if n.val = 1023 - 2 ^ s.val then 16 else 0)).sum := by
  decide +kernel
theorem dec_one : ∀ s t : Fin 10, sg (2 ^ s.val) t = if t = s then 1 else -1 := by decide +kernel
theorem dec_nine : ∀ s t : Fin 10, sg (1023 - 2 ^ s.val) t = if t = s then -1 else 1 := by decide +kernel
theorem dec_lt : ∀ s : Fin 10, 2 ^ s.val < 1024 ∧ 1023 - 2 ^ s.val < 1024 := by decide +kernel
theorem dec_om : ∀ t : Fin 10, ((List.finRange 10).map fun s => if s ≠ t then (-1 : ℤ) else 1).prod = -1 := by
  decide +kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def pr (P : Fin 10 → Matrix ι ι ℝ) (n : ℕ) (l : List (Fin 10)) : Matrix ι ι ℝ :=
  (l.map fun s => if bt n s = true then P s else 1).prod
noncomputable def om (P : Fin 10 → Matrix ι ι ℝ) (l : List (Fin 10)) : Matrix ι ι ℝ := (l.map P).prod
noncomputable def ip (U W : Matrix ι ι ℝ) : ℝ := (Uᵀ * W).trace

structure Sys (P : Fin 10 → Matrix ι ι ℝ) : Prop where
  symm : ∀ s, (P s)ᵀ = P s
  sq : ∀ s, P s * P s = 1
  anti : ∀ s t, s ≠ t → P s * P t = -(P t * P s)

variable {P : Fin 10 → Matrix ι ι ℝ}

theorem comm (h : Sys P) (n : ℕ) (t : Fin 10) (l : List (Fin 10)) :
    P t * pr P n l = (((l.map (cs n t)).prod : ℤ) : ℝ) • (pr P n l * P t) := by
  induction l with
  | nil => simp [pr]
  | cons s l ih =>
    have e : pr P n (s :: l) = (if bt n s = true then P s else 1) * pr P n l := by simp [pr]
    rw [e, List.map_cons, List.prod_cons]
    by_cases hb : bt n s = true
    · by_cases hs : s = t
      · subst hs
        simp only [hb, if_true, cs, ne_eq, not_true_eq_false, and_false, if_false, one_mul]
        rw [Matrix.mul_assoc (P s) (pr P n l), ih, Matrix.mul_smul]
      · simp only [hb, if_true, cs, ne_eq, hs, not_false_eq_true, and_self]
        rw [← Matrix.mul_assoc, h.anti t s (Ne.symm hs), Matrix.neg_mul, Matrix.mul_assoc, ih,
          Matrix.mul_smul, ← Matrix.mul_assoc]
        push_cast
        simp [neg_smul]
    · simp only [hb, cs, false_and, if_false, one_mul, Matrix.one_mul, Bool.false_eq_true]
      rw [ih]

theorem trn (h : Sys P) (n : ℕ) (l : List (Fin 10)) :
    (pr P n l)ᵀ = ((tau n l : ℤ) : ℝ) • pr P n l := by
  induction l with
  | nil => simp [pr, tau]
  | cons s l ih =>
    have e : pr P n (s :: l) = (if bt n s = true then P s else 1) * pr P n l := by simp [pr]
    rw [e, Matrix.transpose_mul, ih]
    by_cases hb : bt n s = true
    · simp only [hb, if_true, tau, h.symm]
      rw [comm h n s l, smul_smul, Matrix.smul_mul]
      have hc : ∀ l : List (Fin 10), ((l.map (cs n s)).prod : ℤ) * (l.map (cs n s)).prod = 1 := by
        intro l; induction l with
        | nil => simp
        | cons r l ih =>
          simp only [List.map_cons, List.prod_cons]
          have : cs n s r * cs n s r = 1 := by unfold cs; split_ifs <;> norm_num
          calc _ = (cs n s r * cs n s r) * ((l.map (cs n s)).prod * (l.map (cs n s)).prod) := by ring
            _ = 1 := by rw [this, ih, one_mul]
      have hc' : (((tau n l * (l.map (cs n s)).prod : ℤ) : ℝ) * (((l.map (cs n s)).prod : ℤ) : ℝ)) = (tau n l : ℝ) := by
        rw [← Int.cast_mul, mul_assoc, hc l, mul_one]
      rw [hc']
    · simp [hb, tau]

theorem nrm (h : Sys P) (n : ℕ) (l : List (Fin 10)) : (pr P n l)ᵀ * pr P n l = 1 := by
  induction l with
  | nil => simp [pr]
  | cons s l ih =>
    have e : pr P n (s :: l) = (if bt n s = true then P s else 1) * pr P n l := by simp [pr]
    have e2 : (if bt n s = true then P s else 1)ᵀ * (if bt n s = true then P s else 1) = 1 := by
      split_ifs
      · rw [h.symm, h.sq]
      · simp
    rw [e, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (pr P n l), e2, Matrix.one_mul, ih]

/-- conjugation signs -/
def Sgn (P : Fin 10 → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (θ : Fin 10 → ℤ) : Prop :=
  ∀ t, P t * Q * P t = ((θ t : ℤ) : ℝ) • Q

theorem sgn_pr (h : Sys P) (n : ℕ) : Sgn P (pr P n (List.finRange 10)) (sg n) := by
  intro t
  rw [comm h n t, Matrix.smul_mul, Matrix.mul_assoc, h.sq, Matrix.mul_one]; rfl

theorem ip_conj (h : Sys P) (t : Fin 10) (U W : Matrix ι ι ℝ) :
    ip (P t * U * P t) W = ip U (P t * W * P t) := by
  unfold ip
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h.symm]
  calc _ = (P t * (Uᵀ * P t * W)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᵀ * P t * W) * P t).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem ip_smull (c : ℝ) (U W : Matrix ι ι ℝ) : ip (c • U) W = c * ip U W := by
  simp [ip, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
theorem ip_smulr (c : ℝ) (U W : Matrix ι ι ℝ) : ip U (c • W) = c * ip U W := by
  simp [ip, Matrix.mul_smul, Matrix.trace_smul]
theorem ip_addr (U W V : Matrix ι ι ℝ) : ip U (W + V) = ip U W + ip U V := by
  simp [ip, Matrix.mul_add, Matrix.trace_add]
theorem ip_comm (U W : Matrix ι ι ℝ) : ip U W = ip W U := by
  unfold ip; rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
theorem ip_vec (U : Matrix ι ι ℝ) (a b : ι → ℝ) : ip U (Matrix.vecMulVec a b) = a ⬝ᵥ (U *ᵥ b) := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem orth (h : Sys P) {U W : Matrix ι ι ℝ} {θ φ : Fin 10 → ℤ} (hU : Sgn P U θ) (hW : Sgn P W φ)
    (t : Fin 10) : ((θ t : ℤ) : ℝ) * ip U W = ((φ t : ℤ) : ℝ) * ip U W := by
  have := ip_conj h t U W
  rwa [hU t, hW t, ip_smull, ip_smulr] at this

theorem sg_inj {n m : Fin 1024} (h : ∀ t, sg n.val t = sg m.val t) : n = m := by
  have h' : sg n.val = sg m.val := funext h
  apply Fin.ext
  refine (dec_inj n).trans (Eq.trans ?_ (dec_inj m).symm)
  unfold sgP
  rw [h']

theorem parseval (h : Sys P) (hc : Fintype.card ι = 32) (U W : Matrix ι ι ℝ) :
    32 * ip U W = ∑ n : Fin 1024, ip (pr P n (List.finRange 10)) U * ip (pr P n (List.finRange 10)) W := by
  set E : Fin 1024 → Matrix ι ι ℝ := fun n => pr P n (List.finRange 10)
  let F : Matrix (Fin 1024) (ι × ι) ℝ := fun n p => E n p.1 p.2
  have ips : ∀ U W : Matrix ι ι ℝ, ip U W = ∑ p : ι × ι, U p.1 p.2 * W p.1 p.2 := by
    intro U W
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [ip, Matrix.trace, Matrix.mul_apply]
  have hFF : F * ((1/32 : ℝ) • Fᵀ) = 1 := by
    ext n m
    have h1 : (F * ((1/32 : ℝ) • Fᵀ)) n m = 1/32 * ip (E n) (E m) := by
      rw [ips, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]; rfl
    rw [h1]
    by_cases hnm : n = m
    · subst hnm
      have : ip (E n) (E n) = 32 := by
        change ((E n)ᵀ * E n).trace = 32
        rw [nrm h n.val, Matrix.trace_one, hc]; norm_num
      rw [this, Matrix.one_apply_eq]; norm_num
    · have : ip (E n) (E m) = 0 := by
        by_contra hne
        apply hnm
        apply sg_inj
        intro t
        have := orth h (sgn_pr h n.val) (sgn_pr h m.val) t
        exact_mod_cast mul_right_cancel₀ hne this
      rw [this, Matrix.one_apply_ne hnm, mul_zero]
  have hcard : Fintype.card (Fin 1024) = Fintype.card (ι × ι) := by
    rw [Fintype.card_prod, hc, Fintype.card_fin]
  have hFF' : ((1/32 : ℝ) • Fᵀ) * F = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp hFF
  let u : ι × ι → ℝ := fun p => U p.1 p.2
  let w : ι × ι → ℝ := fun p => W p.1 p.2
  have h1 : ∑ n, ip (E n) U * ip (E n) W = (F *ᵥ u) ⬝ᵥ (F *ᵥ w) := by
    simp only [ips, dotProduct, Matrix.mulVec]; rfl
  have h2 : (F *ᵥ u) ⬝ᵥ (F *ᵥ w) = 32 * (u ⬝ᵥ w) := by
    have h3 : Fᵀ * F = (32 : ℝ) • 1 := by
      rw [← hFF', Matrix.smul_mul, smul_smul]; norm_num
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h3, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  rw [h1, h2, ips]; rfl

theorem single (h : Sys P) (hc : Fintype.card ι = 32) {Q : Matrix ι ι ℝ} (k : Fin 1024)
    (hQ : Sgn P Q (sg k.val)) (hQ1 : ip Q Q = 32) (X Z : Matrix ι ι ℝ) :
    ip Q X * ip Q Z = ip (pr P k (List.finRange 10)) X * ip (pr P k (List.finRange 10)) Z := by
  have h0 : ∀ n : Fin 1024, n ≠ k → ip (pr P n (List.finRange 10)) Q = 0 := by
    intro n hn
    by_contra hne
    apply hn; apply sg_inj; intro t
    exact_mod_cast mul_right_cancel₀ hne (orth h (sgn_pr h n.val) hQ t)
  have hp : ∀ W, 32 * ip Q W = ip (pr P k (List.finRange 10)) Q * ip (pr P k (List.finRange 10)) W := by
    intro W
    rw [parseval h hc Q W]
    exact Finset.sum_eq_single k (fun n _ hn => by rw [h0 n hn, zero_mul]) (by simp)
  have a := hp Q; have b := hp X; have c := hp Z
  rw [hQ1] at a
  set μ := ip (pr P k (List.finRange 10)) Q
  set x := ip (pr P k (List.finRange 10)) X
  set z := ip (pr P k (List.finRange 10)) Z
  have : 1024 * (ip Q X * ip Q Z) = 1024 * (x * z) := by
    calc _ = (32 * ip Q X) * (32 * ip Q Z) := by ring
      _ = (μ * μ) * (x * z) := by rw [b, c]; ring
      _ = _ := by rw [← a]; norm_num
  linarith

theorem om_conj (h : Sys P) {E : Matrix ι ι ℝ} {θ : Fin 10 → ℤ} (hE : Sgn P E θ) (l : List (Fin 10)) :
    (om P l)ᵀ * E * om P l = (((l.map θ).prod : ℤ) : ℝ) • E := by
  induction l with
  | nil => simp [om]
  | cons s l ih =>
    have e : om P (s :: l) = P s * om P l := by simp [om]
    rw [e, Matrix.transpose_mul, h.symm]
    calc _ = (om P l)ᵀ * (P s * E * P s) * om P l := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hE s, Matrix.mul_smul, Matrix.smul_mul, ih, smul_smul, List.map_cons, List.prod_cons]
        push_cast; ring_nf

theorem om_comm (h : Sys P) (t : Fin 10) (l : List (Fin 10)) :
    P t * om P l = ((((l.map fun s => if s ≠ t then (-1 : ℤ) else 1).prod) : ℤ) : ℝ) • (om P l * P t) := by
  induction l with
  | nil => simp [om]
  | cons s l ih =>
    have e : om P (s :: l) = P s * om P l := by simp [om]
    rw [e, List.map_cons, List.prod_cons]
    by_cases hs : s = t
    · subst hs
      rw [Matrix.mul_assoc (P s) (om P l), ih, Matrix.mul_smul]; simp
    · rw [← Matrix.mul_assoc, h.anti t s (Ne.symm hs), Matrix.neg_mul, Matrix.mul_assoc, ih,
          Matrix.mul_smul, ← Matrix.mul_assoc]
      simp [hs]
end Cl

namespace Cl
theorem dec_tau9 : tau 1023 (List.finRange 10) = -1 := by decide +kernel
theorem dec_bt : ∀ s : Fin 10, bt 1023 s = true := by decide +kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Fin 10 → Matrix ι ι ℝ}

noncomputable def Om (P : Fin 10 → Matrix ι ι ℝ) : Matrix ι ι ℝ := om P (List.finRange 10)

theorem Om_pr : Om P = pr P 1023 (List.finRange 10) := by
  have e : ∀ s : Fin 10, (if bt 1023 s = true then P s else 1) = P s := fun s => if_pos (dec_bt s)
  unfold Om om pr
  simp only [e]

theorem Om_T (h : Sys P) : (Om P)ᵀ = -Om P := by
  rw [Om_pr, trn h, dec_tau9]; simp
theorem Om_n (h : Sys P) : (Om P)ᵀ * Om P = 1 := by rw [Om_pr, nrm h]
theorem Om_sq (h : Sys P) : Om P * Om P = -1 := by
  have := Om_n h; rw [Om_T h, Matrix.neg_mul] at this
  rw [← this, neg_neg]
theorem Om_c (h : Sys P) (t : Fin 10) : P t * Om P = -(Om P * P t) := by
  unfold Om; rw [om_comm h t, dec_om]; simp

theorem sgn_one (h : Sys P) (s : Fin 10) : Sgn P (P s) (sg (2 ^ s.val)) := by
  intro t
  rw [dec_one s t]
  split_ifs with hts
  · subst hts; rw [h.sq]; simp
  · rw [h.anti t s hts, Matrix.neg_mul, Matrix.mul_assoc, h.sq]; simp

theorem sgn_nine (h : Sys P) (s : Fin 10) : Sgn P (P s * Om P) (sg (1023 - 2 ^ s.val)) := by
  intro t
  have e : P t * (P s * Om P) * P t = -(P t * P s * P t * Om P) := by
    have h1 : Om P * P t = -(P t * Om P) := by rw [Om_c h, neg_neg]
    calc _ = P t * P s * (Om P * P t) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
  rw [e, sgn_one h s t, dec_one s t, dec_nine s t]
  split_ifs <;> simp

theorem ip_vv (a b c d : ι → ℝ) :
    ip (Matrix.vecMulVec a b) (Matrix.vecMulVec c d) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  rw [ip_comm, ip_vec, dotProduct_comm a c]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lsum (f : Fin 10 → ℝ) : ((List.finRange 10).map f).sum = ∑ s, f s := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem key (h : Sys P) (hc : Fintype.card ι = 32) (X Z : Matrix ι ι ℝ) (hX : Xᵀ = X) :
    ∑ t, (ip (P t * Z * P t) X - ip (P t * Z * P t) (Om P * X * (Om P)ᵀ)) =
      ∑ s, (-(1/2 : ℝ) * (ip (P s) X * ip (P s) Z) + (1/2 : ℝ) * (ip (P s * Om P) X * ip (P s * Om P) Z)) := by
  set E : Fin 1024 → Matrix ι ι ℝ := fun n => pr P n (List.finRange 10) with hE
  have h1 : ∀ (n : Fin 1024) t, ip (E n) (P t * Z * P t) = (sg n.val t : ℝ) * ip (E n) Z := fun n t => by
    rw [← ip_conj h, sgn_pr h n.val t, ip_smull]
  have h2 : ∀ n : Fin 1024, ip (E n) (Om P * X * (Om P)ᵀ) = (sgP n.val : ℝ) * ip (E n) X := fun n => by
    have := om_conj h (sgn_pr h n.val) (List.finRange 10)
    change (Om P)ᵀ * E n * Om P = ((sgP n.val : ℤ) : ℝ) • E n at this
    rw [← ip_smull, ← this]
    unfold ip
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = (((E n)ᵀ * Om P * X) * (Om P)ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = ((Om P)ᵀ * ((E n)ᵀ * Om P * X)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have h3 : ∀ n : Fin 1024, tau n.val (List.finRange 10) = -1 → ip (E n) X = 0 := fun n hn => by
    have a : ip (E n)ᵀ X = ip (E n) X := by
      unfold ip
      rw [Matrix.transpose_transpose, ← Matrix.trace_transpose, Matrix.transpose_mul, hX, Matrix.trace_mul_comm]
    have b : (E n)ᵀ = _ := trn h n.val (List.finRange 10)
    rw [b, hn, ip_smull] at a
    push_cast at a; change -1 * ip (E n) X = ip (E n) X at a; linarith
  have hs1 : ∀ s : Fin 10, ip (P s) X * ip (P s) Z = ip (E ⟨2 ^ s.val, (dec_lt s).1⟩) X * ip (E ⟨2 ^ s.val, (dec_lt s).1⟩) Z :=
    fun s => single h hc ⟨2 ^ s.val, (dec_lt s).1⟩ (sgn_one h s)
      (by unfold ip; rw [h.symm, h.sq, Matrix.trace_one, hc]; norm_num) X Z
  have hs9 : ∀ s : Fin 10, ip (P s * Om P) X * ip (P s * Om P) Z =
      ip (E ⟨1023 - 2 ^ s.val, (dec_lt s).2⟩) X * ip (E ⟨1023 - 2 ^ s.val, (dec_lt s).2⟩) Z :=
    fun s => single h hc ⟨1023 - 2 ^ s.val, (dec_lt s).2⟩ (sgn_nine h s)
      (by unfold ip
          rw [Matrix.transpose_mul, h.symm, Matrix.mul_assoc, ← Matrix.mul_assoc (P s), h.sq, Matrix.one_mul,
            Om_n h, Matrix.trace_one, hc]; norm_num) X Z
  have hL : 32 * ∑ t, (ip (P t * Z * P t) X - ip (P t * Z * P t) (Om P * X * (Om P)ᵀ)) =
      ∑ n : Fin 1024, ((kap n.val * (1 - sgP n.val) : ℤ) : ℝ) * (ip (E n) X * ip (E n) Z) := by
    rw [Finset.mul_sum]
    have : ∀ t, 32 * (ip (P t * Z * P t) X - ip (P t * Z * P t) (Om P * X * (Om P)ᵀ)) =
        ∑ n : Fin 1024, (sg n.val t : ℝ) * ((1 - (sgP n.val : ℝ)) * (ip (E n) X * ip (E n) Z)) := fun t => by
      rw [mul_sub, parseval h hc, parseval h hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have a := h1 n t; have b := h2 n
      simp only [hE] at a b ⊢
      rw [a, b]; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul]
    have hk : ((kap n.val : ℤ) : ℝ) = ∑ t, (sg n.val t : ℝ) := by
      rw [← lsum]; unfold kap; push_cast [List.map_map]; rfl
    push_cast; rw [hk]; ring
  have hR : ∑ n : Fin 1024, ((kap n.val * (1 - sgP n.val) : ℤ) : ℝ) * (ip (E n) X * ip (E n) Z) =
      ∑ n : Fin 1024, ∑ s : Fin 10, ((if n.val = 2 ^ s.val then (-16 : ℝ) else 0) +
        (if n.val = 1023 - 2 ^ s.val then 16 else 0)) * (ip (E n) X * ip (E n) Z) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases dec_tau n with ht | ht
    · rw [dec_main n ht, ← Finset.sum_mul, ← lsum]
      congr 1
      push_cast [List.map_map]
      congr 1
      apply List.map_congr_left
      intro s _
      simp only [Function.comp]
      split_ifs <;> norm_num
    · rw [h3 n ht]; simp
  have hD : ∀ (k : ℕ) (hk : k < 1024) (c : ℝ) (f : Fin 1024 → ℝ),
      ∑ n : Fin 1024, (if n.val = k then c else 0) * f n = c * f ⟨k, hk⟩ := by
    intro k hk c f
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro n _ hn
      rw [if_neg (fun e => hn (Fin.ext e)), zero_mul]
    · simp
  rw [hR, Finset.sum_comm] at hL
  have hS : ∀ s : Fin 10, ∑ n : Fin 1024, ((if n.val = 2 ^ s.val then (-16 : ℝ) else 0) +
        (if n.val = 1023 - 2 ^ s.val then 16 else 0)) * (ip (E n) X * ip (E n) Z) =
      32 * (-(1/2 : ℝ) * (ip (P s) X * ip (P s) Z) + (1/2 : ℝ) * (ip (P s * Om P) X * ip (P s * Om P) Z)) := by
    intro s
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, hD _ (dec_lt s).1 (-16) (fun n => ip (E n) X * ip (E n) Z),
      hD _ (dec_lt s).2 16 (fun n => ip (E n) X * ip (E n) Z), hs1, hs9]
    ring
  simp_rw [hS] at hL
  rw [← Finset.mul_sum] at hL
  linarith

noncomputable def be (P : Fin 10 → Matrix ι ι ℝ) (s : Fin 10) (a b : ι → ℝ) : ℝ := (P s *ᵥ a) ⬝ᵥ b
noncomputable def bo (P : Fin 10 → Matrix ι ι ℝ) (s : Fin 10) (a b : ι → ℝ) : ℝ := (P s *ᵥ (Om P *ᵥ a)) ⬝ᵥ b

theorem mvT (M : Matrix ι ι ℝ) (a b : ι → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
theorem be_symm (h : Sys P) (s : Fin 10) (a b : ι → ℝ) : be P s a b = be P s b a := by
  unfold be; rw [mvT, h.symm, dotProduct_comm]
theorem PO_T (h : Sys P) (s : Fin 10) : (P s * Om P)ᵀ = P s * Om P := by
  rw [Matrix.transpose_mul, h.symm, Om_T h, Om_c h, Matrix.neg_mul]
theorem bo_symm (h : Sys P) (s : Fin 10) (a b : ι → ℝ) : bo P s a b = bo P s b a := by
  unfold bo; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mvT, PO_T h, dotProduct_comm]

theorem fierz (h : Sys P) (hc : Fintype.card ι = 32) (a b c d : ι → ℝ) :
    ∑ s, (be P s a d * be P s b c + be P s b d * be P s a c + be P s a b * be P s c d) =
    ∑ s, (bo P s a d * bo P s b c + bo P s b d * bo P s a c + bo P s a b * bo P s c d) := by
  have hk := key h hc (Matrix.vecMulVec a b + Matrix.vecMulVec b a) (Matrix.vecMulVec d c)
    (by rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm])
  have e1 : ∀ t, P t * Matrix.vecMulVec d c * P t = Matrix.vecMulVec (P t *ᵥ d) (P t *ᵥ c) := fun t => by
    have e0 : c ᵥ* P t = P t *ᵥ c := by rw [← Matrix.mulVec_transpose, h.symm]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, e0]
  have e2 : Om P * (Matrix.vecMulVec a b + Matrix.vecMulVec b a) * (Om P)ᵀ =
      Matrix.vecMulVec (Om P *ᵥ a) (Om P *ᵥ b) + Matrix.vecMulVec (Om P *ᵥ b) (Om P *ᵥ a) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.vecMul_transpose]
  have e3 : ∀ t (u w : ι → ℝ), (P t *ᵥ u) ⬝ᵥ (Om P *ᵥ w) = bo P t w u := fun t u w => by
    unfold bo; rw [mvT, h.symm, dotProduct_comm]
  have e4 : ∀ t (u w : ι → ℝ), u ⬝ᵥ ((P t * Om P) *ᵥ w) = bo P t w u := fun t u w => by
    unfold bo; rw [dotProduct_comm, Matrix.mulVec_mulVec]
  have e5 : ∀ t (u w : ι → ℝ), u ⬝ᵥ (P t *ᵥ w) = be P t w u := fun t u w => by
    unfold be; rw [dotProduct_comm]
  have e6 : ∀ t (u w : ι → ℝ), (P t *ᵥ u) ⬝ᵥ w = be P t u w := fun t u w => rfl
  simp only [e1, e2, ip_addr, ip_vv] at hk
  simp only [ip_vec, e3, e4, e5, e6] at hk
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hk ⊢
  rw [← hk]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [be_symm h s d a, be_symm h s c b, be_symm h s d b, be_symm h s c a, be_symm h s b a,
    bo_symm h s b a]
  ring
end Cl

namespace Cl
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Fin 10 → Matrix ι ι ℝ}

noncomputable def S (P : Fin 10 → Matrix ι ι ℝ) (w : Fin 10 → ℝ) : Matrix ι ι ℝ := ∑ s, w s • P s

theorem S_T (h : Sys P) (w : Fin 10 → ℝ) : (S P w)ᵀ = S P w := by
  unfold S; rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, h.symm]

theorem S_be (w : Fin 10 → ℝ) (a b : ι → ℝ) : (S P w *ᵥ a) ⬝ᵥ b = ∑ s, w s * be P s a b := by
  unfold S be
  rw [Matrix.sum_mulVec, sum_dotProduct]
  exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]

theorem PS (h : Sys P) (t : Fin 10) (w : Fin 10 → ℝ) (u : ι → ℝ) :
    P t *ᵥ (S P w *ᵥ u) = (2 * w t) • u - S P w *ᵥ (P t *ᵥ u) := by
  have e : P t * S P w + S P w * P t = (2 * w t) • (1 : Matrix ι ι ℝ) := by
    unfold S
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib, Finset.sum_eq_single t]
    · rw [Matrix.mul_smul, Matrix.smul_mul, h.sq, ← add_smul]; ring_nf
    · intro s _ hs
      rw [Matrix.mul_smul, Matrix.smul_mul, h.anti t s (Ne.symm hs), smul_neg, neg_add_cancel]
    · simp
  have := congrArg (fun M => M *ᵥ u) e
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
  rw [← this, add_sub_cancel_right]

theorem SS (h : Sys P) (a w : Fin 10 → ℝ) (u : ι → ℝ) :
    S P a *ᵥ (S P w *ᵥ u) = (2 * (a ⬝ᵥ w)) • u - S P w *ᵥ (S P a *ᵥ u) := by
  have e1 : ∀ v : ι → ℝ, S P a *ᵥ v = ∑ s, a s • (P s *ᵥ v) := fun v => by
    unfold S; rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec]
  rw [e1, e1 u, Matrix.mulVec_sum, ← sub_eq_zero]
  simp_rw [PS h, smul_sub, Matrix.mulVec_smul]
  rw [Finset.sum_sub_distrib]
  have : ∑ s, a s • (2 * w s) • u = (2 * (a ⬝ᵥ w)) • u := by
    simp_rw [smul_smul]
    rw [← Finset.sum_smul]; congr 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, sub_self]

theorem SO (h : Sys P) (w : Fin 10 → ℝ) (u : ι → ℝ) :
    S P w *ᵥ (Om P *ᵥ u) = -(Om P *ᵥ (S P w *ᵥ u)) := by
  have e : S P w * Om P = -(Om P * S P w) := by
    unfold S
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mul, Om_c h, Matrix.mul_smul, smul_neg]
  rw [Matrix.mulVec_mulVec, e, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

theorem Om_dot (h : Sys P) (a b : ι → ℝ) : (Om P *ᵥ a) ⬝ᵥ b = -(a ⬝ᵥ (Om P *ᵥ b)) := by
  rw [mvT, Om_T h, Matrix.neg_mulVec, dotProduct_neg]
theorem Om_Om (h : Sys P) (a : ι → ℝ) : Om P *ᵥ (Om P *ᵥ a) = -a := by
  rw [Matrix.mulVec_mulVec, Om_sq h, Matrix.neg_mulVec, Matrix.one_mulVec]
theorem S_dot (h : Sys P) (w : Fin 10 → ℝ) (a b : ι → ℝ) : (S P w *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (S P w *ᵥ b) := by
  rw [mvT, S_T h]
theorem P_dot (h : Sys P) (t : Fin 10) (a b : ι → ℝ) : (P t *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (P t *ᵥ b) := by
  rw [mvT, h.symm]
theorem PO (h : Sys P) (t : Fin 10) (u : ι → ℝ) :
    P t *ᵥ (Om P *ᵥ u) = -(Om P *ᵥ (P t *ᵥ u)) := by
  rw [Matrix.mulVec_mulVec, Om_c h, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

theorem bo0 (h : Sys P) (hc : Fintype.card ι = 32) (o : ι → ℝ) (ho : ∀ s, be P s o o = 0) (s : Fin 10) :
    bo P s o o = 0 := by
  have f := fierz h hc o o o o
  simp only [ho, mul_zero, add_zero, Finset.sum_const_zero] at f
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
    nlinarith [mul_self_nonneg (bo P s o o)])).1 f.symm s (Finset.mem_univ s)
  nlinarith [mul_self_nonneg (bo P s o o)]

theorem K (h : Sys P) (hc : Fintype.card ι = 32) (o : ι → ℝ) (ho : ∀ s, be P s o o = 0) (d : ι → ℝ)
    (hd : ∀ s, be P s o d = 0) (s : Fin 10) : bo P s o d = 0 := by
  have f := fierz h hc o o d d
  simp only [hd, ho, bo0 h hc o ho, zero_mul, mul_zero, add_zero, Finset.sum_const_zero] at f
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
    nlinarith [mul_self_nonneg (bo P s o d)])).1 f.symm s (Finset.mem_univ s)
  nlinarith [mul_self_nonneg (bo P s o d)]

theorem dot_ext {a b : ι → ℝ} (h : ∀ d, a ⬝ᵥ d = b ⬝ᵥ d) : a = b := by
  have h1 := h (a - b)
  rw [← sub_eq_zero, ← sub_dotProduct] at h1
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1)

theorem geo (h : Sys P) (hc : Fintype.card ι = 32) (o X X' : ι → ℝ) (y z : Fin 10 → ℝ)
    (hy : y ⬝ᵥ y = 1) (hyz : y ⬝ᵥ z = 0) (ho1 : o ⬝ᵥ o = 1) (ho : ∀ s, be P s o o = 0)
    (hX1 : X ⬝ᵥ X = 1) (hXo : X ⬝ᵥ o = 0) (hyX : S P y *ᵥ X = X) (hoX : ∀ s, be P s o X = 0)
    (hzX : ∀ s, be P s o (S P z *ᵥ X) = 0) (hoX' : ∀ s, be P s o X' = 0) (a : Fin 10)
    (hd : ∀ s, be P s o (S P y *ᵥ (P a *ᵥ o)) = 0) :
    (S P z *ᵥ X') ⬝ᵥ (S P y *ᵥ (P a *ᵥ o)) = 0 := by
  have Syy : ∀ u, S P y *ᵥ (S P y *ᵥ u) = u := fun u => by
    have := SS h y y u; rw [hy] at this
    have h2 : (2 : ℝ) • (S P y *ᵥ (S P y *ᵥ u)) = (2 : ℝ) • u := by
      rw [two_smul]; nth_rewrite 1 [this]; simp
    exact smul_right_injective _ (two_ne_zero) h2
  have hWoX : (Om P *ᵥ o) ⬝ᵥ X = 0 := by
    rw [← hyX, ← S_dot h, S_be]
    exact Finset.sum_eq_zero fun s _ => by
      have := K h hc o ho X hoX s
      unfold bo at this; unfold be; rw [this, mul_zero]
  have hp : ∀ s, be P s X X = y s := fun s => by
    have e1 : be P s X X = 2 * y s - be P s X X := by
      nth_rewrite 1 [be]
      nth_rewrite 1 [← hyX]
      rw [PS h, sub_dotProduct, smul_dotProduct, hX1, S_dot h, hyX]; simp [be]
    linarith
  set c : Fin 10 → ℝ := fun s => bo P s X X with hcdef
  have hbXo : ∀ s, be P s X o = 0 := fun s => by rw [be_symm h, hoX]
  have hb'Xo : ∀ s, bo P s X o = 0 := fun s => by rw [bo_symm h]; exact K h hc o ho X hoX s
  have hbS : ∀ (w : Fin 10 → ℝ) (u d : ι → ℝ), (S P w *ᵥ (Om P *ᵥ u)) ⬝ᵥ d = ∑ s, w s * bo P s u d :=
    fun w u d => S_be w _ d
  have hc1 : S P y *ᵥ o = S P c *ᵥ (Om P *ᵥ o) := by
    apply dot_ext; intro d
    have f := fierz h hc X X o d
    simp only [hbXo, hb'Xo, mul_zero, zero_add, hp] at f
    rw [S_be, hbS, f]
  set r := S P z *ᵥ o with hr
  have hXr : ∀ s, be P s X r = 0 := fun s => by
    have e : be P s X r = X ⬝ᵥ (P s *ᵥ (S P z *ᵥ o)) := by unfold be; rw [P_dot h]
    rw [e, PS h, dotProduct_sub, dotProduct_smul, hXo, ← S_dot h, dotProduct_comm (S P z *ᵥ X)]
    have := hzX s; unfold be at this; rw [this]; simp
  have hXr' : ∀ s, bo P s X r = 0 := fun s => by
    have e : bo P s X r = (Om P *ᵥ X) ⬝ᵥ (P s *ᵥ (S P z *ᵥ o)) := by unfold bo; rw [P_dot h]
    rw [e, PS h, dotProduct_sub, dotProduct_smul, Om_dot h X o, dotProduct_comm X, hWoX, ← S_dot h, SO h,
      neg_dotProduct, Om_dot h]
    have k := K h hc o ho _ hzX s
    unfold bo at k
    rw [PO h, neg_dotProduct, dotProduct_comm] at k
    rw [neg_eq_zero.1 k]; simp
  have hc3 : S P y *ᵥ r = S P c *ᵥ (Om P *ᵥ r) := by
    apply dot_ext; intro d
    have f := fierz h hc X X r d
    simp only [hXr, hXr', mul_zero, zero_add, hp] at f
    rw [S_be, hbS, f]
  set κ := c ⬝ᵥ z
  have hSr : S P y *ᵥ r = -(κ • (Om P *ᵥ o)) := by
    have e1 : S P c *ᵥ (Om P *ᵥ r) = -((2 * κ) • (Om P *ᵥ o)) + S P z *ᵥ (S P y *ᵥ o) := by
      have : Om P *ᵥ r = -(S P z *ᵥ (Om P *ᵥ o)) := by rw [SO h, neg_neg]
      rw [this, Matrix.mulVec_neg, SS h, ← hc1]; abel
    have e2 : S P z *ᵥ (S P y *ᵥ o) = -(S P y *ᵥ r) := by
      rw [SS h, dotProduct_comm, hyz]; simp [hr]
    rw [e1, e2] at hc3
    have h2 : (2 : ℝ) • (S P y *ᵥ r) = (2 : ℝ) • (-(κ • (Om P *ᵥ o))) := by
      rw [two_smul]; nth_rewrite 1 [hc3]
      rw [neg_add_cancel_right, smul_neg, smul_smul]
    exact smul_right_injective _ (two_ne_zero) h2
  have hr2 : r = -(κ • (S P y *ᵥ (Om P *ᵥ o))) := by
    rw [← Syy r, hSr, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hinn : ∀ s (u : ι → ℝ), (P s *ᵥ u) ⬝ᵥ (S P y *ᵥ u) = y s * (u ⬝ᵥ u) := fun s u => by
    have e1 : (P s *ᵥ u) ⬝ᵥ (S P y *ᵥ u) = 2 * y s * (u ⬝ᵥ u) - (P s *ᵥ u) ⬝ᵥ (S P y *ᵥ u) := by
      nth_rewrite 1 [P_dot h]
      rw [PS h, dotProduct_sub, dotProduct_smul, ← S_dot h, dotProduct_comm (S P y *ᵥ u), smul_eq_mul]
    linarith
  have hinz : ∀ s, be P s o r = z s := fun s => by
    have e1 : (P s *ᵥ o) ⬝ᵥ (S P z *ᵥ o) = 2 * z s * (o ⬝ᵥ o) - (P s *ᵥ o) ⬝ᵥ (S P z *ᵥ o) := by
      nth_rewrite 1 [P_dot h]
      rw [PS h, dotProduct_sub, dotProduct_smul, ← S_dot h, dotProduct_comm (S P z *ᵥ o), smul_eq_mul]
    unfold be; rw [ho1] at e1; linarith
  have hWW : (Om P *ᵥ o) ⬝ᵥ (Om P *ᵥ o) = 1 := by
    rw [Om_dot h, Om_Om h, dotProduct_neg, neg_neg, ho1]
  have hinz' : ∀ s, bo P s o r = -κ * y s := fun s => by
    unfold bo
    rw [hr2, dotProduct_neg, dotProduct_smul, hinn, hWW, smul_eq_mul]; ring
  set d := S P y *ᵥ (P a *ᵥ o) with hddef
  have hdo : ∀ s, be P s d o = 0 := fun s => by rw [be_symm h, hd]
  have hdo' : ∀ s, bo P s d o = 0 := fun s => by rw [bo_symm h]; exact K h hc o ho d hd s
  have hXo' : ∀ s, be P s X' o = 0 := fun s => by rw [be_symm h, hoX']
  have hXo'' : ∀ s, bo P s X' o = 0 := fun s => by rw [bo_symm h]; exact K h hc o ho X' hoX' s
  have f := fierz h hc X' d o r
  simp only [hdo, hdo', hXo', hXo'', mul_zero, zero_add, hinz, hinz'] at f
  have f1 : (S P z *ᵥ X') ⬝ᵥ d = -κ * ((S P y *ᵥ (Om P *ᵥ X')) ⬝ᵥ d) := by
    rw [S_be, hbS, Finset.mul_sum]
    calc _ = ∑ s, be P s X' d * z s := Finset.sum_congr rfl fun s _ => by ring
      _ = _ := f
      _ = _ := Finset.sum_congr rfl fun s _ => by ring
  have f2 : (S P y *ᵥ (Om P *ᵥ X')) ⬝ᵥ d = 0 := by
    rw [S_dot h, hddef, Syy, Om_dot h]
    have k := K h hc o ho X' hoX' a
    unfold bo at k
    rw [PO h, neg_dotProduct, dotProduct_comm] at k
    rw [neg_eq_zero.1 k, neg_zero]
  rw [f1, f2, mul_zero]
end Cl

namespace Cl
abbrev I32 := Fin 21 ⊕ (Fin 10 ⊕ Unit)

noncomputable def Bw (M : Matrix (Fin 21) (Fin 21) ℝ) (U : Matrix (Fin 21) (Fin 10) ℝ) (w : Fin 10 → ℝ) :
    Matrix I32 I32 ℝ := fun i j => match i, j with
  | .inl i, .inl j => M i j
  | .inl i, .inr (.inl a) => U i a
  | .inr (.inl a), .inl i => U i a
  | .inr (.inl a), .inr (.inr _) => w a
  | .inr (.inr _), .inr (.inl a) => w a
  | _, _ => 0

theorem Bw_sq {M : Matrix (Fin 21) (Fin 21) ℝ} {U : Matrix (Fin 21) (Fin 10) ℝ} {w : Fin 10 → ℝ} {c : ℝ}
    (hMT : Mᵀ = M) (h1 : M * M + U * Uᵀ = c • 1) (h2 : M * U = 0) (h3 : U *ᵥ w = 0)
    (h4 : Uᵀ * U + Matrix.vecMulVec w w = c • 1) (h5 : ∑ a, w a * w a = c) :
    Bw M U w * Bw M U w = c • 1 := by
  have h2' : ∀ i a, ∑ k, M i k * U k a = 0 := fun i a => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h2 i) a
  have hs : ∀ i j, M i j = M j i := fun i j => congrFun (congrFun hMT.symm i) j
  have h3' : ∀ i, ∑ a, U i a * w a = 0 := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun h3 i
  have h1' : ∀ i j, ∑ k, M i k * M k j + ∑ a, U i a * U j a = c * (1 : Matrix (Fin 21) (Fin 21) ℝ) i j := fun i j => by
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      using congrFun (congrFun h1 i) j
  have h4' : ∀ a b, ∑ k, U k a * U k b + w a * w b = c * (1 : Matrix (Fin 10) (Fin 10) ℝ) a b := fun a b => by
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply] using congrFun (congrFun h4 a) b
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with i | a | u <;> rcases j with j | b | u'
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero]
    rw [h1' i j]; simp [Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_mul, Finset.sum_const_zero]
    rw [h2' i b]; simp [Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    rw [h3' i]; simp [Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_mul, Finset.sum_const_zero]
    have : ∑ k, U k a * M k j = 0 := by
      rw [← h2' j a]; exact Finset.sum_congr rfl fun k _ => by rw [hs k j, mul_comm]
    rw [this]; simp [Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    rw [h4' a b]; simp [Matrix.one_apply]
  · simp [Bw, Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    have : ∑ a, w a * U j a = 0 := by
      rw [← h3' j]; exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [this]; simp [Matrix.one_apply]
  · simp [Bw, Matrix.one_apply]
  · simp only [Bw, Finset.univ_unique, Finset.sum_singleton, mul_zero, add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    rw [h5]; simp [Matrix.one_apply]

/-- the normal block, from the trace count 10 - 1 - (21 - 12) = 0 -/
theorem gram {M : Matrix (Fin 21) (Fin 21) ℝ} {U : Matrix (Fin 21) (Fin 10) ℝ} {w : Fin 10 → ℝ} {c : ℝ}
    (h1 : M * M + U * Uᵀ = c • 1) (h2 : M * U = 0) (h3 : U *ᵥ w = 0) (h5 : ∑ a, w a * w a = c)
    (ht : (M * M).trace = 12 * c) : Uᵀ * U + Matrix.vecMulVec w w = c • 1 := by
  set Z := Uᵀ * U with hZ
  set W := Matrix.vecMulVec w w with hW
  have hUU : U * Uᵀ = c • 1 - M * M := by rw [← h1]; abel
  have hZZ : Z * Z = c • Z := by
    calc Z * Z = Uᵀ * (U * Uᵀ) * U := by simp only [hZ, Matrix.mul_assoc]
      _ = c • Z - Uᵀ * (M * (M * U)) := by
        rw [hUU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [h2]; simp
  have hZW : Z * W = 0 := by
    rw [hZ, hW, Matrix.mul_assoc, Matrix.mul_vecMulVec, h3]; ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hZT : Zᵀ = Z := by rw [hZ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hWT : Wᵀ = W := by rw [hW, Matrix.transpose_vecMulVec]
  have hWZ : W * Z = 0 := by
    have := congrArg Matrix.transpose hZW
    rwa [Matrix.transpose_mul, hZT, hWT, Matrix.transpose_zero] at this
  have hWW : W * W = c • W := by
    ext i j
    simp only [hW, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, ← h5, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  set D := c • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Z - W with hD
  have hDD : D * D = c • D := by
    simp only [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hZZ, hZW, hWZ, hWW, smul_sub]
    abel
  have hDT : Dᵀ = D := by simp [hD, hZT, hWT]
  have tZ : Z.trace = 9 * c := by
    rw [hZ, Matrix.trace_mul_comm, hUU, Matrix.trace_sub, ht, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]; push_cast; ring
  have tW : W.trace = c := by rw [← h5]; simp [hW, Matrix.trace, Matrix.vecMulVec_apply]
  have tD : D.trace = 0 := by
    rw [hD, Matrix.trace_sub, Matrix.trace_sub, tZ, tW, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]; push_cast; ring
  have hzero : D = 0 := by
    have h0 : ∑ i, ∑ j, D i j * D i j = 0 := by
      have : (D * D).trace = ∑ i, ∑ j, D i j * D i j := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [show D j i = D i j from congrFun (congrFun hDT i) j]
      rw [← this, hDD, Matrix.trace_smul, tD, smul_zero]
    ext i j
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (D i j))).1 h0 i
      (Finset.mem_univ i)
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (D i j))).1 a j (Finset.mem_univ j)
    exact mul_self_eq_zero.1 b
  have : c • (1 : Matrix (Fin 10) (Fin 10) ℝ) - (Z + W) = 0 := by rw [← hzero, hD]; abel
  exact (sub_eq_zero.1 this).symm

section Data
variable (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ)

noncomputable def Mw (w : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ := ∑ s, w s • A s
noncomputable def Uw (w : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 10) ℝ := fun i a => (∑ s, w s • v a s) i
noncomputable def Pq (s : Fin 10) : Matrix I32 I32 ℝ := Bw (A s) (fun i a => v a s i) (Pi.single s 1)

theorem S_Pq (w : Fin 10 → ℝ) : S (Pq A v) w = Bw (Mw A w) (Uw v w) w := by
  ext i j
  simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with i | a | u <;> rcases j with j | b | u' <;>
    simp [Pq, Bw, Mw, Uw, Matrix.sum_apply, Finset.sum_apply, Pi.single_apply]

theorem Pq_sq (hAT : ∀ s, (A s)ᵀ = A s)
    (ht : ∀ w, (Mw A w * Mw A w).trace = 12 * ∑ s, w s * w s)
    (hAv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0) (hsk : ∀ a s, v a s = -v s a)
    (hcl : ∀ w : Fin 10 → ℝ, Mw A w * Mw A w + ∑ a, Matrix.vecMulVec (∑ s, w s • v a s) (∑ s, w s • v a s) =
      (∑ s, w s * w s) • (1 : Matrix (Fin 21) (Fin 21) ℝ)) (w : Fin 10 → ℝ) :
    S (Pq A v) w * S (Pq A v) w = (∑ s, w s * w s) • 1 := by
  have h1 : Mw A w * Mw A w + Uw v w * (Uw v w)ᵀ = (∑ s, w s * w s) • 1 := by
    have e : Uw v w * (Uw v w)ᵀ = ∑ a, Matrix.vecMulVec (∑ s, w s • v a s) (∑ s, w s • v a s) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Uw]
    rw [e, hcl w]
  have h2 : Mw A w * Uw v w = 0 := by
    ext i a
    have e : (Mw A w * Uw v w) i a = (Mw A w *ᵥ (∑ s, w s • v a s)) i := rfl
    have e2 : Mw A w *ᵥ (∑ s, w s • v a s) = ∑ s, ∑ t, (w s * w t) • (A s *ᵥ v a t) := by
      unfold Mw
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    have e3 : (2 : ℝ) • (Mw A w *ᵥ (∑ s, w s • v a s)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [e2]
      rw [Finset.sum_comm, e2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [mul_comm (w t) (w s), ← smul_add, hAv, smul_zero]
    have e4 := (smul_eq_zero.1 e3).resolve_left two_ne_zero
    rw [e, e4]; rfl
  have h3 : Uw v w *ᵥ w = 0 := by
    ext i
    have e : (Uw v w *ᵥ w) i = ∑ a, ∑ s, w a * w s * v a s i := by
      simp only [Matrix.mulVec, dotProduct, Uw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ a, ∑ s, w a * w s * v a s i = -∑ a, ∑ s, w a * w s * v a s i := by
      nth_rewrite 1 [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hsk s a]; simp only [Pi.neg_apply]; ring
    rw [e]; simp only [Pi.zero_apply]; linarith
  have hMT : (Mw A w)ᵀ = Mw A w := by
    unfold Mw; rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hAT]
  rw [S_Pq]
  exact Bw_sq hMT h1 h2 h3 (gram h1 h2 h3 rfl (ht w)) rfl

theorem Pq_sys (hAT : ∀ s, (A s)ᵀ = A s)
    (hq : ∀ w : Fin 10 → ℝ, S (Pq A v) w * S (Pq A v) w = (∑ s, w s * w s) • 1) : Sys (Pq A v) := by
  have hS : ∀ s, S (Pq A v) (Pi.single s 1) = Pq A v s := fun s => by
    unfold S
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp)]; simp
  have hsq : ∀ s, Pq A v s * Pq A v s = 1 := fun s => by
    have := hq (Pi.single s 1)
    rw [hS] at this
    rw [this]; simp [Pi.single_apply]
  refine ⟨fun s => ?_, hsq, fun s t hst => ?_⟩
  · ext i j
    have hs := fun i j => congrFun (congrFun (hAT s) i) j
    rcases i with i | a | u <;> rcases j with j | b | u' <;> simp only [Matrix.transpose_apply, Pq, Bw]
    exact hs i j
  · have h1 := hq (Pi.single s 1 + Pi.single t 1)
    have h2 : S (Pq A v) (Pi.single s 1 + Pi.single t 1) = Pq A v s + Pq A v t := by
      rw [← hS s, ← hS t]; unfold S
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, add_smul]
    have h3 : ∑ r, (Pi.single s (1:ℝ) + Pi.single t 1 : Fin 10 → ℝ) r * (Pi.single s (1:ℝ) + Pi.single t 1 : Fin 10 → ℝ) r = 2 := by
      simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      simp [Pi.single_apply, hst, Ne.symm hst]; norm_num
    rw [h2, h3, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq, hsq] at h1
    have h4 : Pq A v s * Pq A v t + Pq A v t * Pq A v s = 0 := by
      have : (2 : ℝ) • (1 : Matrix I32 I32 ℝ) = 1 + 1 := two_smul _ _
      rw [this] at h1
      have h5 : Pq A v s * Pq A v t + Pq A v t * Pq A v s =
        (1 + Pq A v s * Pq A v t + (Pq A v t * Pq A v s + 1)) - (1 + 1) := by abel
      rw [h5, h1, sub_self]
    exact eq_neg_of_add_eq_zero_left h4

def emb (x : Fin 21 → ℝ) : I32 → ℝ := Sum.elim x (fun _ => 0)
def oo : I32 → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

theorem dot32 (f g : I32 → ℝ) : f ⬝ᵥ g = (∑ i, f (.inl i) * g (.inl i)) +
    ((∑ a, f (.inr (.inl a)) * g (.inr (.inl a))) + f (.inr (.inr ())) * g (.inr (.inr ()))) := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem S_emb (w : Fin 10 → ℝ) (x : Fin 21 → ℝ) : S (Pq A v) w *ᵥ emb x =
    Sum.elim (Mw A w *ᵥ x) (Sum.elim (fun a => ∑ i, Uw v w i a * x i) (fun _ => 0)) := by
  rw [S_Pq]; ext i
  rw [Matrix.mulVec, dot32]
  rcases i with i | a | u <;> simp [Bw, emb, Matrix.mulVec, dotProduct]

theorem P_oo (s : Fin 10) : Pq A v s *ᵥ oo =
    Sum.elim (fun _ => 0) (Sum.elim (fun a => Pi.single s (1 : ℝ) a) (fun _ => 0)) := by
  ext i
  rw [Matrix.mulVec, dot32]
  rcases i with i | a | u <;> simp [Pq, Bw, oo]

theorem S_oo (w : Fin 10 → ℝ) (a : Fin 10) : S (Pq A v) w *ᵥ (Pq A v a *ᵥ oo) =
    Sum.elim (fun i => Uw v w i a) (Sum.elim (fun _ => 0) (fun _ => w a)) := by
  rw [S_Pq, P_oo]; ext i
  rw [Matrix.mulVec, dot32]
  rcases i with i | b | u <;> simp [Bw, Pi.single_apply]
end Data
end Cl

theorem Cl.final_block (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ)
    (y z1 : Fin 10 → ℝ) (xp : Fin 21 → ℝ)
    (hAT : ∀ s, (A s)ᵀ = A s)
    (ht : ∀ w, (Mw A w * Mw A w).trace = 12 * ∑ s, w s * w s)
    (hAv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0) (hsk : ∀ a s, v a s = -v s a)
    (hcl : ∀ w : Fin 10 → ℝ, Mw A w * Mw A w + ∑ a, Matrix.vecMulVec (∑ s, w s • v a s) (∑ s, w s • v a s) =
      (∑ s, w s * w s) • (1 : Matrix (Fin 21) (Fin 21) ℝ))
    (hy : ∑ s, y s * y s = 1) (hyz : ∑ s, y s * z1 s = 0) (hx1 : ∑ i, xp i * xp i = 1)
    (hxp : ((1/2 : ℝ) • (Mw A y * Mw A y + Mw A y)) *ᵥ xp = xp)
    (hC : (1 - Mw A y * Mw A y) *ᵥ (Mw A z1 *ᵥ xp) = 0) :
    (1 - Mw A y * Mw A y) * Mw A z1 * ((1/2 : ℝ) • (Mw A y * Mw A y + Mw A y)) = 0 := by
  have hq := Pq_sq A v hAT ht hAv hsk hcl
  have h : Sys (Pq A v) := Pq_sys A v hAT hq
  have hc : Fintype.card I32 = 32 := by simp [I32]
  set M := Mw A y with hM
  set U := Uw v y with hU
  -- block identities at y, read from the square of the 32 x 32 matrix
  have hUU : 1 - M * M = U * Uᵀ := by
    have := hcl y; rw [hy, one_smul] at this
    rw [← this, ← hM, add_sub_cancel_left]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, hU, Uw]
  have hMU : M * U = 0 := by
    have e := hq y
    rw [hy, one_smul, S_Pq] at e
    ext i a
    have e1 := congrFun (congrFun e (.inl i)) (.inr (.inl a))
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at e1
    simp [Bw] at e1
    rw [Matrix.mul_apply]; exact e1
  have hMT : Mᵀ = M := by
    rw [hM]; unfold Mw; rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hAT]
  have hM3 : M * (M * M) = M := by
    have e : M * M = 1 - U * Uᵀ := by rw [← hUU]; abel
    rw [e]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMU, Matrix.zero_mul, sub_zero]
  set Pp := (1/2 : ℝ) • (M * M + M) with hPp
  have hMPp : M * Pp = Pp := by
    rw [hPp, Matrix.mul_smul, Matrix.mul_add, hM3, add_comm]
  have hMx : ∀ x, Pp *ᵥ x = x → M *ᵥ x = x := fun x hx => by
    calc M *ᵥ x = M *ᵥ (Pp *ᵥ x) := by rw [hx]
      _ = x := by rw [Matrix.mulVec_mulVec, hMPp, hx]
  have hUx : ∀ x, M *ᵥ x = x → ∀ a, ∑ i, U i a * x i = 0 := fun x hx a => by
    have e : Uᵀ * M = 0 := by
      have := congrArg Matrix.transpose hMU
      rwa [Matrix.transpose_mul, hMT, Matrix.transpose_zero] at this
    have : Uᵀ *ᵥ x = 0 := by rw [← hx, Matrix.mulVec_mulVec, e, Matrix.zero_mulVec]
    exact congrFun this a
  have hSy : ∀ x, M *ᵥ x = x → S (Pq A v) y *ᵥ emb x = emb x := fun x hx => by
    rw [S_emb, ← hM, ← hU, hx]
    ext i; rcases i with i | a | u
    · rfl
    · exact hUx x hx a
    · rfl
  have hbe : ∀ s (g : I32 → ℝ), be (Pq A v) s oo g = g (.inr (.inl s)) := fun s g => by
    unfold be; rw [P_oo, dot32]; simp [Pi.single_apply]
  have hX := hMx xp hxp
  -- normal components of P_z1 xp vanish
  have hUC : ∀ a, ∑ i, U i a * (Mw A z1 *ᵥ xp) i = 0 := by
    have e : (Uᵀ *ᵥ (Mw A z1 *ᵥ xp)) ⬝ᵥ (Uᵀ *ᵥ (Mw A z1 *ᵥ xp)) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ← hUU, hC, zero_dotProduct]
    have := dotProduct_self_eq_zero.1 e
    intro a; exact congrFun this a
  have hSo : ∀ (w : Fin 10 → ℝ) (x : Fin 21 → ℝ) a, (S (Pq A v) w *ᵥ emb x) ⬝ᵥ (S (Pq A v) y *ᵥ (Pq A v a *ᵥ oo)) =
      ∑ i, U i a * (Mw A w *ᵥ x) i := fun w x a => by
    rw [S_emb, S_oo, dot32, ← hU]; simp [mul_comm]
  have hzX : ∀ s, be (Pq A v) s oo (S (Pq A v) z1 *ᵥ emb xp) = 0 := fun s => by
    have k := hSo z1 xp s
    rw [hUC s, ← S_dot h, SS h, dotProduct_comm y z1] at k
    have hzy : z1 ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hyz
    have hyz' : y ⬝ᵥ z1 = 0 := hyz
    simp only [hzy, hyz', mul_zero, zero_smul, zero_sub] at k
    rw [hSy xp hX, neg_dotProduct, neg_eq_zero, dotProduct_comm] at k
    exact k
  have hfin : ∀ x, M *ᵥ x = x → ∀ a, ∑ i, U i a * (Mw A z1 *ᵥ x) i = 0 := fun x hx a => by
    rw [← hSo z1 x a]
    refine geo h hc oo (emb xp) (emb x) y z1 hy hyz ?_ ?_ ?_ ?_ (hSy xp hX) ?_ hzX ?_ a ?_
    · rw [dot32]; simp [oo]
    · intro s; rw [hbe]; rfl
    · rw [dot32]; simpa [emb] using hx1
    · rw [dot32]; simp [emb, oo]
    · intro s; rw [hbe]; rfl
    · intro s; rw [hbe]; rfl
    · intro s; rw [hbe, S_oo]; rfl
  have hall : ∀ x, ((1 - M * M) * Mw A z1 * Pp) *ᵥ x = 0 := fun x => by
    have hx : M *ᵥ (Pp *ᵥ x) = Pp *ᵥ x := by rw [Matrix.mulVec_mulVec, hMPp]
    have e : Uᵀ *ᵥ (Mw A z1 *ᵥ (Pp *ᵥ x)) = 0 := by
      ext a; exact hfin _ hx a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUU, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  ext i j
  have := congrFun (hall (Pi.single j 1)) i
  simpa using this

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro A v y z1 xp M Pp P0 hAT ht hAv hsk hcl hy _ hyz hx1 hxp hC
  exact Cl.final_block A v y z1 xp hAT ht hAv hsk hcl hy hyz hx1 hxp hC
