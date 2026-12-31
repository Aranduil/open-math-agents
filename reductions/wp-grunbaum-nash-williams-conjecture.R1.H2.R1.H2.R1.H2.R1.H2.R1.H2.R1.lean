import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。单圈直接闭合。多圈分三类处理。
-/

-- === MOD 148: GNW.TorusFoldOrder ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public def AK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩
public def foldPairing (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) : Pairing (CD.m' + 1) where
  π j := ⟨stripFoldNat CD.Kk CD.e1 s e j, by
    have h := stripFoldNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
    have := CD.hn; omega⟩
  invol j := by
    apply Fin.ext
    exact stripFoldNat_stripFoldNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
section FinArith
open Fin.NatCast
lemma fo_mk_mod {n a : ℕ} (h : a % (n + 1) < n + 1) :
    (⟨a % (n + 1), h⟩ : Fin (n + 1)) = (a : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast]
lemma fo_cast_add_mul {n A k : ℕ} : ((A + (n + 1) * k : ℕ) : Fin (n + 1)) = (A : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mul_mod_self_left]
lemma fo_sub {n : ℕ} (p : Fin (n + 1)) {t : ℕ} (ht : t ≤ n) :
    p - (t : Fin (n + 1)) = ((p.val + (n + 1 - t) : ℕ) : Fin (n + 1)) := by
  apply Fin.ext
  rw [Fin.val_natCast, Fin.sub_def]
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show t < n + 1 by omega)]
  rw [Nat.add_comm]
lemma fo_add {n : ℕ} (p : Fin (n + 1)) (t : ℕ) :
    p + 1 + (t : Fin (n + 1)) = ((p.val + 1 + t : ℕ) : Fin (n + 1)) := by
  push_cast; simp
end FinArith
lemma fo_eS_eE (hS : S.IsSimple) (CA : CylArc S) : CA.eS + CA.eE ≤ CA.m + 1 := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  by_cases hm : CA.m = 0
  · by_contra hcon
    have heS : CA.eS = 1 := by omega
    have heE : CA.eE = 1 := by omega
    obtain ⟨i, hi⟩ := CA.exists_of_eS_eq_one heS
    obtain ⟨i', hi'⟩ := CA.exists_of_eE_eq_one heE
    have hlast : Fin.last CA.m = 0 := by apply Fin.ext; simp [hm]
    rw [hlast] at hi'
    have hZ : S.cut.vert (CA.arc.inC 0) = S.cut.vert (CA.arc.outC 0) :=
      (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex 0)
    have hne := CA.arc.ne 0
    have hM := VFCurve.vert_eq_of_cut_vert_eq hZ
    have hvo : ∀ j, M.vert (S.outC j) = S.vertex j := fun j => VFCurve.vert_outC S j
    have hvi : ∀ j, M.vert (S.inC j) = S.vertex j := fun j => rfl
    rcases hi with hi | hi <;> rcases hi' with hi' | hi' <;> rw [hi, hi'] at hM hZ hne
    · rw [hvi, hvi] at hM
      have := hS.1 hM; subst this; exact hne rfl
    · rw [hvi, hvo] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ
    · rw [hvo, hvi] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ.symm
    · rw [hvo, hvo] at hM
      have := hS.1 hM; subst this; exact hne rfl
  · omega
set_option maxHeartbeats 800000 in
theorem order (hS : S.IsSimple) :
    (∀ j, (∃ i, CD.c j = S.inC i ∨ CD.c j = S.outC i) ∨
      ∃ k, CD.c j = CA.arc.inC k ∨ CD.c j = CA.arc.outC k) ∧
    (∀ k, (∃ j, CD.c j = CA.arc.inC k) ∧ ∃ j, CD.c j = CA.arc.outC k) ∧
    (∀ i, (∃ j, CD.c j = S.inC i) ∧ ∃ j, CD.c j = S.outC i) ∧
    (∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1) (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1),
      CD.Kk < n + 1 + i → i ≤ n + 1 →
      M.vert (CD.c (-⟨i - 1, hi⟩)) = S.vertex ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      M.vert (CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩)) =
        S.vertex ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) ∧
    (CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) = S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
  classical
  obtain ⟨hNd, hLS, hRE, heS1, heE1, hKkA⟩ := CA.arith
  have hNeq := CA.N_eq
  have hm1 := fo_eS_eE hS CA
  have hN2 := CA.two_le_N
  have hN := CD.hN
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val := CD.c_eq
  have hc' : ∀ j : Fin (CD.m' + 1), CD.c j = CA.ee (-j).val := fun j => by rw [← hc, neg_neg]
  have hee : ∀ j, CA.ee j = CA.w ((CA.r0 + j) % CA.N) := fun j => rfl
  have hvo : ∀ x, M.vert (S.outC x) = S.vertex x := fun x => VFCurve.vert_outC S x
  have hvi : ∀ x, M.vert (S.inC x) = S.vertex x := fun x => rfl
  have harcv : ∀ k, M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) := fun k =>
    (VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))).symm
  have hgetj : ∀ x, CA.IsCutC x → ∃ j, CD.c j = x := by
    intro x hx
    obtain ⟨s, hs, hws⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨-⟨j, by omega⟩, ?_⟩
    rw [hc ⟨j, by omega⟩, hee, hjs, hws]
  have hE3' : CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) =
        S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro hbL
    have hoL : CA.oL = false := CA.oL_eq_of_bL hS (hbL.trans VFCurve.hole_false_eq_hIn.symm)
    have hr0 := CA.r0_false hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 1) := ⟨_, rfl⟩
    have hPge : CA.m + 1 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pR.val + CA.eS + P - (CA.m + 1), CA.pL.val + CA.eS, ?_⟩
    intro i hi hi' hlo hhi
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee, CA.pos_false_lt hoL (by omega)]
      by_cases hpos : CA.eS + (i - 1) ≤ CA.m
      · have heE : CA.eE = 1 := by omega
        have hk : CA.eS + (i - 1) = (Fin.last CA.m).val := by simp; omega
        rw [CA.w_outC_fin hk, CA.outC_last_eq_holeC hS heE, hoL]
        show S.outC (CA.pR - ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i = CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) := by
          rw [← hP]; omega
        rw [e]
        have e2 : CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) =
            CA.pR.val + (n + 1 - 0) + (n + 1) * CA.m := by
          rw [Nat.mul_succ]; omega
        rw [e2, fo_cast_add_mul]
      · have h2 : CA.eS + (i - 1) ≤ CA.m + CA.lenR := by omega
        rw [CA.w_holeR (by omega) h2 rfl, hoL]
        show S.outC (CA.pR - ((CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i =
            CA.pR.val + (n + 1 - (CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE)) + (n + 1) * (CA.m + 1) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_false_lt hoL (by omega)]
      by_cases hL : i ≤ CA.lenL
      · rw [CA.w_holeL (by omega) rfl, hoL]
        show S.inC (CA.pL + 1 + ((CA.N - 1 - (CA.eS + (2 * CA.Kk + CA.eE - i)) + CA.eS : ℕ) :
          Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (CA.eS + (2 * CA.Kk + CA.eE - i)) = (0 : Fin (CA.m + 1)).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, CA.inC_zero_eq_holeC hS heS, hoL]
        show S.inC (CA.pL + 1 + ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pL.val + CA.eS + i = CA.pL.val + 1 + 0 + (n + 1) * 1 := by omega
        rw [e, fo_cast_add_mul]
  refine ⟨fun j => ?_, fun k => ⟨hgetj _ (Or.inr ⟨k, Or.inl rfl⟩), hgetj _ (Or.inr ⟨k, Or.inr rfl⟩)⟩,
    fun i => ⟨hgetj _ (Or.inl ⟨i, Or.inl rfl⟩), hgetj _ (Or.inl ⟨i, Or.inr rfl⟩)⟩, ?_, hE3'⟩
  · rw [hc' j, hee]
    exact CA.w_isCut hS (Nat.mod_lt _ (by omega))
  cases hoL : CA.oL with
  | false =>
    have hbL : CA.bL = S.hIn := by
      rw [CA.bL_eq_hole hS, hoL]; rfl
    obtain ⟨r₀, r₁, h⟩ := hE3' hbL
    refine ⟨r₀, r₁, fun i hi hi' hlo hhi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi hi' hlo hhi
    rw [h1, h2, hvo, hvi]
    exact ⟨rfl, rfl⟩
  | true =>
    have hr0 := CA.r0_true hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 2) := ⟨_, rfl⟩
    have hPge : CA.m + 2 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pL.val, CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2), fun i hi hi' hlo hhi => ?_⟩
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee]
      by_cases hL : i - 1 < CA.lenL
      · rw [CA.pos_true_lt hoL hL, CA.w_holeL (by omega) rfl, hoL]
        show M.vert (S.outC (CA.pL - ((CA.N - 1 - (CA.N - CA.lenL + (i - 1)) + CA.eS : ℕ) :
          Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : i - 1 - CA.lenL = (0 : Fin (CA.m + 1)).val := by simp; omega
        rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_fin hk, harcv,
          CA.inC_zero_eq_holeC hS heS, hoL]
        show M.vert (S.outC (CA.pL - ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        congr 1
        omega
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_true_ge hoL (by omega) (by omega)]
      by_cases hR : 2 * CA.Kk + CA.eE - i - CA.lenL ≤ CA.m + CA.lenR
      · rw [CA.w_holeR (by omega) hR rfl, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE : ℕ) :
          Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + (CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE) +
              (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
      · have heE : CA.eE = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) = (Fin.last CA.m).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, ← harcv, CA.outC_last_eq_holeC hS heE, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + 0 + (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
end CylDisc
end GNW.CMap
end

-- === MOD 149: GNW.TorusFoldGap ===
section
namespace GNW
theorem exists_gap_short {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E]
    (fin fout : ℕ → ℤ) (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hfin01 : ∀ t, 0 ≤ fin t ∧ fin t ≤ 1) (hfout01 : ∀ t, 0 ≤ fout t ∧ fout t ≤ 1)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e ∧
      ((e - p : ℕ) : ℤ) * |∑ t ∈ (Finset.range P).filter E, (fout t - fin t)| ≤ P := by
  classical
  set T := (Finset.range P).filter E with hT
  set Sg := ∑ t ∈ T, (fout t - fin t) with hSg
  have hEk : ∀ t k, E (t + k * P) ↔ E t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hE, ih]
  have hfink : ∀ t k, fin (t + k * P) = fin t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hfin, ih]
  have hEmod : ∀ t, E t ↔ E (t % P) := by
    intro t
    have h := hEk (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hfinmod : ∀ t, fin t = fin (t % P) := by
    intro t
    have h := hfink (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hmemT : ∀ t, t ∈ T ↔ t < P ∧ E t := by
    intro t; simp [hT]
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hSg, h, Finset.sum_empty] at hsum
    exact hsum rfl
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₀E : E t₀ := ((hmemT t₀).1 ht₀).2
  have hex : ∀ t, ∃ e, t < e ∧ E e := by
    intro t
    refine ⟨t₀ + (t + 1) * P, ?_, (hEk t₀ (t + 1)).2 ht₀E⟩
    have : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right _ hP
    omega
  set nxt : ℕ → ℕ := fun t => Nat.find (hex t) with hnxtdef
  have hnxt : ∀ t, t < nxt t ∧ E (nxt t) := fun t => Nat.find_spec (hex t)
  have hnxt_min : ∀ t s, t < s → s < nxt t → ¬ E s := fun t s h1 h2 hs =>
    Nat.find_min (hex t) h2 ⟨h1, hs⟩
  have hnxt_le : ∀ t s, t < s → E s → nxt t ≤ s := fun t s h1 hs =>
    Nat.find_min' (hex t) ⟨h1, hs⟩
  have hnxt_P : ∀ t, E t → nxt t ≤ t + P := fun t ht =>
    hnxt_le t (t + P) (by omega) ((hE t).2 ht)
  set g : ℕ → ℕ := fun t => nxt t % P with hgdef
  have hg_mem : ∀ t ∈ T, g t ∈ T := by
    intro t _
    rw [hmemT]
    exact ⟨Nat.mod_lt _ hP, (hEmod _).1 (hnxt t).2⟩
  have hlt_of : ∀ t ∈ T, ∀ t' ∈ T, t < t' → nxt t < nxt t' ∧ nxt t' < nxt t + P := by
    intro t ht t' ht' hlt
    have h1 := (hmemT t).1 ht
    have h2 := (hmemT t').1 ht'
    have a1 : nxt t ≤ t' := hnxt_le t t' hlt h2.2
    have a2 : t' < nxt t' := (hnxt t').1
    have a3 : nxt t' ≤ t + P := hnxt_le t' (t + P) (by omega) ((hE t).2 h1.2)
    have a4 : t < nxt t := (hnxt t).1
    omega
  have hmod_ne : ∀ a b : ℕ, a < b → b < a + P → a % P ≠ b % P := by
    intro a b h1 h2 h
    have hd : P ∣ b - a := (Nat.modEq_iff_dvd' h1.le).1 h
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have hg_inj : Set.InjOn g T := by
    intro t ht t' ht' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b1, b2⟩ := hlt_of t ht t' ht' hlt
      exact hmod_ne _ _ b1 b2 h
    · obtain ⟨b1, b2⟩ := hlt_of t' ht' t ht hlt
      exact hmod_ne _ _ b1 b2 h.symm
  have himg : T.image g = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact hg_mem t ht
    · rw [Finset.card_image_of_injOn hg_inj]
  have hsum_g : ∀ F : ℕ → ℤ, ∑ t ∈ T, F (g t) = ∑ u ∈ T, F u := by
    intro F
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hg_inj]
  have hW : ∑ t ∈ T, (fin (nxt t) - fout t) = -Sg := by
    have e1 : ∑ t ∈ T, fin (nxt t) = ∑ t ∈ T, fin t := by
      rw [← hsum_g fin]
      exact Finset.sum_congr rfl fun t _ => hfinmod (nxt t)
    rw [Finset.sum_sub_distrib, e1, hSg, Finset.sum_sub_distrib]
    ring
  obtain ⟨tm, htmT, htm_max⟩ : ∃ tm ∈ T, ∀ t ∈ T, t ≤ tm :=
    ⟨T.max' ⟨t₀, ht₀⟩, T.max'_mem _, fun t ht => T.le_max' t ht⟩
  have hdiv : ∀ t ∈ T, nxt t / P = if t = tm then 1 else 0 := by
    intro t ht
    have h1 := (hmemT t).1 ht
    have hle := hnxt_P t h1.2
    split_ifs with htm
    · subst htm
      have hge : P ≤ nxt t := by
        by_contra hcon
        push_neg at hcon
        have := htm_max (nxt t) ((hmemT _).2 ⟨hcon, (hnxt t).2⟩)
        have := (hnxt t).1
        omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · have hlt : t < tm := lt_of_le_of_ne (htm_max t ht) htm
      have := hnxt_le t tm hlt ((hmemT tm).1 htmT).2
      have := ((hmemT tm).1 htmT).1
      exact Nat.div_eq_of_lt (by omega)
  have hL : ∑ t ∈ T, ((nxt t : ℤ) - t) = P := by
    have e1 : ∀ t, (nxt t : ℤ) = (g t : ℤ) + P * (nxt t / P : ℕ) := by
      intro t
      have h := (Nat.mod_add_div (nxt t) P).symm
      simp only [hgdef]
      exact_mod_cast h
    have e2 : ∑ t ∈ T, (g t : ℤ) = ∑ t ∈ T, (t : ℤ) := hsum_g (fun u => (u : ℤ))
    have e3 : ∑ t ∈ T, ((nxt t / P : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun t ht => by rw [hdiv t ht]]
      push_cast
      rw [Finset.sum_ite_eq' T tm (fun _ => (1 : ℤ)), ite_eq_left_iff.2 (fun h => absurd htmT h)]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, e3]
    ring
  set sg : ℤ := if 0 < Sg then -1 else 1 with hsg
  have hsgabs : sg * (-Sg) = |Sg| := by
    rw [hsg]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hw_bd : ∀ t, sg * (fin (nxt t) - fout t) ≤ 1 := by
    intro t
    have := hfin01 (nxt t)
    have := hfout01 t
    rw [hsg]; split_ifs <;> linarith
  set Gs := T.filter fun t => sg * (fin (nxt t) - fout t) = 1 with hGs
  have hcount : |Sg| ≤ Gs.card := by
    rw [← hsgabs, ← hW, Finset.mul_sum]
    calc ∑ t ∈ T, sg * (fin (nxt t) - fout t)
        ≤ ∑ t ∈ T, (if sg * (fin (nxt t) - fout t) = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h
          · rw [h]
          · have h1 := hw_bd t
            have h2 : sg * (fin (nxt t) - fout t) ≠ 1 := h
            have hint : ∀ z : ℤ, z ≤ 1 → z ≠ 1 → z ≤ 0 := fun z a b => by omega
            exact hint _ h1 h2
      _ = Gs.card := by rw [Finset.sum_boole, hGs]
  have hSgpos : 0 < |Sg| := abs_pos.2 hsum
  have hGne : Gs.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast lt_of_lt_of_le hSgpos hcount
  have hex_short : ∃ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| ≤ P := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ t ∈ Gs, (P : ℤ) < ∑ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| :=
      Finset.sum_lt_sum_of_nonempty hGne fun t ht => hcon t ht
    have hsub : ∑ t ∈ Gs, ((nxt t : ℤ) - t) ≤ ∑ t ∈ T, ((nxt t : ℤ) - t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t _ _
      have := (hnxt t).1
      omega
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hlt
    have h1 : (Gs.card : ℤ) * P ≥ |Sg| * P := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2 : (∑ t ∈ Gs, ((nxt t : ℤ) - t)) * |Sg| ≤ P * |Sg| := by
      rw [hL] at hsub
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
    nlinarith
  obtain ⟨t, htG, hshort⟩ := hex_short
  have htT : t ∈ T := (Finset.mem_filter.1 htG).1
  have htw : sg * (fin (nxt t) - fout t) = 1 := (Finset.mem_filter.1 htG).2
  have htP := (hmemT t).1 htT
  refine ⟨t, nxt t, htP.2, (hnxt t).2, (hnxt t).1, hnxt_P t htP.2, fun s h1 h2 => hnxt_min t s h1 h2,
    ?_, ?_⟩
  · intro h
    rw [h, sub_self, mul_zero] at htw
    exact zero_ne_one htw
  · rw [Nat.cast_sub (hnxt t).1.le]
    exact hshort
end GNW
end

-- === MOD 150: GNW.TorusFoldArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace CylArc
variable {n : ℕ} {S : M.VFCurve n} (CA : CylArc S)
public noncomputable def a0 : ℕ :=
  (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card
end CylArc
namespace CylArcAux
variable {n n' : ℕ} {S : M.VFCurve n} {S' : M.VFCurve n'}
lemma evIn_bounds (t : ℕ) : 0 ≤ evIn S S' t ∧ evIn S S' t ≤ 1 := by
  unfold evIn VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num
lemma evOut_bounds (t : ℕ) : 0 ≤ evOut S S' t ∧ evOut S S' t ≤ 1 := by
  unfold evOut VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num
namespace Gap
variable (G : Gap S S')
lemma two_a0_le (hS : S.IsSimple) (hS' : S'.IsSimple) : 2 * (G.toCylArc hS hS').a0 ≤ G.e - G.p := by
  classical
  have hpe := G.hpe
  have hb := G.b_eq
  have h0 : G.p % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = 0 →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro hp k hk hall
    obtain ⟨i, hi⟩ := G.start_vertex hp
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, add_zero]
    exact hi
  have hm : G.e % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = G.m →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro he k hk hall
    obtain ⟨i, hi⟩ := G.end_vertex he
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, ← hb]
    exact hi
  set F := Finset.univ.filter fun k : Fin (G.m + 1) =>
    ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i with hF
  have hcardF : (G.toCylArc hS hS').a0 = F.card := rfl
  rw [hcardF]
  set lo : ℕ := if G.p % 2 = 0 then 1 else 0 with hlo
  set hi : ℕ := if G.e % 2 = 0 then G.m else G.m + 1 with hhi
  have hsub : F ⊆ Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have hkm := Nat.lt_succ_iff.1 k.isLt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hlo]; split_ifs with hp
      · by_contra hc
        exact h0 hp k (by omega) hk'
      · omega
    · rw [hhi]; split_ifs with he
      · by_contra hc
        exact hm he k (by omega) hk'
      · omega
  have hcard_le : F.card ≤ hi - lo := by
    refine (Finset.card_le_card hsub).trans ?_
    have : (Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi) ⊆
        (Finset.Ico lo hi).attach.image (fun x => (⟨x.1 % (G.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (G.m + 1))) := by
      intro k hk
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_image.2 ⟨⟨k.val, Finset.mem_Ico.2 ⟨h1, h2⟩⟩, Finset.mem_attach _ _, ?_⟩
      apply Fin.ext
      exact Nat.mod_eq_of_lt k.isLt
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_attach, Nat.card_Ico]
  have hnb := G.not_both
  rcases Nat.mod_two_eq_zero_or_one G.p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one G.e with he | he
  · have e1 := G.p_even hp; have e2 := G.e_even he
    have hm1 : 1 ≤ G.m := by
      by_contra hc; exact hnb (by omega) ⟨hp, he⟩
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_even hp; have e2 := G.e_odd he
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_even he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_odd he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega
end Gap
end CylArcAux
namespace TorusCoords
variable {τ : M.TorusCoords}
theorem exists_cylArc_short (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A ∧
      (CA.a0 : ℤ) * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
    unfold det; ring
  have hSig : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) = det (τ.curveCls S) (τ.curveCls S') := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [hSig]
    intro h
    apply hcross
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne, hbd⟩ := exists_gap_short (by omega)
    (CylArcAux.Ev S S') (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') CylArcAux.evIn_bounds
    CylArcAux.evOut_bounds hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  refine ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ, ?_⟩
  have h2 := G.two_a0_le hS hS'
  rw [hSig] at hbd
  have habs : |det (τ.curveCls S') (τ.curveCls S)| = |det (τ.curveCls S) (τ.curveCls S')| := by
    rw [hanti, abs_neg]
  rw [habs]
  have hep : ((e - p : ℕ) : ℤ) = (e : ℤ) - p := Nat.cast_sub hpe.le
  have h2' : 2 * ((G.toCylArc hS hS').a0 : ℤ) ≤ (e : ℤ) - p := by
    have : ((2 * (G.toCylArc hS hS').a0 : ℕ) : ℤ) ≤ ((G.e - G.p : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    rw [show G.e = e from rfl, show G.p = p from rfl, hep] at this
    exact this
  rw [hep] at hbd
  have habs0 : 0 ≤ |det (τ.curveCls S) (τ.curveCls S')| := abs_nonneg _
  push_cast at hbd
  nlinarith
end TorusCoords
end GNW.CMap
end

-- === MOD 151: GNW.TorusFoldDiscCore ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
theorem fReach_of_parity {L : Finset D} (hL : ∀ d ∈ L, M.α d ∈ L) {x y : M.Vertex} (hxy : x ≠ y)
    (hpar : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) = (if v = x then 1 else 0) + (if v = y then 1 else 0)) :
    M.FReach L x y := by
  classical
  set C := Finset.univ.filter fun v => M.FReach L x v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨hL d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hpar, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hxC : x ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hyC
  have hyC' : y ∉ C := by simpa [C] using hyC
  simp only [hxC, hyC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)
omit [Fintype D] [DecidableEq D] in
lemma fd_fReach_restrict {A B : Finset D} (I : M.Vertex → Prop)
    (hstep : ∀ d ∈ A, I (M.vert d) → d ∈ B ∧ I (M.head d)) {u w : M.Vertex}
    (hu : I u) (h : M.FReach A u w) : M.FReach B u w ∧ I w := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hu⟩
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hB, hI⟩ := hstep d hd ih2
    exact ⟨ih1.tail ⟨d, hB, rfl, rfl⟩, hI⟩
lemma fd_degIn_eq_zero_iff {A : Finset D} {v : M.Vertex} :
    M.degIn A v = 0 ↔ ∀ d ∈ A, M.vert d ≠ v := by
  rw [degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
lemma fd_degIn_ne_zero {A : Finset D} {d : D} (hd : d ∈ A) : M.degIn A (M.vert d) ≠ 0 := by
  rw [degIn_eq_card]
  exact Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩⟩
lemma fd_eq_of_fReach {A : Finset D} {u w : M.Vertex} (h0 : M.degIn A u = 0)
    (h : M.FReach A u w) : w = u :=
  (M.fd_fReach_restrict (B := A) (fun x => x = u)
    (fun d hd hv => ((M.fd_degIn_eq_zero_iff.1 h0) d hd hv).elim) rfl h).2
omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]
lemma fd_path_deg_le {L Q : Finset D} {x y : M.Vertex} (h : M.IsSimplePathIn L Q x y)
    (v : M.Vertex) : M.degIn Q v ≤ 2 := by
  by_cases hx : v = x
  · rw [hx, h.deg_x]; omega
  by_cases hy : v = y
  · rw [hy, h.deg_y]; omega
  rcases h.deg_mid v hx hy with h' | h' <;> omega
end CMap
public def stripVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 else if j < 2 * Kk + e1 then (2 * Kk + e1 : ℤ) - 1 - j else 0
public def foldVal (Kk e1 s e j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 - (if s ≤ j + 1 then 2 else 0)
  else if j < 2 * Kk + e1 then
    ((2 * Kk + e1 : ℤ) - 1 - j) - (if (e : ℤ) ≤ (2 * Kk + e1 : ℤ) - 1 - j then 2 else 0)
  else 0
public def fdShift (m x : ℤ) : ℤ := if m ≤ x then x - 2 else x
public def fdPrev (n k : ℕ) : ℕ := if k = 0 then n - 1 else k - 1
public def fdOuter (Kk e1 s e k : ℕ) : Prop :=
  (k < Kk ∧ (k + 1 < s ∨ e < k + 1)) ∨
    (Kk + e1 ≤ k ∧ k < 2 * Kk + e1 ∧ (2 * Kk + e1 - k < s ∨ e < 2 * Kk + e1 - k))
public def fdFixed (Kk e1 k : ℕ) : Prop := (Kk ≤ k ∧ k < Kk + e1) ∨ 2 * Kk + e1 ≤ k
public def fdLevF (Kk e1 k : ℕ) : ℤ := if k < Kk then (k : ℤ) + 1 else (2 * Kk + e1 : ℤ) - k
public def fdLevG (Kk e1 s e k : ℕ) : ℤ :=
  if k < Kk then (if k ≤ s then (s : ℤ) - 1 else (k : ℤ) - 1)
  else (if (e : ℤ) - 1 ≤ (2 * Kk + e1 : ℤ) - k then (e : ℤ) - 1 else (2 * Kk + e1 : ℤ) - k)
section FoldArith
variable {Kk e1 e2 s e k : ℕ}
lemma fd_classify (heK : e ≤ Kk) (hk : k < 2 * Kk + e1 + e2) :
    InBlock Kk e1 s e k ∨ fdOuter Kk e1 s e k ∨ fdFixed Kk e1 k := by
  unfold InBlock fdOuter fdFixed; omega
lemma fd_levF_step (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hK : 1 ≤ Kk) (hk : k < 2 * Kk + e1 + e2)
    (h : ¬ fdFixed Kk e1 k) (c : ℤ) :
    Disc.IsStep (c + fdLevF Kk e1 k) (c + stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k))
      (c + stripVal Kk e1 k) := by
  unfold fdFixed at h
  unfold Disc.IsStep fdLevF stripVal fdPrev
  split_ifs <;> omega
lemma fd_block_levF (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : InBlock Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ (s : ℤ) ≤ fdLevF Kk e1 k ∧ fdLevF Kk e1 k ≤ e := by
  unfold InBlock at h
  unfold fdFixed fdLevF
  refine ⟨by omega, ?_⟩
  split_ifs <;> omega
lemma fd_outer_facts (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : fdOuter Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ ¬ InBlock Kk e1 s e k ∧ (fdLevF Kk e1 k < s ∨ (e : ℤ) < fdLevF Kk e1 k) := by
  unfold fdOuter at h
  unfold fdFixed InBlock fdLevF
  refine ⟨by omega, by omega, ?_⟩
  split_ifs <;> omega
lemma fd_fixed_facts (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : fdFixed Kk e1 k) :
    stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k) = stripVal Kk e1 k ∧
    (stripVal Kk e1 k < s ∨ (e : ℤ) ≤ stripVal Kk e1 k) ∧
    foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k) = foldVal Kk e1 s e k ∧
    stripNat Kk e1 k = k ∧ ¬ InBlock Kk e1 s e k := by
  unfold fdFixed at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stripVal fdPrev; split_ifs <;> omega
  · unfold stripVal; split_ifs <;> omega
  · unfold foldVal fdPrev; split_ifs <;> omega
  · unfold stripNat; split_ifs <;> omega
  · unfold InBlock; omega
lemma fd_block_levG (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) (c t : ℤ) :
    Disc.IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) ↔
      t = c + fdLevG Kk e1 s e k := by
  unfold InBlock at h
  unfold Disc.IsStep fdLevG foldVal fdPrev
  split_ifs <;> constructor <;> intro h' <;> omega
set_option maxHeartbeats 2000000 in
lemma fd_block_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) :
    InBlock Kk e1 s e (stripFoldNat Kk e1 s e k) ∧ stripFoldNat Kk e1 s e k ≠ k ∧
      fdLevG Kk e1 s e (stripFoldNat Kk e1 s e k) = fdLevG Kk e1 s e k := by
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold InBlock at h ⊢
  unfold fdLevG
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> subst hy <;> split_ifs <;> omega
set_option maxHeartbeats 1000000 in
lemma fd_block_pair (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (h : InBlock Kk e1 s e k) {k' : ℕ} (h' : InBlock Kk e1 s e k')
    (hl : fdLevG Kk e1 s e k = fdLevG Kk e1 s e k') :
    k' = k ∨ k' = stripFoldNat Kk e1 s e k := by
  unfold InBlock at h h'
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold fdLevG at hl
  split_ifs at hl <;> split_ifs at hy <;> omega
lemma fd_nonblock_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : ¬ InBlock Kk e1 s e k) :
    stripFoldNat Kk e1 s e k = stripNat Kk e1 k := by
  unfold InBlock at h
  unfold stripFoldNat
  split_ifs <;> omega
lemma fd_nonfixed_stripNat (hk : k < 2 * Kk + e1 + e2) (h : ¬ fdFixed Kk e1 k) :
    stripNat Kk e1 k ≠ k := by
  unfold fdFixed at h
  unfold stripNat
  split_ifs <;> omega
lemma fd_gap_bounds (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (j : ℕ) (c : ℤ) :
    fdShift (c + s) (c + stripVal Kk e1 j) ≤ c + foldVal Kk e1 s e j ∧
    c + foldVal Kk e1 s e j ≤ fdShift (c + e) (c + stripVal Kk e1 j) := by
  unfold fdShift stripVal foldVal
  constructor <;> split_ifs <;> omega
lemma fd_foldVal_dist (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) {i j : ℕ} {Dd : ℤ}
    (h : |stripVal Kk e1 i - stripVal Kk e1 j| ≤ Dd)
    (hx : i < Kk → Kk ≤ j → j < 2 * Kk + e1 → s ≤ i + 1 → i + 1 ≤ 2 * Kk + e1 - 1 - j →
      2 * Kk + e1 - 1 - j < e → ((2 * Kk + e1 - 1 - j : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + 2 ≤ Dd)
    (hy : j < Kk → Kk ≤ i → i < 2 * Kk + e1 → s ≤ j + 1 → j + 1 ≤ 2 * Kk + e1 - 1 - i →
      2 * Kk + e1 - 1 - i < e → ((2 * Kk + e1 - 1 - i : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) + 2 ≤ Dd) :
    |foldVal Kk e1 s e i - foldVal Kk e1 s e j| ≤ Dd := by
  rw [abs_le] at h ⊢
  unfold stripVal at h
  unfold foldVal
  split_ifs at h ⊢ <;> omega
end FoldArith
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
lemma fd_prev_val (k : Fin K.n) : (K.prev k : ℕ) = if (k : ℕ) = 0 then K.n - 1 else k - 1 := by
  have hn := K.n_pos
  have hk := k.isLt
  show ((k : ℕ) + K.n - 1) % K.n = _
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show (k : ℕ) + K.n - 1 = (k - 1) + K.n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
lemma fd_gap_congr {a : ℕ} (h : a < K.n) {i : Fin K.n} (hai : a = i) : K.gap ⟨a, h⟩ = K.gap i := by
  subst hai; rfl
variable {K} in
lemma IsLip.fd_shift {f : M.Face → ℤ} (hf : K.IsLip f) (m : ℤ) :
    K.IsLip fun X => fdShift m (f X) := by
  intro c c' hcc hc
  have h := hf c c' hcc hc
  simp only [fdShift]
  rw [abs_le] at h ⊢
  split_ifs <;> constructor <;> omega
lemma fd_level_eq {f : M.Face → ℤ} (hf : K.IsLip f) {F : Finset D}
    (hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t) {d d' : D} (hd : d ∈ F) (hd' : d' ∈ F)
    (hv : M.vert d = M.vert d') : M.level f d = M.level f d' := by
  obtain ⟨t, ht⟩ := (hJ d).1 hd
  obtain ⟨t', ht'⟩ := (hJ d').1 hd'
  rw [K.level_of_mem_layer ht, K.level_of_mem_layer ht']
  exact K.layer_unique hf (M.fd_degIn_ne_zero ht) (by rw [hv]; exact M.fd_degIn_ne_zero ht')
lemma fd_flat {f : M.Face → ℤ} {F : Finset D}
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (k : Fin K.n) (h0 : M.degIn F (K.t k) = 0) (hfk : f (K.gap (K.prev k)) = f (K.gap k)) :
    ∀ c', M.vert c' = K.t k → f (M.cornerFace c') = f (K.gap k) := by
  have hvx : M.vert (M.α (K.tDart k)) = K.t k := K.vert_α_tDart k
  have hstep : ∀ d, M.vert d = K.t k → f (M.face (M.σ d)) = f (M.face d) := by
    intro d hd
    rw [← M.face_α_eq_face_σ]
    by_cases hh : M.head d = K.ω
    · rw [K.eq_α_tDart hd hh, CMap.α_α', K.face_tDart, K.face_α_tDart, hfk]
    · have hv : M.vert d ≠ K.ω := by rw [hd]; exact K.t_ne_ω k
      have hnot : d ∉ F := fun hdF => (M.fd_degIn_eq_zero_iff.1 h0) d hdF hd
      by_contra hne
      exact hnot ((hFf d hv hh).2 (Ne.symm hne))
  have hpow : ∀ m : ℕ, f (M.face ((M.σ ^ m) (M.α (K.tDart k)))) = f (K.gap k) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Perm.one_apply]; rw [K.face_α_tDart]
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hstep _ (by rw [M.fd_vert_σ_pow, hvx]), ih]
  intro c' hc'
  have hsc : M.σ.SameCycle (M.α (K.tDart k)) c' := (M.vert_eq_iff _ _).1 (by rw [hvx, hc'])
  obtain ⟨m, -, hm⟩ := hsc.exists_pow_eq'
  rw [CMap.cornerFace, ← hm, ← Perm.mul_apply, ← pow_succ', hpow]
theorem fd_exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) := by
  classical
  have hkn : ∀ k : Fin K.n, (k : ℕ) < 2 * Kk + e1 + e2 := fun k => by have := k.isLt; omega
  have hK1 : 1 ≤ Kk := by omega
  have hprev : ∀ k : Fin K.n, (K.prev k : ℕ) = fdPrev (2 * Kk + e1 + e2) k := by
    intro k; rw [K.fd_prev_val]; unfold fdPrev; split_ifs <;> omega
  have hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t := by
    intro d
    constructor
    · intro hd
      have hv := hF.avoid d hd
      have hh : M.head d ≠ K.ω := hF.avoid _ (hF.α_mem d hd)
      have hne := (hFf d hv hh).1 hd
      have hle := hf.faces hv
      rw [abs_le] at hle
      refine ⟨max (f (M.face d)) (f (M.face (M.α d))), K.mem_layer.2 ⟨hv, hh, ?_⟩⟩
      unfold IsStep
      rcases le_total (f (M.face d)) (f (M.face (M.α d))) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · rintro ⟨t, ht⟩
      obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 ht
      refine (hFf d hv hh).2 ?_
      unfold IsStep at hst; omega
  have hlev : ∀ {d d' : D}, d ∈ F → d' ∈ F → M.vert d = M.vert d' → M.level f d = M.level f d' :=
    fun hd hd' hv => K.fd_level_eq hf hJ hd hd' hv
  have hrange : ∀ d0 ∈ F, ∀ X, M.IsCornerFace (M.vert d0) X →
      M.level f d0 - 1 ≤ f X ∧ f X ≤ M.level f d0 := by
    intro d0 hd0 X hX
    obtain ⟨t, ht⟩ := (hJ d0).1 hd0
    rw [K.level_of_mem_layer ht]
    obtain ⟨hv, -, hst⟩ := K.mem_layer.1 ht
    have a1 := hf.le hv hX (M.isCornerFace_face d0)
    have a2 := hf.le hv hX (M.isCornerFace_face_α d0)
    rw [abs_le] at a1 a2
    unfold IsStep at hst
    omega
  obtain ⟨val, hvaldef⟩ : ∃ val : Fin K.n → ℤ, ∀ j, val j = c + foldVal Kk e1 s e j :=
    ⟨_, fun _ => rfl⟩
  have hval : ∀ i j : Fin K.n, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have h1 := hf.abs_sub_le_faceDist (K.gap i) (K.gap j)
    rw [hgap, hgap, show c + stripVal Kk e1 i - (c + stripVal Kk e1 j) =
      stripVal Kk e1 i - stripVal Kk e1 j by ring] at h1
    rw [hvaldef, hvaldef, show c + foldVal Kk e1 s e i - (c + foldVal Kk e1 s e j) =
      foldVal Kk e1 s e i - foldVal Kk e1 s e j by ring]
    refine fd_foldVal_dist hs hse heK h1 ?_ ?_
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((i : ℕ) + 1) (2 * Kk + e1 - 1 - (j : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (i : ℕ) + 1 - 1 = i by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (j : ℕ)) = j by omega)] at this
      exact this
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((j : ℕ) + 1) (2 * Kk + e1 - 1 - (i : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (j : ℕ) + 1 - 1 = j by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (i : ℕ)) = i by omega)] at this
      rw [show K.faceDist (K.gap i) (K.gap j) = K.faceDist (K.gap j) (K.gap i) from
        SimpleGraph.dist_comm]
      exact this
  obtain ⟨g, hgLip, hgdef⟩ : ∃ g : M.Face → ℤ, K.IsLip g ∧ ∀ X,
      g X = max (fdShift (c + s) (f X)) (min (fdShift (c + e) (f X)) (K.extend val X)) :=
    ⟨_, (hf.fd_shift _).max ((hf.fd_shift _).min (K.extend_isLip val)), fun _ => rfl⟩
  have hgform : ∀ X, (f X < c + s → g X = f X) ∧ (c + e ≤ f X → g X = f X - 2) := by
    intro X
    constructor
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_neg (show ¬ (c + (s : ℤ) ≤ f X) by omega),
        if_neg (show ¬ (c + (e : ℤ) ≤ f X) by omega)]
      exact max_eq_left (min_le_left _ _)
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_pos (show c + (s : ℤ) ≤ f X by omega), if_pos (show c + (e : ℤ) ≤ f X by omega)]
      exact max_eq_left (min_le_left _ _)
  have hgval : ∀ j : Fin K.n, g (K.gap j) = c + foldVal Kk e1 s e j := by
    intro j
    obtain ⟨h1, h2⟩ := fd_gap_bounds (Kk := Kk) (e1 := e1) hs hse heK (j : ℕ) c
    rw [hgdef, K.extend_gap val hval j, hgap, hvaldef, min_eq_right h2, max_eq_right h1]
  have hstF : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k → K.Straddles f (c + fdLevF Kk e1 k) k := by
    intro k hk
    unfold Straddles
    rw [hgap, hgap, hprev]
    exact fd_levF_step he1 he2 hK1 (hkn k) hk c
  have hstG : ∀ (k : Fin K.n) (t : ℤ), K.Straddles g t k ↔
      IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) := by
    intro k t
    unfold Straddles
    rw [hgval, hgval, hprev]
  have hFat : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k →
      (∃ d ∈ F, M.vert d = K.t k) ∧ ∀ d ∈ F, M.vert d = K.t k → M.level f d = c + fdLevF Kk e1 k := by
    intro k hk
    have hodd := (K.layer_deg_t_odd_iff hf _ k).2 (hstF k hk)
    have hne : M.degIn (K.layer f (c + fdLevF Kk e1 k)) (K.t k) ≠ 0 := (Odd.pos hodd).ne'
    constructor
    · rw [CMap.degIn_eq_card] at hne
      obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hne
      rw [Finset.mem_filter] at hd
      exact ⟨d, (hJ d).2 ⟨_, hd.1⟩, hd.2⟩
    · intro d hd hv
      obtain ⟨t', ht'⟩ := (hJ d).1 hd
      rw [K.level_of_mem_layer ht']
      exact K.layer_unique hf (M.fd_degIn_ne_zero ht') (by rw [hv]; exact hne)
  obtain ⟨O, hOdef⟩ : ∃ O : Finset D, ∀ d, d ∈ O ↔
      d ∈ F ∧ (M.level f d < c + s ∨ c + e < M.level f d) :=
    ⟨F.filter fun d => M.level f d < c + s ∨ c + e < M.level f d, fun d => Finset.mem_filter⟩
  have hOF : ∀ d ∈ O, d ∈ F := fun d hd => ((hOdef d).1 hd).1
  have hOα : ∀ d ∈ O, M.α d ∈ O := by
    intro d hd
    obtain ⟨h1, h2⟩ := (hOdef d).1 hd
    exact (hOdef _).2 ⟨hF.α_mem d h1, by rw [M.level_α]; exact h2⟩
  have hOF' : ∀ d0 ∈ O, ∀ d ∈ F, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    have h0 := (hOdef d0).1 hd0
    exact (hOdef d).2 ⟨hd, by rw [hlev hd h0.1 hv]; exact h0.2⟩
  have hgO : ∀ d0 ∈ O, ∀ X, M.IsCornerFace (M.vert d0) X →
      (M.level f d0 < c + s → g X = f X) ∧ (c + e < M.level f d0 → g X = f X - 2) := by
    intro d0 hd0 X hX
    obtain ⟨r1, r2⟩ := hrange d0 (hOF d0 hd0) X hX
    exact ⟨fun h => (hgform X).1 (by omega), fun h => (hgform X).2 (by omega)⟩
  have hOlayer : ∀ d0 ∈ O, ∀ t, ∀ d ∈ K.layer g t, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 t d hd hvd
    obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 hd
    have h0 := (hOdef d0).1 hd0
    have c1 : M.IsCornerFace (M.vert d0) (M.face d) := by
      rw [← hvd]; exact M.isCornerFace_face d
    have c2 : M.IsCornerFace (M.vert d0) (M.face (M.α d)) := by
      rw [← hvd]; exact M.isCornerFace_face_α d
    have g1 := hgO d0 hd0 _ c1
    have g2 := hgO d0 hd0 _ c2
    have hne : f (M.face d) ≠ f (M.face (M.α d)) := by
      intro heq
      unfold IsStep at hst
      rcases h0.2 with h | h
      · rw [g1.1 h, g2.1 h, heq] at hst; omega
      · rw [g1.2 h, g2.2 h, heq] at hst; omega
    exact hOF' d0 hd0 d ((hFf d hv hh).2 hne) hvd
  have hreachO : ∀ d0 ∈ O, ∀ w, M.FReach F (M.vert d0) w →
      M.FReach O (M.vert d0) w ∧ ∀ d ∈ F, M.vert d = w → d ∈ O := by
    intro d0 hd0 w hw
    refine M.fd_fReach_restrict (fun x => ∀ d ∈ F, M.vert d = x → d ∈ O) ?_ ?_ hw
    · intro d hd hI
      refine ⟨hI d hd rfl, ?_⟩
      intro d' hd' hv'
      exact hOF' (M.α d) (hOα d (hI d hd rfl)) d' hd' hv'
    · intro d hd hv
      exact hOF' d0 hd0 d hd hv
  have hBlockU : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ d0 ∈ O, M.vert d0 ≠ K.t k := by
    intro k hk d0 hd0 hv
    obtain ⟨hnf, h1, h2⟩ := fd_block_levF hs hse heK hk
    have hd0' := (hOdef d0).1 hd0
    have := (hFat k hnf).2 d0 hd0'.1 hv
    rw [this] at hd0'
    rcases hd0'.2 with h | h <;> omega
  have hOuterT : ∀ k : Fin K.n, fdOuter Kk e1 s e k → ∃ d0 ∈ O, M.vert d0 = K.t k := by
    intro k hk
    obtain ⟨hnf, -, hlv⟩ := fd_outer_facts hs hse heK hk
    obtain ⟨⟨d, hd, hv⟩, hl⟩ := hFat k hnf
    refine ⟨d, (hOdef d).2 ⟨hd, ?_⟩, hv⟩
    rw [hl d hd hv]
    rcases hlv with h | h <;> omega
  have hNonblockP' : ∀ k : Fin K.n, ¬ InBlock Kk e1 s e k → P'.π k = P.π k := by
    intro k hk
    exact Fin.ext (by rw [hP', hP, fd_nonblock_sfn hs hse heK hk])
  have hFixedP : ∀ k : Fin K.n, fdFixed Kk e1 k → P.π k = k ∧ P'.π k = k := by
    intro k hk
    obtain ⟨-, -, -, hsn, hnb⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have h1 : P.π k = k := Fin.ext (by rw [hP]; exact hsn)
    exact ⟨h1, by rw [hNonblockP' k hnb, h1]⟩
  have hFixedDeg : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn F (K.t k) = 0 := by
    intro k hk
    rw [hF.deg_t k, if_pos (hFixedP k hk).1]
  have hFixedG : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ∀ d ∈ K.layer g t, M.vert d ≠ K.t k := by
    intro k hk t d hd hvd
    obtain ⟨hsv, hrng, -, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have hflat := K.fd_flat hFf k (hFixedDeg k hk) (by rw [hgap, hgap, hprev, hsv])
    obtain ⟨-, -, hst⟩ := K.mem_layer.1 hd
    have e1' : f (M.face d) = c + stripVal Kk e1 k := by
      rw [show M.face d = M.cornerFace (M.σ.symm d) by
          rw [CMap.cornerFace, M.σ.apply_symm_apply],
        hflat _ (by rw [M.fd_vert_σ_symm]; exact hvd), hgap]
    have e2' : f (M.face (M.α d)) = c + stripVal Kk e1 k := by
      rw [← M.cornerFace_eq, hflat _ hvd, hgap]
    unfold IsStep at hst
    rcases hrng with h | h
    · rw [(hgform (M.face d)).1 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).1 (by rw [e2']; omega), e1', e2'] at hst
      omega
    · rw [(hgform (M.face d)).2 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).2 (by rw [e2']; omega), e1', e2'] at hst
      omega
  have hFixedNoSt : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ¬ K.Straddles g t k := by
    intro k hk t h
    obtain ⟨-, -, hfv, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    rw [hstG, hfv] at h
    unfold IsStep at h; omega
  have hBlockP' : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      InBlock Kk e1 s e (P'.π k) ∧ P'.π k ≠ k ∧ fdLevG Kk e1 s e (P'.π k) = fdLevG Kk e1 s e k := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := fd_block_sfn hs hse heK (hkn k) hk
    rw [← hP' k] at h1 h2 h3
    exact ⟨h1, fun h => h2 (congrArg Fin.val h), h3⟩
  have hBlockSt : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ t,
      K.Straddles g t k ↔ t = c + fdLevG Kk e1 s e k := by
    intro k hk t
    rw [hstG]
    exact fd_block_levG he1 he2 hs hse heK (hkn k) hk c t
  obtain ⟨L', hL'⟩ : ∃ L' : ℤ → Finset D, ∀ t d, d ∈ L' t ↔ d ∈ K.layer g t ∧ d ∉ O :=
    ⟨fun t => (K.layer g t).filter (· ∉ O), fun t d => Finset.mem_filter⟩
  have hL'α : ∀ t, ∀ d ∈ L' t, M.α d ∈ L' t := by
    intro t d hd
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    refine (hL' t _).2 ⟨K.α_mem_layer h1, fun h => h2 ?_⟩
    have := hOα _ h
    rwa [CMap.α_α'] at this
  have hL'zero : ∀ t, ∀ d ∈ L' t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 := by
    intro t d hd d0 hd0 hv
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    exact h2 (hOlayer d0 hd0 t d h1 hv)
  have hL'deg0 : ∀ t, ∀ d0 ∈ O, M.degIn (L' t) (M.vert d0) = 0 := fun t d0 hd0 =>
    M.fd_degIn_eq_zero_iff.2 fun d hd => hL'zero t d hd d0 hd0
  have hL'eq : ∀ t v, (∀ d0 ∈ O, M.vert d0 ≠ v) →
      M.degIn (L' t) v = M.degIn (K.layer g t) v := by
    intro t v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, hL']
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun hO => hv d hO h3⟩, h3⟩
  have hQex : ∀ t, ∃ Qt : Finset D,
      (∀ d ∈ Qt, ∃ a b : Fin K.n, a ≠ b ∧ M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) ∧
      (∀ a b : Fin K.n, a ≠ b → InBlock Kk e1 s e a → InBlock Kk e1 s e b →
        K.Straddles g t a → K.Straddles g t b → M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) := by
    intro t
    by_cases hex : ∃ a : Fin K.n, InBlock Kk e1 s e a ∧ K.Straddles g t a
    · obtain ⟨a, ha, hsa⟩ := hex
      obtain ⟨hbB, hba, hlv⟩ := hBlockP' a ha
      have hta : t = c + fdLevG Kk e1 s e a := (hBlockSt a ha t).1 hsa
      have hsb : K.Straddles g t (P'.π a) := (hBlockSt _ hbB t).2 (by rw [hlv]; exact hta)
      have honly : ∀ k : Fin K.n, InBlock Kk e1 s e k → K.Straddles g t k → k = a ∨ k = P'.π a := by
        intro k hk hsk
        have htk := (hBlockSt k hk t).1 hsk
        rcases fd_block_pair hs hse heK ha hk (by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by rw [h, hP']))
      have hab : K.t a ≠ K.t (P'.π a) := K.t_injective.ne hba.symm
      have hpar : ∀ v, ((M.degIn (L' t) v : ℕ) : ZMod 2) =
          (if v = K.t a then 1 else 0) + (if v = K.t (P'.π a) then 1 else 0) := by
        intro v
        by_cases hv : ∃ d0 ∈ O, M.vert d0 = v
        · obtain ⟨d0, hd0, rfl⟩ := hv
          rw [hL'deg0 t d0 hd0, if_neg (hBlockU a ha d0 hd0), if_neg (hBlockU _ hbB d0 hd0)]
          simp
        · push_neg at hv
          rw [hL'eq t v hv]
          by_cases hω : v = K.ω
          · subst hω
            rw [K.layer_deg_ω, if_neg (K.t_ne_ω a).symm, if_neg (K.t_ne_ω _).symm]
            simp
          by_cases ht : ∃ k, v = K.t k
          · obtain ⟨k, rfl⟩ := ht
            by_cases hsk : K.Straddles g t k
            · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hgLip t k).2 hsk)]
              have hkB : InBlock Kk e1 s e k := by
                rcases fd_classify (s := s) heK (hkn k) with h | h | h
                · exact h
                · obtain ⟨d0, hd0, hv0⟩ := hOuterT k h
                  exact absurd hv0 (hv d0 hd0)
                · exact absurd hsk (hFixedNoSt k h t)
              rcases honly k hkB hsk with h | h
              · rw [h, if_pos rfl, if_neg hab]; simp
              · rw [h, if_pos rfl, if_neg hab.symm]; simp
            · have hev := Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hgLip t k).1 hsk)
              rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
              have hka : k ≠ a := fun h => hsk (h ▸ hsa)
              have hkb : k ≠ P'.π a := fun h => hsk (h ▸ hsb)
              rw [if_neg (K.t_injective.ne hka), if_neg (K.t_injective.ne hkb)]
              simp
          · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
            rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hgLip t hω ht'),
              if_neg (ht' a), if_neg (ht' _)]
            simp
      obtain ⟨Qt, hQt⟩ := K.exists_simplePath (hL'α t) hab (M.fReach_of_parity (hL'α t) hab hpar)
      refine ⟨Qt, fun _ _ => ⟨a, P'.π a, hba.symm, hQt⟩, ?_⟩
      intro a' b' hne ha' hb' hsa' hsb'
      rcases honly a' ha' hsa' with h1 | h1 <;> rcases honly b' hb' hsb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hQt
      · rw [h1, h2]; exact hQt.symm
      · exact absurd (h1.trans h2.symm) hne
    · refine ⟨∅, fun d hd => by simp at hd, ?_⟩
      intro a b _ ha _ hsa _
      exact absurd ⟨a, ha, hsa⟩ hex
  choose Q hQpath hQall using hQex
  have hQL' : ∀ t, ∀ d ∈ Q t, d ∈ L' t := by
    intro t d hd
    obtain ⟨a, b, -, hp⟩ := hQpath t d hd
    exact hp.sub hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := fun t d hd => ((hL' t d).1 (hQL' t d hd)).1
  have hQO : ∀ t, ∀ d ∈ Q t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 :=
    fun t d hd => hL'zero t d (hQL' t d hd)
  obtain ⟨U, hUdef⟩ : ∃ U, U = M.layerUnion g Q := ⟨_, rfl⟩
  have hU : ∀ d, d ∈ U ↔ ∃ t, d ∈ Q t := by intro d; rw [hUdef]; exact K.mem_layerUnion hsub
  have hmemF' : ∀ d, d ∈ O ∪ U ↔ d ∈ O ∨ ∃ t, d ∈ Q t := by
    intro d; rw [Finset.mem_union, hU]
  have hF'O : ∀ d0 ∈ O, ∀ d ∈ O ∪ U, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact h
    · exact absurd hv (hQO t d ht d0 hd0)
  have hdegT : ∀ d0 ∈ O, M.degIn (O ∪ U) (M.vert d0) = M.degIn F (M.vert d0) := by
    intro d0 hd0
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hOF d (hF'O d0 hd0 d h1 h2), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_union_left _ (hOF' d0 hd0 d h1 h2), h2⟩
  have hdegU : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → M.degIn (O ∪ U) v = M.degIn U v := by
    intro v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 (hv d h1)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  have hdegQ : ∀ t, ∀ d1 ∈ Q t, M.degIn (O ∪ U) (M.vert d1) = M.degIn (Q t) (M.vert d1) := by
    intro t d1 hd1
    rw [hdegU _ (fun d0 hd0 h => hQO t d1 hd1 d0 hd0 h.symm), hUdef]
    exact K.degIn_layerUnion_eq hgLip hsub hd1
  have hdeg0 : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → (∀ t, ∀ d ∈ Q t, M.vert d ≠ v) →
      M.degIn (O ∪ U) v = 0 := by
    intro v h1 h2
    rw [hdegU v h1, hUdef]
    exact K.degIn_layerUnion_zero hsub h2
  have hFixedDeg' : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn (O ∪ U) (K.t k) = 0 := by
    intro k hk
    apply hdeg0
    · intro d0 hd0 hv
      exact (M.fd_degIn_eq_zero_iff.1 (hFixedDeg k hk)) d0 (hOF d0 hd0) hv
    · intro t d hd hv
      exact hFixedG k hk t d (hsub t hd) hv
  have hBlockPath : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      M.IsSimplePathIn (L' (c + fdLevG Kk e1 s e k)) (Q (c + fdLevG Kk e1 s e k)) (K.t k)
        (K.t (P'.π k)) := by
    intro k hk
    obtain ⟨hbB, hne, hlv⟩ := hBlockP' k hk
    exact hQall _ k (P'.π k) hne.symm hk hbB ((hBlockSt k hk _).2 rfl)
      ((hBlockSt _ hbB _).2 (by rw [hlv]))
  refine ⟨O ∪ U, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact Finset.mem_union_left _ (hOα d h)
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact (hmemF' _).2 (Or.inr ⟨t, hp.α_mem d ht⟩)
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact hF.avoid d (hOF d h)
    · exact (K.mem_layer.1 (hsub t ht)).1
  ·
    intro v
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_le _
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      exact M.fd_path_deg_le hp _
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  ·
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · have hne := (hBlockP' i hb).2.1
      have hp := hBlockPath i hb
      have hpos : 0 < M.degIn (Q (c + fdLevG Kk e1 s e i)) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [if_neg hne, ← hd.2, hdegQ _ d hd.1, hd.2, hp.deg_x]
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1, ← hv, hdegT d0 hd0, hv]
      exact hF.deg_t i
    · rw [(hFixedP i hx).2, if_pos rfl]
      exact hFixedDeg' i hx
  ·
    intro v hv
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_ne_one _ hv
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      rcases hp.deg_mid _ (hv a) (hv b) with h | h <;> omega
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  ·
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · exact M.fReach_mono (fun d hd => (hmemF' d).2 (Or.inr ⟨_, hd⟩)) (hBlockPath i hb).reach
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1]
      have := hF.conn i
      rw [← hv] at this ⊢
      exact M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d0 hd0 _ this).1
    · rw [(hFixedP i hx).2]; exact Relation.ReflTransGen.refl
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · obtain ⟨i, hi⟩ := hF.noCycle d (hOF d h)
      exact ⟨i, M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d h _ hi).1⟩
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact ⟨a, M.fReach_mono (fun x hx => (hmemF' x).2 (Or.inr ⟨t, hx⟩)) (hp.conn d ht)⟩
  ·
    intro j hj d
    rcases fd_classify (s := s) heK (hkn j) with hb | ho | hx
    · exact absurd hb hj
    · obtain ⟨d0, hd0, hv⟩ := hOuterT j ho
      rw [← hv]
      constructor
      · rintro ⟨hdF, hr⟩
        obtain ⟨hr', hall⟩ := hreachO d0 hd0 _ hr
        exact ⟨Finset.mem_union_left _ (hall d hdF rfl),
          M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) hr'⟩
      · rintro ⟨hdF', hr⟩
        have hstep : ∀ d' ∈ O ∪ U, (∀ x ∈ O ∪ U, M.vert x = M.vert d' → x ∈ O) →
            d' ∈ F ∧ (∀ x ∈ O ∪ U, M.vert x = M.head d' → x ∈ O) := by
          intro d' hd' hI
          exact ⟨hOF d' (hI d' hd' rfl),
            fun x hx hvx => hF'O (M.α d') (hOα d' (hI d' hd' rfl)) x hx hvx⟩
        obtain ⟨hr', hI⟩ := M.fd_fReach_restrict (fun w => ∀ x ∈ O ∪ U, M.vert x = w → x ∈ O)
          hstep (fun x hx hvx => hF'O d0 hd0 x hx hvx) hr
        exact ⟨hOF d (hI d hdF' rfl), hr'⟩
    · have h0F := hFixedDeg j hx
      have h0F' := hFixedDeg' j hx
      constructor
      · rintro ⟨hdF, hr⟩
        exact absurd (M.fd_eq_of_fReach h0F hr) ((M.fd_degIn_eq_zero_iff.1 h0F) d hdF)
      · rintro ⟨hdF', hr⟩
        exact absurd (M.fd_eq_of_fReach h0F' hr) ((M.fd_degIn_eq_zero_iff.1 h0F') d hdF')
end Disc
end GNW
end

-- === MOD 152: GNW.TorusFoldDisc ===
section
open Equiv Function
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) :=
  K.fd_exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c hgap hFf hdist
theorem exists_fold_tutte {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  obtain ⟨F', hF', hsame⟩ := K.exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c
    hgap hFf hdist
  exact K.cor3 he1 he2 hs hse heK hn P P' hP hP' F F' hF hF' hsame
end Disc
end GNW
end

-- === MOD 154: GNW.TorusFoldGlue ===
section
open Equiv Function
namespace GNW
namespace Disc
open SimpleGraph
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem isHamiltonian_of_glue {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : M.Vertex → V) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hspan : K.Spans F)
    (hedge : ∀ d, K.IsDiscDart d → G.Adj (p (M.vert d)) (p (M.head d)))
    (hinj : ∀ d d', K.IsDiscDart d → K.IsDiscDart d' → p (M.vert d) = p (M.vert d') →
      p (M.head d) = p (M.head d') → d = d')
    (hsurj : ∀ x : V, ∃ v, v ≠ K.ω ∧ p v = x)
    (hint : ∀ v w, v ≠ K.ω → w ≠ K.ω → v ≠ w → p v = p w → ∃ i, v = K.t i)
    (hdeg : ∀ i : Fin K.n,
      (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i) ∧ P.π j ≠ j).card = 2)
    (hconn : ∀ i j : Fin K.n,
      Relation.ReflTransGen (fun a b : Fin K.n => P.π a = b ∨ p (K.t a) = p (K.t b)) i j) :
    G.IsHamiltonian := by
  classical
  have hdisc : ∀ d ∈ F, K.IsDiscDart d := fun d hd =>
    ⟨hF.avoid d hd, hF.avoid (M.α d) (hF.α_mem d hd)⟩
  set rel : V → V → Prop := fun x y => ∃ d ∈ F, p (M.vert d) = x ∧ p (M.head d) = y with hrel
  set H : SimpleGraph V := SimpleGraph.fromRel rel with hH
  have hrel_symm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact ⟨M.α d, hF.α_mem d hd, rfl, by simp [CMap.head]⟩
  have hrel_ne : ∀ x y, rel x y → x ≠ y := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact (hedge d (hdisc d hd)).ne
  have hadj : ∀ x y, H.Adj x y ↔ rel x y := by
    intro x y
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact hrel_symm _ _ h
    · intro h
      exact ⟨hrel_ne _ _ h, Or.inl h⟩
  have hHG : H ≤ G := by
    intro x y h
    obtain ⟨d, hd, rfl, rfl⟩ := (hadj x y).1 h
    exact hedge d (hdisc d hd)
  have hdeg_ω : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.degIn F v = 2 := by
    intro v hv hvt
    have hsel := hspan v hv
    have h0 : M.degIn F v ≠ 0 := by
      rcases hsel with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h1 := hF.deg_ne_one v hvt
    have h2 := hF.deg_le v
    omega
  have hcard2 : ∀ x : V, (F.filter fun d => p (M.vert d) = x).card = 2 := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    by_cases ht : ∃ i, v₀ = K.t i
    · obtain ⟨i, rfl⟩ := ht
      have hsplit : (F.filter fun d => p (M.vert d) = p (K.t i)) =
          (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)).biUnion
            fun j => F.filter fun d => M.vert d = K.t j := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hd, hpd⟩
          have hvd : M.vert d ≠ K.ω := hF.avoid d hd
          by_cases heq : M.vert d = K.t i
          · exact ⟨i, rfl, hd, heq⟩
          · obtain ⟨j, hj⟩ := hint (M.vert d) (K.t i) hvd (K.t_ne_ω i) heq hpd
            exact ⟨j, by rw [← hj]; exact hpd, hd, hj⟩
        · rintro ⟨j, hj, hd, hvd⟩
          exact ⟨hd, by rw [hvd]; exact hj⟩
      rw [hsplit, Finset.card_biUnion]
      · have : ∀ j ∈ (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)),
            (F.filter fun d => M.vert d = K.t j).card = if P.π j = j then 0 else 1 := by
          intro j _
          have := hF.deg_t j
          rw [CMap.degIn_eq_card] at this
          exact this
        rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter]
        rw [← hdeg i]
      · intro j _ j' _ hjj'
        rw [Function.onFun, Finset.disjoint_left]
        intro d hd hd'
        rw [Finset.mem_filter] at hd hd'
        exact hjj' (K.t_injective (hd.2.symm.trans hd'.2))
    · simp only [not_exists] at ht
      have hsame : (F.filter fun d => p (M.vert d) = p v₀) = F.filter fun d => M.vert d = v₀ := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, hpd⟩
          refine ⟨hd, ?_⟩
          by_contra hne
          obtain ⟨i, hi⟩ := hint v₀ (M.vert d) hv₀ (hF.avoid d hd) (Ne.symm hne) hpd.symm
          exact ht i hi
        · rintro ⟨hd, rfl⟩
          exact ⟨hd, rfl⟩
      rw [hsame]
      exact hdeg_ω v₀ hv₀ ht
  have h2 : ∀ x, (H.neighborSet x).ncard = 2 := by
    intro x
    have hset : H.neighborSet x =
        (((F.filter fun d => p (M.vert d) = x).image fun d => p (M.head d) : Finset V) : Set V) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, hadj]
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        exact ⟨d, ⟨hd, h1⟩, h2⟩
      · rintro ⟨d, ⟨hd, h1⟩, h2⟩
        exact ⟨d, hd, h1, h2⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, hcard2]
    intro d hd d' hd' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd hd'
    exact hinj d d' (hdisc d hd.1) (hdisc d' hd'.1) (hd.2.trans hd'.2.symm) heq
  have hreachF : ∀ u w, M.FReach F u w → H.Reachable (p u) (p w) := by
    intro u w h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := hst
      exact ih.trans ((hadj _ _).2 ⟨d, hd, rfl, rfl⟩).reachable
  have hreachT : ∀ i j : Fin K.n, H.Reachable (p (K.t i)) (p (K.t j)) := by
    intro i j
    induction hconn i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      rename_i b c _
      rcases hst with h | h
      · rw [← h]; exact ih.trans (hreachF _ _ (hF.conn b))
      · rw [← h]; exact ih
  have i0 : Fin K.n := ⟨0, K.n_pos⟩
  have hbase : ∀ x, H.Reachable x (p (K.t i0)) := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    rcases hspan v₀ hv₀ with h | ⟨i, rfl⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter] at hd
      obtain ⟨i, hi⟩ := hF.noCycle d hd.1
      rw [hd.2] at hi
      exact (hreachF _ _ hi).trans (hreachT i i0)
    · exact hreachT i i0
  have hconnH : H.Connected := by
    have : Nonempty V := ⟨p (K.t i0)⟩
    exact SimpleGraph.Connected.mk fun x y => (hbase x).trans (hbase y).symm
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH
end Disc
end GNW
namespace GNW
theorem stripFold_conn {β : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (H1 : ∀ (i : ℕ) (hi1 : i - 1 < n) (hi2 : 2 * Kk + e1 - i < n), s ≤ i → i ≤ e →
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        ⟨2 * Kk + e1 - i, hi2⟩ ⟨i - 1, hi1⟩)
    (H2 : ∀ a : Fin n, ∃ (i : ℕ) (hi1 : i - 1 < n), s ≤ i ∧ i ≤ e ∧
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        a ⟨i - 1, hi1⟩) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  set R : Fin n → Fin n → Prop := fun a b => P'.π a = b ∨ π a = π b with hR
  have hRsymm : ∀ a b, R a b → R b a := by
    rintro a b (h | h)
    · left; rw [← h, P'.invol]
    · right; exact h.symm
  have hsymm : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hRsymm _ _ hbc) ih
  have hout : ∀ a b, Relation.ReflTransGen
      (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b) a b →
      Relation.ReflTransGen R a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with ⟨-, h⟩ | h
      · exact Or.inl h
      · exact Or.inr h
  have hlt : ∀ i, 1 ≤ i → i ≤ Kk → i - 1 < n := fun i h1 h2 => by omega
  have hlt' : ∀ i, 1 ≤ i → i ≤ Kk → 2 * Kk + e1 - i < n := fun i h1 h2 => by omega
  set p : ℕ → Fin n := fun i => if h : i - 1 < n then ⟨i - 1, h⟩ else ⟨0, by omega⟩ with hp
  have hpi : ∀ i (h : i - 1 < n), p i = ⟨i - 1, h⟩ := fun i h => by simp [hp, h]
  have hblock : ∀ i, s ≤ i → i ≤ e → Relation.ReflTransGen R (p i) (p s) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro his hie
      by_cases h0 : i = s
      · subst h0; exact Relation.ReflTransGen.refl
      by_cases h1 : i = s + 1
      · subst h1
        refine Relation.ReflTransGen.single (Or.inl ?_)
        apply Fin.ext
        rw [hpi (s + 1) (hlt (s + 1) (by omega) (by omega)), hpi s (hlt s hs (by omega)), hP']
        unfold stripFoldNat
        simp only
        split_ifs <;> omega
      ·
        have hq : P'.π (p i) = ⟨2 * Kk + e1 - (i - 2), hlt' (i - 2) (by omega) (by omega)⟩ := by
          apply Fin.ext
          rw [hpi i (hlt i (by omega) (by omega)), hP']
          unfold stripFoldNat
          simp only
          split_ifs <;> omega
        have h2 := H1 (i - 2) (hlt (i - 2) (by omega) (by omega)) (hlt' (i - 2) (by omega) (by omega))
          (by omega) (by omega)
        have h3 : Relation.ReflTransGen R (p i) (p (i - 2)) := by
          refine Relation.ReflTransGen.head (Or.inl hq) ?_
          rw [hpi (i - 2) (hlt (i - 2) (by omega) (by omega))]
          exact hout _ _ h2
        exact h3.trans (ih (i - 2) (by omega) (by omega) (by omega))
  have hall : ∀ a, Relation.ReflTransGen R a (p s) := by
    intro a
    obtain ⟨i, hi1, his, hie, ha⟩ := H2 a
    have := hblock i his hie
    rw [hpi i hi1] at this
    exact (hout _ _ ha).trans this
  intro a b
  exact (hall a).trans (hsymm _ _ (hall b))
end GNW
end

-- === MOD 155: GNW.TorusFoldCyc ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace FoldCyc
open FamHeight
lemma vert_of_mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {d : D}
    (hd : d ∈ S.sector i) : M.vert d = M.vert (S.inC i) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact vert_pow _ _
lemma mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {j : ℕ} (hj : j < S.sectorLen i) :
    (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i :=
  Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
lemma sum_ind_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) ≤ 1 := by
  calc ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0)
      = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
    _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card fun d hd => by
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.2, vert_of_mem_sector S i hd.1⟩
    _ ≤ 1 := by exact_mod_cast hA.out_le _
lemma sum_flow_eq (A : Finset D) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) -
      ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) := by
  unfold flow
  rw [Finset.sum_sub_distrib]
lemma sector_flow_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
  rw [sum_flow_eq]
  have h1 := sum_ind_le_one hA S i
  have h2 : 0 ≤ ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  linarith
lemma α_not_mem_of_sector {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) {d : D} (hd : d ∈ S.sector i) :
    M.α d ∉ A := by
  intro hαd
  rw [sum_flow_eq] at h1
  have h2 := sum_ind_le_one hA S i
  have h3 : (if M.α d ∈ A then (1 : ℤ) else 0) ≤
      ∑ x ∈ S.sector i, (if M.α x ∈ A then (1 : ℤ) else 0) :=
    Finset.single_le_sum (f := fun x => if M.α x ∈ A then (1 : ℤ) else 0)
      (fun x _ => by split_ifs <;> norm_num) hd
  simp only [hαd, ↓reduceIte] at h3
  linarith
lemma exists_mem_sector {A : Finset D} {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1))
    (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) : ∃ d ∈ S.sector i, d ∈ A := by
  by_contra hne
  have h0 : ∑ d ∈ S.sector i, M.flow A d ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    have : d ∉ A := fun hdA => hne ⟨d, hd, hdA⟩
    unfold flow
    simp only [this, ↓reduceIte]
    split_ifs <;> norm_num
  linarith
end FoldCyc
open FoldCyc FamHeight
theorem sector_flow_eq_one (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = 1 := by
  have hcr := hτ.1 n S A hA.balanced
  unfold VFCurve.crossing at hcr
  rw [← hSA] at hcr
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ∑ d ∈ S.sector j, M.flow A d :=
    fun j _ => sub_nonneg.2 (sector_flow_le_one hA S j)
  have h0 : ∑ j, (1 - ∑ d ∈ S.sector j, M.flow A d) = 0 := by
    rw [Finset.sum_sub_distrib, hcr]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 h0 i (Finset.mem_univ _)
  linarith
theorem exists_mem_vertex (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∃ d ∈ A, M.vert d = S.vertex i := by
  obtain ⟨d, hd, hdA⟩ := exists_mem_sector S i (sector_flow_eq_one hτ hA S hSA i)
  exact ⟨d, hdA, vert_of_mem_sector S i hd⟩
theorem dvd_sub_of_mem_cyc (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ} (hk : (M.famCycles A).card = k) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {C : Finset D} (hC : C ∈ M.famCycles A) {i j : Fin (n + 1)}
    (hi : ∃ d ∈ C, M.vert d = S.vertex i) (hj : ∃ d ∈ C, M.vert d = S.vertex j) :
    (k : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
  classical
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hC
  have hCf : M.IsFamily C := hCcyc.isFamily
  have hclsA : τ.cls A = k • a := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
  have hdetA : ∀ w, det (τ.cls A) w = (k : ℤ) * det (τ.cls C) w := by
    intro w
    rw [hclsA, hcyc C hC]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨hgA, hσA, hshA⟩ := exists_height hτ A hA.balanced
  obtain ⟨hgC, hσC, hshC⟩ := exists_height hτ C hCf.balanced
  obtain ⟨PA, hPA⟩ : ∃ P : D → ℤ, ∀ d, P d = hgA (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : D → ℤ, ∀ d, P d = hgC (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPAσ : ∀ x, PA (M.σ x) = PA x + M.flow A x := by
    intro x; rw [hPA, hPA]; exact hgt_σ hσA x
  have hPCσ : ∀ x, PC (M.σ x) = PC x + M.flow C x := by
    intro x; rw [hPC, hPC]; exact hgt_σ hσC x
  have hPAφ : ∀ d, PA d = PA (M.σ (M.α d)) + det (τ.cls A) (τ.ω d) := by
    intro d; rw [hPA, hPA]; exact hgt_φ hshA d
  have hPCφ : ∀ d, PC d = PC (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hPC, hPC]; exact hgt_φ hshC d
  obtain ⟨f, hfdef⟩ : ∃ f : D → ℤ, ∀ x, f x = M.flow A x - (k : ℤ) * M.flow C x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D → ℤ, ∀ d, Ψ d = PA d - (k : ℤ) * PC d := ⟨_, fun _ => rfl⟩
  have hΨσ : ∀ x, Ψ (M.σ x) = Ψ x + f x := by
    intro x; rw [hΨ, hΨ, hPAσ, hPCσ, hfdef]; ring
  have hΨφ : ∀ d, Ψ (M.φ d) = Ψ d := by
    intro d
    have e1 := hPAφ d
    have e2 := hPCφ d
    rw [hdetA] at e1
    rw [hΨ, hΨ, M.φ_apply]
    linear_combination -e1 + (k : ℤ) * e2
  have hΨface : ∀ x y, M.face x = M.face y → Ψ x = Ψ y := fun x y h =>
    sameCycle_const hΨφ ((M.face_eq_iff x y).1 h)
  have hΨnext : ∀ d ∈ C, Ψ (M.famNext C d) = Ψ d := by
    intro d hd
    have e1 := walk hA hPAσ (hCA hd)
    have e2 := walk hCf hPCσ hd
    have e3 := hA.famNext_of_subset hCf hCA hd
    rw [← hΨφ d, M.φ_apply, hΨ, hΨ, e2, e3, e1]
  obtain ⟨d₀, hd₀C, hd₀v⟩ := hi
  have hΨC : ∀ d ∈ C, Ψ d = Ψ d₀ := by
    intro d hd
    obtain ⟨t, rfl⟩ := hCcyc.exists_iterate hd₀C hd
    clear hd
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hΨnext _ (hCf.famNext_iterate_mem hd₀C t), ih]
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : D → ℤ, ∀ c, Φ c = Ψ (M.σ c) := ⟨_, fun _ => rfl⟩
  have hΦ : ∀ c, Φ (M.σ c) = Φ c + f (M.σ c) := by
    intro c; rw [hΦdef, hΦdef, hΨσ]
  have hsec : ∀ i, Φ (S.outC i) = Φ (S.inC i) + ∑ d ∈ S.sector i, f d := by
    intro i
    rw [S.sum_sector f i, ← S.pow_sectorLen i, potential_pow' hΦ]
  have hstep : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC (i + 1)) - Φ (S.inC i) - 1 := by
    intro i
    have e1 : Φ (S.outC i) = Φ (S.inC (i + 1)) := by
      rw [hΦdef, hΦdef]
      exact hΨface _ _ (S.same_face i)
    have e2 := hsec i
    have e3 : ∑ d ∈ S.sector i, f d =
        ∑ d ∈ S.sector i, M.flow A d - (k : ℤ) * ∑ d ∈ S.sector i, M.flow C d := by
      simp only [hfdef]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sector_flow_eq_one hτ hA S hSA i] at e3
    refine ⟨-∑ d ∈ S.sector i, M.flow C d, ?_⟩
    rw [← e1, e2, e3]
    ring
  have hind : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC i) - Φ (S.inC 0) - ((i : ℕ) : ℤ) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h1 := hstep i.castSucc
      rw [Fin.coeSucc_eq_succ] at h1
      have h2 := dvd_add h1 ih
      rwa [show (Φ (S.inC i.succ) - Φ (S.inC i.castSucc) - 1) +
            (Φ (S.inC i.castSucc) - Φ (S.inC 0) - ((i.castSucc : ℕ) : ℤ)) =
            Φ (S.inC i.succ) - Φ (S.inC 0) - ((i.succ : ℕ) : ℤ) by
          simp only [Fin.val_succ, Fin.val_castSucc]
          push_cast
          ring] at h2
  have hon : ∀ i : Fin (n + 1), (∃ d ∈ C, M.vert d = S.vertex i) → Φ (S.inC i) = Ψ d₀ := by
    rintro i ⟨o, hoC, hov⟩
    have hs1 := sector_flow_eq_one hτ hA S hSA i
    obtain ⟨o', ho'sec, ho'A⟩ := exists_mem_sector S i hs1
    have hoo' : o' = o :=
      hA.out_unique ho'A (hCA hoC) ((vert_of_mem_sector S i ho'sec).trans hov.symm)
    have ho'C : o' ∈ C := hoo' ▸ hoC
    obtain ⟨r, hr, hro⟩ := Finset.mem_image.1 ho'sec
    have hrm : r < S.sectorLen i := Finset.mem_range.1 hr
    have hex : ∃ r, (M.σ ^ (r + 1)) (S.inC i) = o' := ⟨r, hro⟩
    have hr₀spec : (M.σ ^ (Nat.find hex + 1)) (S.inC i) = o' := Nat.find_spec hex
    have hr₀le : Nat.find hex ≤ r := Nat.find_min' hex hro
    have hz : ∀ j ∈ Finset.range (Nat.find hex), f ((M.σ ^ (j + 1)) (S.inC i)) = 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hxsec : (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i := mem_sector S i (by omega)
      have hαx : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ A := α_not_mem_of_sector hA S i hs1 hxsec
      have hxo : (M.σ ^ (j + 1)) (S.inC i) ≠ o' := Nat.find_min hex hj'
      have hxA : (M.σ ^ (j + 1)) (S.inC i) ∉ A := fun hxA => hxo (hA.out_unique hxA ho'A
        ((vert_of_mem_sector S i hxsec).trans (vert_of_mem_sector S i ho'sec).symm))
      have hxC : (M.σ ^ (j + 1)) (S.inC i) ∉ C := fun h => hxA (hCA h)
      have hαxC : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ C := fun h => hαx (hCA h)
      rw [hfdef]
      simp [flow, hxA, hαx, hxC, hαxC]
    have hfo : f o' = 1 - k := by
      rw [hfdef]
      simp [flow, ho'A, hA.α_not_mem _ ho'A, ho'C, hCf.α_not_mem _ ho'C]
    have e1 := potential_pow' hΦ (Nat.find hex + 1) (S.inC i)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero hz, hr₀spec, hfo] at e1
    have e2 : Φ o' = Ψ o' + f o' := by rw [hΦdef, hΨσ]
    rw [hfo] at e2
    rw [← hΨC o' ho'C]
    linarith
  have hYi := hon i ⟨d₀, hd₀C, hd₀v⟩
  have hYj := hon j hj
  have h := dvd_sub (hind j) (hind i)
  rw [hYi, hYj] at h
  rwa [show (Ψ d₀ - Φ (S.inC 0) - ((j : ℕ) : ℤ)) - (Ψ d₀ - Φ (S.inC 0) - ((i : ℕ) : ℤ)) =
      (i : ℤ) - (j : ℤ) by ring] at h
end GNW.CMap.TorusCoords
end

-- === MOD 157: GNW.TorusFoldCut ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
theorem sum_smul_eq_neg_sum_pot (M' : CMap D) (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M'.α d) = -ω d)
    (c : D → ℤ) (g : M'.Face → ℤ)
    (hg : ∀ e, g (M'.face (M'.α e)) = g (M'.face e) + (c e - c (M'.α e))) :
    ∑ d, c d • ω d = -∑ d, g (M'.face d) • ω d := by
  set X := ∑ d, c d • ω d with hX
  set Y := ∑ d, g (M'.face d) • ω d with hY
  have hcα : ∑ d, c (M'.α d) • ω d = -X := by
    rw [← Equiv.sum_comp M'.α (fun d => c (M'.α d) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hX]
  have hgα : ∑ d, g (M'.face (M'.α d)) • ω d = -Y := by
    rw [← Equiv.sum_comp M'.α (fun d => g (M'.face (M'.α d)) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hY]
  have h1 : ∑ d, (c d - c (M'.α d)) • ω d = X + X := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcα, ← hX, sub_neg_eq_add]
  have h2 : ∑ d, (c d - c (M'.α d)) • ω d = -Y - Y := by
    have e : ∀ d, (c d - c (M'.α d)) = g (M'.face (M'.α d)) - g (M'.face d) := fun d => by
      rw [hg]; ring
    simp only [e, sub_smul, Finset.sum_sub_distrib, hgα, ← hY]
  have h3 : X + X = -Y - Y := h1.symm.trans h2
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg] at h4 h5
  exact Prod.ext (by simp only [Prod.fst_neg]; linarith) (by simp only [Prod.snd_neg]; linarith)
namespace VFCurve
variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)
theorem sum_pot_smul_ω_cut (τ : M.TorusCoords) (hS : S.IsSimple) (g : S.cut.Face → ℤ) :
    ∑ d, g (S.cut.face d) • τ.ω d =
      (g (S.cut.cornerFace (S.inC 0)) - g (S.cut.cornerFace (S.outC 0))) • τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  set Hin := S.cut.cornerFace (S.inC 0) with hHin
  set Hout := S.cut.cornerFace (S.outC 0) with hHout
  have hsplit : ∀ d, τ.ω d = (G (S.cut.φ d) - G d) - (G (S.cut.φ d) - G (M.φ d)) := by
    intro d; rw [hG]; abel
  have htel : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    have : ∑ d, g (S.cut.face d) • G (S.cut.φ d) = ∑ d, g (S.cut.face d) • G d := by
      rw [← Equiv.sum_comp S.cut.φ (fun d => g (S.cut.face d) • G d)]
      simp only [S.cut.face_φ]
    rw [this, sub_self]
  set T1 : Finset D := Finset.univ.image fun i => M.α (S.inC i) with hT1
  set T2 : Finset D := Finset.univ.image fun i => M.α (S.outC i) with hT2
  have hinj1 : Injective fun i => M.α (S.inC i) :=
    fun i j h => inC_injective hS (M.α.injective h)
  have hinj2 : Injective fun i => M.α (S.outC i) :=
    fun i j h => outC_injective hS (M.α.injective h)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    exact inC_ne_outC hS i j (M.α.injective hj).symm
  have hzero : ∀ d ∉ T1 ∪ T2, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) = 0 := by
    intro d hd
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      constructor
      · intro h
        apply hd
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
      · intro h
        apply hd
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
    rw [cut_φ_of_ne hne, sub_self, smul_zero]
  have hface_in : ∀ i, S.cut.face (M.α (S.inC i)) = Hin := by
    intro i
    rw [hHin, ← cut_α S, ← cornerFace_eq, cut_cornerFace_inC hS i 0]
  have hface_out : ∀ i, S.cut.face (M.α (S.outC i)) = Hout := by
    intro i
    rw [hHout, ← cut_α S, ← cornerFace_eq, cut_cornerFace_outC hS i 0]
  have hcorr : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) =
      (g Hin - g Hout) • ∑ i, (G (M.σ (S.outC i)) - G (M.σ (S.inC i))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T1 ∪ T2)) (fun d _ hd => hzero d hd),
      Finset.sum_union hdisj, hT1, hT2, Finset.sum_image (fun i _ j _ h => hinj1 h),
      Finset.sum_image (fun i _ j _ h => hinj2 h)]
    simp only [hface_in, hface_out, cut_φ_α_inC hS, cut_φ_α_outC hS, M.φ_apply, M.α_α']
    try rw [Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, ← neg_sub (G (M.σ (S.outC i))) (G (M.σ (S.inC i))), smul_neg]
    abel
  have hcls := τ.curveCls_eq_sumG' S hG
  calc ∑ d, g (S.cut.face d) • τ.ω d
      = ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) -
          ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [← smul_sub, ← hsplit]
    _ = (g Hin - g Hout) • τ.curveCls S := by
        rw [htel, hcorr, zero_sub, hcls, ← smul_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [neg_sub]
theorem pairN_eq_of_cut_pot (τ : M.TorusCoords) (hS : S.IsSimple) (c : D → ℤ)
    (g : S.cut.Face → ℤ) (hg : ∀ e, g (S.cut.face (M.α e)) = g (S.cut.face e) + M.flowN c e) :
    τ.pairN c =
      (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0))) • τ.curveCls S := by
  unfold TorusCoords.pairN
  rw [sum_smul_eq_neg_sum_pot S.cut τ.ω (fun d => τ.ω_α d) c g (fun e => hg e),
    sum_pot_smul_ω_cut S τ hS g, ← neg_smul, neg_sub]
end VFCurve
end CMap
end GNW
end

-- === MOD 158: GNW.TorusFoldHA ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma ha_exists_high (d : D) (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ M.vert (CD.c (-j)) = M.vert d := by
  obtain ⟨d', hd'v, hd'H⟩ := CD.high_ex d hd
  have hs' : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
  obtain ⟨j, hj⟩ := CD.split d' hs'
  refine ⟨j, ?_, (CA.vert_eq_of_disc_vert_eq hj).symm.trans hd'v⟩
  by_contra hjK
  push_neg at hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h1 | h1
  · exact (CD.mixed j (Or.inl ⟨hjK, h1⟩) d' hj).1 hd'H
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h2 | h2
  · exact CylArc.lk_not_high_low hs' hd'H (CD.low j h1 h2 d' hj)
  · exact (CD.mixed j (Or.inr h2) d' hj).1 hd'H
public def haAK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩
lemma mem_haAK_inl {A : Finset D} {z : D} : Sum.inl z ∈ CD.haAK A ↔ z ∈ A ∨ M.α z ∈ A := by
  simp only [haAK, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk, Sum.inl.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨a, ha, rfl⟩
    · exact Or.inl hw
    · right; rw [M.α_α']; exact ha
  · rintro (h | h)
    · exact ⟨z, Or.inl h, rfl⟩
    · exact ⟨z, Or.inr ⟨M.α z, h, M.α_α' z⟩, rfl⟩
lemma exists_inl_of_mem_haAK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)}
    (hx : x ∈ CD.haAK A) : ∃ z, x = Sum.inl z := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
  exact ⟨z, rfl⟩
end CylDisc
namespace CylArc
variable (CA : CylArc S)
public def haOut (A : Finset D) (d0 : D) : Finset D := A.filter fun z => CA.disc.vert z = CA.disc.vert d0
public def haIn (A : Finset D) (d0 : D) : Finset D :=
  A.filter fun e => CA.disc.vert (M.α e) = CA.disc.vert d0
variable {CA}
lemma ha_cnt_not_split {A : Finset D} (hA : M.IsFamily A) {d0 : D} (h0 : ¬ CA.Split d0) :
    (CA.haOut A d0).card = (CA.haIn A d0).card ∧ (CA.haOut A d0).card ≤ 1 := by
  have e1 : CA.haOut A d0 = A.filter fun z => M.vert z = M.vert d0 := by
    unfold haOut
    exact Finset.filter_congr fun z _ => CylArc.lk_disc_vert_iff_of_not_split h0 z
  have e2 : CA.haIn A d0 = A.filter fun e => M.head e = M.vert d0 := by
    unfold haIn
    exact Finset.filter_congr fun e _ => CylArc.lk_disc_vert_iff_of_not_split h0 (M.α e)
  rw [e1, e2]
  exact ⟨(hA.in_eq_out _).symm, hA.out_le _⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma ha_deg {A : Finset D} (hA : M.IsFamily A) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).card + (CA.haIn A d0).card := by
  classical
  have e : (CD.haAK A).filter (fun x => (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (CA.haIn A d0).image (fun e => Sum.inl (M.α e)) := by
    ext x
    rcases x with z | p
    · rw [Finset.mem_filter, mem_haAK_inl, lk_vert_inl, Finset.mem_union, Finset.mem_map,
        Finset.mem_image]
      simp only [CylArc.haOut, CylArc.haIn, Finset.mem_filter, Function.Embedding.coeFn_mk, Sum.inl.injEq]
      constructor
      · rintro ⟨hz | hz, hv⟩
        · exact Or.inl ⟨z, ⟨hz, hv⟩, rfl⟩
        · refine Or.inr ⟨M.α z, ⟨hz, ?_⟩, M.α_α' z⟩
          rw [M.α_α']; exact hv
      · rintro (⟨w, ⟨hw, hv⟩, rfl⟩ | ⟨w, ⟨hw, hv⟩, rfl⟩)
        · exact ⟨Or.inl hw, hv⟩
        · refine ⟨Or.inr ?_, hv⟩
          rw [M.α_α']; exact hw
    · rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_image]
      simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false,
        iff_false, not_and]
      intro hx
      obtain ⟨z, hz⟩ := CD.exists_inl_of_mem_haAK hx
      cases hz
  have hdisj : Disjoint ((CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((CA.haIn A d0).image
        (fun e => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hx'
    simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at hwz
    subst hwz
    exact hA.α_not_mem w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hz).1
  have hinj : Injective (fun e : D => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool))) :=
    fun a b h => M.α.injective (Sum.inl_injective h)
  show ((CD.haAK A).filter _).card = _
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_image_of_injective _ hinj]
lemma ha_cnt_term {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d0 : D}
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j))) :
    (CA.haOut A d0).card + (CA.haIn A d0).card = if CD.pairing.π j = j then 0 else 1 := by
  classical
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  have h0 : CA.Split d0 := CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))
  have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
  have hfix := CD.pairing_fix_iff' j
  have hjlt := j.isLt
  have hn := CD.hn
  rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
  ·
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
      (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
    have hout : CA.haOut A d0 = {d1} := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, hzv⟩
        exact hA.out_unique hzA hd1A ((CA.vert_eq_of_disc_vert_eq hzv).trans hd1v.symm)
      · rintro rfl
        exact ⟨hd1A, hd1⟩
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      have hh := CD.high j hjH (M.α e) (hev.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hev.symm h0) hh (hLo heA)
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
  ·
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inl ⟨hjH, hjM⟩)
    rw [hout, hin, if_pos hf]
    simp
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
  ·
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
    have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
      (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      have hl := CD.low j hjM hjL z (hzv.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hzv.symm h0) (hHi hzA) hl
    have hin : CA.haIn A d0 = {e1} := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heA, hev⟩
        exact hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)
      · rintro rfl
        exact ⟨he1A, he1⟩
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  ·
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inr hjL) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inr hjL)
    rw [hout, hin, if_pos hf]
    simp
lemma ha_two_cases {α : Type*} {x y a b k : α} (hab : a ≠ b) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hk : k = x ∨ k = y) : k = a ∨ k = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all
lemma ha_svNat_eq {K e1 : ℕ} (he1 : e1 ≤ 1) (j : ℕ) : (svNat K e1 j : ℤ) = stripVal K e1 j := by
  unfold svNat stripVal
  split_ifs <;> omega
theorem ha_main {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hmeet : ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w)) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.haAK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.haAK A) := by
  classical
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  have ht : ∀ i : Fin (CD.K hMs hZ).n, (CD.K hMs hZ).t i =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
    intro i
    show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
    rw [htD, head, addApex_α_inr, Bool.not_true]
    exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.val_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) %
        (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  have hP : ∀ i, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    refine ⟨β - u, (hstr _ _).2 ?_, (hstr _ _).2 ?_⟩
    · rw [sub_sub_cancel]; exact hu1
    · rw [sub_sub_cancel]; exact hu2
  have hflowA : ∀ z : D,
      (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) (Sum.inl z) = M.flow A z := by
    intro z
    show ind (CD.lkA A) (Sum.inl z) - ind (CD.lkA A) (Sum.inl (M.α z)) =
      (if z ∈ A then 1 else 0) - (if M.α z ∈ A then 1 else 0)
    simp only [CMap.ind, mem_lkA_inl]
  have hfz : ∀ z : D, -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z := by
    intro z
    have h := hb (Sum.inl z)
    rw [hflowA] at h
    have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
    rw [hα] at h
    linarith
  have hvω : ∀ z : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl z) ≠ (CD.K hMs hZ).ω :=
    fun z h => CD.lk_vert_inr_true 0 z h.symm
  have hkey : ∀ u t : ℤ, (u ≠ u + t ↔ t ≠ 0) := by
    intro u t
    constructor
    · intro h h'; apply h; omega
    · intro h h'; apply h; omega
  have hFf : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
      (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
      (x ∈ CD.haAK A ↔ -b ((CA.disc.addApex CD.m' CD.c).face x) ≠
        -b ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x))) := by
    intro x hx1 hx2
    rcases x with z | ⟨i, _ | _⟩
    · rw [mem_haAK_inl]
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, hfz z, hkey]
      have hnb : ¬ (z ∈ A ∧ M.α z ∈ A) := fun h => hA.α_not_mem z h.1 h.2
      unfold CMap.flow
      by_cases h1 : z ∈ A <;> by_cases h2 : M.α z ∈ A <;> simp [h1, h2] at hnb ⊢
    · exact absurd (CA.disc.addApex_head_inr_false i) hx2
    · exact absurd (CA.disc.addApex_vert_inr_true i) hx1
  have hterm : ∀ u : D, CA.Split u → ∃ i : Fin (CD.K hMs hZ).n,
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl u) = (CD.K hMs hZ).t i := by
    intro u hu
    obtain ⟨j, hj⟩ := CD.split u hu
    refine ⟨Fin.cast hKn.symm j, ?_⟩
    rw [ht]
    exact (CD.lk_vert_inl _ _).2 hj
  have hreach : ∀ w ∈ A, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i) := by
    intro w hw
    obtain ⟨t0, ht0⟩ := hmeet w hw
    have key : ∀ s : ℕ, (∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i)) ∨
        (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl ((M.famNext A)^[s] w))) := by
      intro s
      induction s with
      | zero => exact Or.inr Relation.ReflTransGen.refl
      | succ s ih =>
        rcases ih with h | h
        · exact Or.inl h
        · have huA : (M.famNext A)^[s] w ∈ A := hA.famNext_iterate_mem hw s
          have hstep : (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl (M.α ((M.famNext A)^[s] w)))) :=
            h.tail ⟨Sum.inl ((M.famNext A)^[s] w), (CD.mem_haAK_inl).2 (Or.inl huA), rfl, rfl⟩
          by_cases hsp : CA.Split (M.α ((M.famNext A)^[s] w))
          · obtain ⟨i, hi⟩ := hterm _ hsp
            exact Or.inl ⟨i, hi ▸ hstep⟩
          · right
            rw [Function.iterate_succ_apply']
            have hv : M.vert (M.α ((M.famNext A)^[s] w)) =
                M.vert (M.famNext A ((M.famNext A)^[s] w)) := (hA.vert_famNext huA).symm
            have hd := CA.disc_vert_eq_of_not_split hsp hv
            rw [← (CD.lk_vert_inl _ _).2 hd]
            exact hstep
    rcases key t0 with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hterm _ ht0
      exact ⟨i, hi ▸ h⟩
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) = 0 := by
    show ((CD.haAK A).filter _).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
    exact fun h => CD.lk_vert_inr_true 0 z h.symm
  refine ⟨fun F => -b F, -β, ?_, hfz, ?_, hFf, ?_⟩
  ·
    intro c c' hcc hcω
    have := hLip c c' hcc hcω
    show |-b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
      -b ((CA.disc.addApex CD.m' CD.c).cornerFace c')| ≤ 1
    rw [show -b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
        -b ((CA.disc.addApex CD.m' CD.c).cornerFace c') =
        -(b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
          b ((CA.disc.addApex CD.m' CD.c).cornerFace c')) by ring, abs_neg]
    exact this
  ·
    intro j
    show -b ((CD.K hMs hZ).gap j) = _
    rw [hval' j, ha_svNat_eq CD.he1]
    ring
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, mem_haAK_inl, M.α_α']
      rcases (CD.mem_haAK_inl).1 hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      exact hvω z
    · intro v
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · obtain ⟨j, hj⟩ := CD.split d0 h0
          rw [CD.ha_cnt_term hτ hA hSN hpos hj]
          split_ifs <;> omega
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      rw [ht i, CD.ha_deg hA, CD.ha_cnt_term hτ hA hSN hpos (j := Fin.cast hKn i) rfl]
      rfl
    · intro v hv
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · exfalso
          obtain ⟨i, hi⟩ := hterm d0 h0
          exact hv i hi
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      by_cases hπ : CD.pairing.π i = i
      · rw [hπ]; exact Relation.ReflTransGen.refl
      · obtain ⟨t, hi, hπi⟩ := hP i hπ
        have honly : ∀ k, (CD.K hMs hZ).Straddles b t k → k = i ∨ k = CD.pairing.π i := by
          intro k hk
          rcases hcount t with h0 | h2
          · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
          · obtain ⟨x, y, -, hs⟩ := Finset.card_eq_two.1 h2
            have mem : ∀ z, (CD.K hMs hZ).Straddles b t z → z = x ∨ z = y := by
              intro z hz
              have hz' : z ∈ Finset.univ.filter ((CD.K hMs hZ).Straddles b t) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
              rw [hs] at hz'
              simpa using hz'
            exact ha_two_cases (Ne.symm hπ) (mem _ hi) (mem _ hπi) (mem _ hk)
        have hR := (CD.K hMs hZ).layer_fReach hLip (Ne.symm hπ) hi hπi honly
        refine (CA.disc.addApex CD.m' CD.c).fReach_mono ?_ hR
        intro x hx
        obtain ⟨h1, h2, h3⟩ := (CD.K hMs hZ).mem_layer.1 hx
        refine (hFf x h1 h2).2 ?_
        unfold Disc.IsStep at h3
        intro h
        omega
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      rcases (CD.mem_haAK_inl).1 hx with hz | hz
      · exact hreach z hz
      · obtain ⟨i, hi⟩ := hreach (M.α z) hz
        exact ⟨i, Relation.ReflTransGen.head ⟨Sum.inl z, hx, rfl, rfl⟩ hi⟩
end CylDisc
namespace CylDisc
theorem ha_meet_of_cyc {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (CA : CylArc S) :
    ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w) := by
  classical
  intro w hw
  have hCm : M.famCycle A w ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨w, hw, rfl⟩
  obtain ⟨hCcyc, -⟩ := hA.mem_famCycles hCm
  have hCf : M.IsFamily (M.famCycle A w) := hCcyc.isFamily
  suffices h : ∃ e ∈ M.famCycle A w, ∃ i, M.vert e = S.vertex i by
    obtain ⟨e, he, i, hi⟩ := h
    obtain ⟨-, t, ht⟩ := IsFamily.mem_famCycle.1 he
    exact ⟨t, Or.inl ⟨i, by rw [ht]; exact hi⟩⟩
  by_contra hno
  push_neg at hno
  have hcr := hτ.1 n S (M.famCycle A w) hCf.balanced
  unfold VFCurve.crossing at hcr
  have hz : ∀ i, ∀ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 := by
    intro i d hd
    have hdv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
    have h1 : d ∉ M.famCycle A w := fun h => hno d h i hdv
    have h2 : M.α d ∉ M.famCycle A w := by
      intro h
      have hin := hCf.in_eq_out (S.vertex i)
      have hpos : 0 < ((M.famCycle A w).filter fun x => M.head x = S.vertex i).card := by
        refine Finset.card_pos.2 ⟨M.α d, Finset.mem_filter.2 ⟨h, ?_⟩⟩
        show M.vert (M.α (M.α d)) = S.vertex i
        rw [M.α_α']; exact hdv
      have hzero : ((M.famCycle A w).filter fun x => M.vert x = S.vertex i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact hno x hx i
      omega
    unfold CMap.flow
    rw [if_neg h1, if_neg h2, sub_zero]
  have hsum0 : ∑ i, ∑ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d hd => hz i d hd
  rw [hsum0, hcyc _ hCm] at hcr
  have hclsA : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hk : det (τ.cls A) (τ.curveCls S) =
      ((M.famCycles A).card : ℤ) * det a (τ.curveCls S) := by
    rw [hclsA]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hk, ← hcr, mul_zero] at hSN
  omega
end CylDisc
end GNW.CMap
end

-- === MOD 159: GNW.TorusFoldHam ===
section
open SimpleGraph Function
namespace GNW.CMap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem CylDisc.isHamiltonian_of_spanning_fold (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j, (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdd : ∀ x, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  have hpt : ∀ j, CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    rintro d (⟨i, hi⟩ | ⟨k, hk⟩) hH hL
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K ρ.toCMap_isSimple hZ) G CD.spnProj P F hF hspan
    ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  ·
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  ·
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  ·
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  ·
    intro i
    have hsu : CA.Split (CD.c (-i)) := CD.term_split (-i)
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex (CD.c (-i)) hsu
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex (CD.c (-i)) hsu
    have hsdh : CA.Split dh := (CA.split_iff_of_vert_eq hdh).2 hsu
    have hsdl : CA.Split dl := (CA.split_iff_of_vert_eq hdl).2 hsu
    obtain ⟨jh, hjh⟩ := CD.split dh hsdh
    obtain ⟨jl, hjl⟩ := CD.split dl hsdl
    have hjhK : jh.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ jh.val ∧ jh.val < 2 * CD.Kk + CD.e1
      · exact hHL dh hsdh hH (CD.low jh hlow.1 hlow.2 dh hjh)
      · exact (CD.mixed jh (by omega) dh hjh).1 hH
    have hjlK : CD.Kk + CD.e1 ≤ jl.val ∧ jl.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : jl.val < CD.Kk
      · exact hHL dl hsdl (CD.high jl hhigh dl hjl) hL
      · exact (CD.mixed jl (by omega) dl hjl).2 hL
    have hvh : ρ.toCMap.vert (CD.c (-jh)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjh.symm).trans hdh
    have hvlo : ρ.toCMap.vert (CD.c (-jl)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjl.symm).trans hdl
    have hnfix : ∀ j : Fin (CD.m' + 1), P.π j ≠ j ↔
        (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) := by
      intro j
      have hj := j.isLt
      have hn := CD.hn
      rw [Ne, hfix j, CD.pairing_fix_iff j]
      constructor <;> intro h <;> omega
    have hne : jh ≠ jl := by
      rintro rfl
      omega
    rw [Finset.card_eq_two]
    refine ⟨jh, jl, hne, Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hP⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert (CD.c (-i)) :=
        (ρ.vert_eq_vert_iff _ _).2 ((hpt j).symm.trans (hp.trans (hpt i)))
      rcases (hnfix j).1 hP with hj' | hj'
      · have h1 := CD.high_all j hj' dh (hdh.trans hv.symm) hH
        have hjj : j = jh := neg_injective (CD.hcv (h1.symm.trans hjh))
        rw [hjj]
        exact Finset.mem_insert_self _ _
      · have h1 := CD.low_all j hj'.1 hj'.2 dl (hdl.trans hv.symm) hL
        have hjj : j = jl := neg_injective (CD.hcv (h1.symm.trans hjl))
        rw [hjj]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        exact ⟨(hpt jh).trans (((ρ.vert_eq_vert_iff _ _).1 hvh).trans (hpt i).symm),
          (hnfix _).2 (Or.inl hjhK)⟩
      · rw [Finset.mem_singleton.1 hj]
        exact ⟨(hpt jl).trans (((ρ.vert_eq_vert_iff _ _).1 hvlo).trans (hpt i).symm),
          (hnfix _).2 (Or.inr hjlK)⟩
  ·
    intro a b
    have hab := hconn a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpt y).trans (((ρ.vert_eq_vert_iff _ _).1 h).trans (hpt z).symm))
end GNW.CMap
end

-- === MOD 160: GNW.TorusFoldSetup ===
section
open Equiv Function SimpleGraph
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace CylDisc
variable {n : ℕ} {S : M.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)
theorem Kk_eq (hS : S.IsSimple) : CD.Kk = n + 1 + CA.a0 := by
  classical
  have hn := CD.hn
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    intro d hd hH hL
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  have hTcard : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).card = CD.Kk := by
    have h1 : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).map Fin.valEmbedding =
        Finset.range CD.Kk := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, h1, Finset.card_range]
  have hgX : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).image
      (fun j => M.vert (CD.c (-j))) = (Finset.univ.filter (fun d => CA.Split d)).image M.vert := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨CD.c (-j), CD.term_split _, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d', hd'v, hH⟩ := CD.high_ex d hd
      have hd's : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
      obtain ⟨j, hj⟩ := CD.split d' hd's
      refine ⟨j, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
        · exact hHL d' hd's hH (CD.low j hlow.1 hlow.2 d' hj)
        · exact (CD.mixed j (by omega) d' hj).1 hH
      · rw [← hd'v]; exact (CA.vert_eq_of_disc_vert_eq hj).symm
  have hginj : Set.InjOn (fun j => M.vert (CD.c (-j)))
      ↑(Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)) := by
    intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
    have hH : CA.High (CD.c (-j)) := CD.high j hj _ rfl
    have h2 := CD.high_all j' hj' (CD.c (-j)) h hH
    exact neg_injective (CD.hcv h2)
  have hKX : CD.Kk = ((Finset.univ.filter (fun d => CA.Split d)).image M.vert).card := by
    rw [← hTcard, ← hgX, Finset.card_image_of_injOn hginj]
  have hX : (Finset.univ.filter (fun d => CA.Split d)).image M.vert =
      Finset.univ.image S.vertex ∪
        (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
          (fun k => M.vert (CA.arc.inC k)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hon : ∃ i, M.vert d = S.vertex i
      · obtain ⟨i, hi⟩ := hon; exact Or.inl ⟨i, hi.symm⟩
      · push_neg at hon
        rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
        · exact absurd hi (hon i)
        · have hv : M.vert (CA.arc.inC k) = M.vert d :=
            VFCurve.vert_eq_of_cut_vert_eq (S := S) hk.symm
          exact Or.inr ⟨k, fun i h => hon i (hv.symm.trans h), hv⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨d, hd⟩ := M.vert_surjective (S.vertex i)
        exact ⟨d, Or.inl ⟨i, hd⟩, hd⟩
      · exact ⟨CA.arc.inC k, Or.inr ⟨k, rfl⟩, rfl⟩
  have hdisj : Disjoint (Finset.univ.image S.vertex)
      ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
        (fun k => M.vert (CA.arc.inC k))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨i, rfl⟩ := hv1
    obtain ⟨k, hk, hkv⟩ := hv2
    exact hk i hkv
  have hY1 : (Finset.univ.image S.vertex).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hS.1, Finset.card_univ, Fintype.card_fin]
  have hY2 : ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
      (fun k => M.vert (CA.arc.inC k))).card = CA.a0 := by
    rw [Finset.card_image_of_injOn]
    · unfold CylArc.a0
      congr 1
    · intro k hk k' hk' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      have h1 : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
        (VFCurve.cut_vert_eq_iff_of_not hk _).2 h
      exact CA.simple.1 h1
  rw [hKX, hX, Finset.card_union_of_disjoint hdisj, hY1, hY2]
theorem exists_heightA {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.AK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A) :=
  CD.ha_main hMs hZ hτ hA hSN hpos (CylDisc.ha_meet_of_cyc hτ hA hcyc hSN CA)
end CylDisc
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem CylDisc.spans' (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hT : (CD.K ρ.toCMap_isSimple hZ).IsTutte F) : (CD.K ρ.toCMap_isSimple hZ).Spans F := by
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hhl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.head d) := fun d => CA.disc.addApex_head_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdisc : ∀ e : G.Dart, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart (Sum.inl e) := fun e => by
    show _ ∧ _
    exact ⟨by rw [hvl]; exact hneω _, by rw [hhl]; exact hneω _⟩
  refine Disc.spans_of_fourConn_nonplanar (CD.K ρ.toCMap_isSimple hZ) G h4 hnp P F hF hT
    CD.spnProj ?_ ?_ ?_
  ·
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact d.adj
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  ·
    intro v hv hsel
    obtain ⟨d, rfl⟩ := hinl v hv
    have hns : ¬ CA.Split d := by
      intro hd
      obtain ⟨j, hj⟩ := CD.split d hd
      exact hsel (Or.inr ⟨j, by rw [ht j, hvl, hj]⟩)
    refine ⟨fun w hw hp => ?_, fun u hu => ?_⟩
    · obtain ⟨e, rfl⟩ := hinl w hw
      rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp.symm
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
    · rw [CD.spnProj_vert_inl] at hu
      let e : G.Dart := ⟨(d.fst, u), hu⟩
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 rfl
      refine ⟨Sum.inl e, ?_, hdisc e, CD.spnProj_head_inl e⟩
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
  ·
    obtain ⟨d0, hd0⟩ := ρ.toCMap.vert_surjective (S.vertex 0)
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0⟩
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex d0 hs0
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex d0 hs0
    have hdh0 : ρ.toCMap.vert dh = S.vertex 0 := hdh.trans hd0
    have hdl0 : ρ.toCMap.vert dl = S.vertex 0 := hdl.trans hd0
    obtain ⟨j, hj⟩ := CD.split dh ((CA.split_iff_of_vert_eq hdh).2 hs0)
    obtain ⟨j', hj'⟩ := CD.split dl ((CA.split_iff_of_vert_eq hdl).2 hs0)
    have hjK : j.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
      · exact (CD.low j hlow.1 hlow.2 dh hj).1 0 hdh0 (hH.1 0 hdh0)
      · exact (CD.mixed j (by omega) dh hj).1 hH
    have hj'K : CD.Kk + CD.e1 ≤ j'.val ∧ j'.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : j'.val < CD.Kk
      · exact hL.1 0 hdl0 ((CD.high j' hhigh dl hj').1 0 hdl0)
      · exact (CD.mixed j' (by omega) dl hj').2 hL
    have hdeg : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F ∧
        CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
      intro i hi
      have h1 : (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) = 1 := by
        have h0 := hF.deg_t i
        split_ifs at h0 with h
        · exact absurd h hi
        · exact h0
      have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) := by
        rw [h1]; exact one_pos
      unfold CMap.degIn at h2
      obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hx
      obtain ⟨hxF, hxv⟩ := hx
      rcases x with e | ⟨k, _ | _⟩
      · refine ⟨e, hxF, ?_⟩
        rw [ht i, hvl] at hxv
        exact CA.disc.apexIncl_injective hc hxv
      · exact absurd (CA.disc.addApex_head_inr_false k) (hF.avoid _ (hF.α_mem _ hxF))
      · exact absurd (CA.disc.addApex_vert_inr_true k) (hF.avoid _ hxF)
    have hπj : P.π j ≠ j := fun h => by
      have := (CD.pairing_fix_iff j).1 ((hfix j).1 h)
      omega
    have hπj' : P.π j' ≠ j' := fun h => by
      have := (CD.pairing_fix_iff j').1 ((hfix j').1 h)
      omega
    obtain ⟨e1, he1F, he1⟩ := hdeg j hπj
    obtain ⟨e2, he2F, he2⟩ := hdeg j' hπj'
    have hv1 : ρ.toCMap.vert e1 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he1.trans hj.symm)).trans hdh0
    have hv2 : ρ.toCMap.vert e2 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he2.trans hj'.symm)).trans hdl0
    have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1 (hv1.trans hv2.symm)
    have hne : e1 ≠ e2 := by
      rintro rfl
      have h1 : -j = -j' := CD.hcv (he1.symm.trans he2)
      have h2 : j = j' := neg_injective h1
      subst h2
      omega
    have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
    have hselh : ∀ e : G.Dart, Sum.inl e ∈ F →
        (CD.K ρ.toCMap_isSimple hZ).Sel F ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
      intro e he
      refine Or.inl ?_
      unfold CMap.degIn
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem _ he, rfl⟩⟩
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
      Or.inr ⟨j, by rw [ht j, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact e1.adj.ne
    · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
      exact hsnd
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
      exact e2.adj.ne
theorem CylDisc.isHamiltonian_of_spanning (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian :=
  CylDisc.isHamiltonian_of_spanning_fold h4 ρ CD hZ P hfix F hF hspan hconn
end GNW.CMap
end

-- === MOD 161: GNW.TorusSphere ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
variable {M} in
lemma facePot_iff (hf : M.Face → ℤ) (f : D → ℤ) :
    (∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + f (M.σ d)) ↔
      ∀ e, hf (M.face (M.α e)) = hf (M.face e) + f e := by
  constructor
  · intro H e
    have := H (M.σ.symm e)
    rw [Equiv.apply_symm_apply, M.cornerFace_eq e] at this
    have h2 : M.cornerFace (M.σ.symm e) = M.face e := by
      unfold cornerFace; rw [Equiv.apply_symm_apply]
    rwa [h2] at this
  · intro H d
    rw [M.cornerFace_eq (M.σ d), H (M.σ d)]
    rfl
theorem facePot_unique (hc : M.Connected) {f : D → ℤ} {h₁ h₂ : M.Face → ℤ}
    (H₁ : ∀ d, h₁ (M.cornerFace (M.σ d)) = h₁ (M.cornerFace d) + f (M.σ d))
    (H₂ : ∀ d, h₂ (M.cornerFace (M.σ d)) = h₂ (M.cornerFace d) + f (M.σ d)) :
    ∃ c : ℤ, ∀ F, h₁ F = h₂ F + c := by
  rw [facePot_iff] at H₁ H₂
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    refine ⟨h₁ (M.face d0) - h₂ (M.face d0), fun F => ?_⟩
    obtain ⟨e, rfl⟩ := M.face_surjective F
    have key : ∀ x, h₁ (M.face (M.α x)) - h₂ (M.face (M.α x)) = h₁ (M.face x) - h₂ (M.face x) :=
      fun x => by rw [H₁, H₂]; ring
    have key2 : ∀ x, h₁ (M.face (M.σ x)) - h₂ (M.face (M.σ x)) =
        h₁ (M.face x) - h₂ (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ, key]
    have : h₁ (M.face e) - h₂ (M.face e) = h₁ (M.face d0) - h₂ (M.face d0) := by
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [key2]; exact ih
        · rw [key]; exact ih
    linarith
  · refine ⟨0, fun F => ?_⟩
    obtain ⟨e, -⟩ := M.face_surjective F
    exact absurd ⟨e⟩ hD
lemma chainBd_smul (k : ℤ) (m : D → ℤ) (v : M.Vertex) :
    M.chainBd (k • m) v = k * M.chainBd m v := by
  simp only [chainBd, flowN, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
lemma chainBd_sum_smul_single {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → D)
    (v : M.Vertex) :
    M.chainBd (∑ i ∈ s, c i • Pi.single (e i) 1) v =
      ∑ i ∈ s, c i * ((if M.vert (e i) = v then 1 else 0) - (if M.head (e i) = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.chainBd_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.chainBd_add, M.chainBd_smul,
      M.chainBd_single, ih]
lemma chainBd_ind (F : Finset D) (v : M.Vertex) :
    M.chainBd (ind F) v =
      ((F.filter fun d => M.vert d = v).card : ℤ) - (F.filter fun d => M.head d = v).card := by
  have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F d =
      ((F.filter fun d => M.vert d = v).card : ℤ) := by
    rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
  have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F (M.α d) =
      ((F.filter fun d => M.head d = v).card : ℤ) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
    simp only [M.α_α']
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.head d = v
      · have : M.vert (M.α d) = v := h
        simp [this, h, hd, ind]
      · have : M.vert (M.α d) ≠ v := h
        simp [this, h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
  simp only [chainBd, flowN, Finset.sum_sub_distrib, e1, e2]
public structure TreePair where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
theorem exists_treePair (hc : M.Connected) [Nonempty D] : Nonempty M.TreePair := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction hc d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
  have hreach' : ∀ v, Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (M.homDual.vert d0) v := by
    let R : M.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) v
    let b : M.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : M.BalancedN (fun d => b (M.face d)) := M.balancedN_face b
    have hsupp : ∀ d, M.flowN (fun d => b (M.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (M.face d) → R (M.face (M.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (M.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (M.face (M.α d)) → R (M.face d) := fun hR =>
        hR.tail ⟨M.α d, hT', rfl, by show M.face (M.α (M.α d)) = M.face d; rw [M.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (M.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (M.flowN_α _) hbal hsupp
    have hcb : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hcb]; exact ih
        · rw [hcb]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := M.homDual.vert_surjective v
    have h0 : b (M.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := M.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) hreach'
  exact ⟨⟨_, T, _, T'⟩⟩
lemma nonempty_of_isSphere (hs : M.IsSphere) : Nonempty D := by
  by_contra hD
  rw [not_nonempty_iff] at hD
  have hV : IsEmpty M.Vertex :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.vert_surjective v; exact hD.false d⟩
  have hE : IsEmpty M.Edge :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.edge_surjective v; exact hD.false d⟩
  have hF : IsEmpty M.Face :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.face_surjective v; exact hD.false d⟩
  have := hs.2
  simp [euler, numV, numE, numF, Nat.card_of_isEmpty] at this
namespace TreePair
variable {M} (P : M.TreePair)
lemma dual_not_tree {d : D} (h : P.T'.IsTreeDart d) : ¬ P.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact P.T'.par_A u hu
  · exact fun h' => P.T'.par_A u hu ((P.T.isTreeDart_α).1 h')
theorem cover_of_sphere (hs : M.IsSphere) (d : D) : P.T.IsTreeDart d ∨ P.T'.IsTreeDart d := by
  classical
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 2 := by
    have := hs.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := P.T.edges
  let E2 : Finset M.Edge := P.T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ P.T.IsTreeDart d := P.T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ P.T'.IsTreeDart d := P.T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact P.dual_not_tree ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := P.T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := P.T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [Finset.card_eq_zero] at hL
  rw [hL] at hd
  simp at hd
end TreePair
theorem exists_facePot_of_sphere (hs : M.IsSphere) {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ hf : M.Face → ℤ, ∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + M.flowN n (M.σ d) := by
  classical
  haveI := M.nonempty_of_isSphere hs
  obtain ⟨P⟩ := M.exists_treePair hs.1
  have hcov := P.cover_of_sphere hs
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := P.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d => M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, P.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [P.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hgsupp : ∀ d, g d ≠ 0 → P.T.IsTreeDart d := fun d hd =>
    (hcov d).resolve_right (fun h => hd (hg_dual d h))
  have hg := P.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨p, (facePot_iff p _).2 fun e => ?_⟩
  have := congrFun hg e
  simp only [g, Pi.zero_apply] at this
  show p (M.homDual.head e) = p (M.homDual.vert e) + M.flowN n e
  linarith
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
private lemma vert_σpow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)
private lemma vert_tDart' (i : Fin K.n) : M.vert (K.tDart i) = K.ω := vert_σpow _ _
private lemma t_ne_ω'_m161 (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart' K i)
private lemma tDart_inj' {i j : Fin K.n} (h : K.tDart i = K.tDart j) : i = j :=
  K.term_inj i j (congrArg M.head h)
private lemma σpow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  classical
  set S := Finset.univ.filter (fun d => M.vert d = M.vert K.x0) with hSdef
  have hS : S.card = K.n := K.deg_ω
  have himg : Finset.univ.image K.tDart = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact vert_tDart' K i
    · rw [hS, Finset.card_image_of_injective _ (fun i j h => tDart_inj' K h), Finset.card_univ,
        Fintype.card_fin]
  have hmem : (M.σ ^ K.n) K.x0 ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact vert_σpow _ _
  rw [← himg] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  have hlt := i.isLt
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by
      show (M.σ ^ (i : ℕ)) K.x0 = K.x0
      rw [h0, pow_zero, Perm.one_apply]
    rw [← hi, this]
  · exfalso
    have key : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
      apply (M.σ ^ (i : ℕ)).injective
      rw [← Perm.mul_apply, ← pow_add, show (i : ℕ) + (K.n - i) = K.n by omega]
      exact hi.symm
    have := tDart_inj' K (i := ⟨K.n - i, by omega⟩) (j := ⟨0, by omega⟩) (by
      show (M.σ ^ (K.n - i)) K.x0 = (M.σ ^ 0) K.x0
      rw [key, pow_zero, Perm.one_apply])
    have := congrArg Fin.val this
    simp only at this
    omega
private lemma σpow_mod (a : ℕ) : (M.σ ^ a) K.x0 = (M.σ ^ (a % K.n)) K.x0 := by
  have hq : ∀ q : ℕ, (M.σ ^ (K.n * q)) K.x0 = K.x0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, σpow_n K, ih]
  conv_lhs => rw [← Nat.mod_add_div a K.n]
  rw [pow_add, Perm.mul_apply, hq]
public def closeChain (n : D → ℤ) (c : Fin K.n → ℤ) : D → ℤ :=
  n + ∑ i, c i • Pi.single (K.tDart i) 1
lemma closeChain_apply (n : D → ℤ) (c : Fin K.n → ℤ) (d : D) :
    K.closeChain n c d = n d + ∑ i, c i * (if d = K.tDart i then 1 else 0) := by
  simp only [closeChain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
private lemma corr_tDart (c : Fin K.n → ℤ) (j : Fin K.n) :
    ∑ i, c i * (if K.tDart j = K.tDart i then (1 : ℤ) else 0) = c j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg (fun h => hij (tDart_inj' K h).symm), mul_zero]
  · simp
private lemma corr_off (c : Fin K.n → ℤ) {d : D} (hd : M.vert d ≠ K.ω) :
    ∑ i, c i * (if d = K.tDart i then (1 : ℤ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (fun h => hd (by rw [h]; exact vert_tDart' K i)), mul_zero]
lemma chainBd_closeChain (n : D → ℤ) (c : Fin K.n → ℤ) (v : M.Vertex) :
    M.chainBd (K.closeChain n c) v =
      M.chainBd n v + ∑ i, c i * ((if K.ω = v then 1 else 0) - (if K.t i = v then 1 else 0)) := by
  unfold closeChain
  rw [M.chainBd_add, M.chainBd_sum_smul_single]
  simp only [vert_tDart' K]
  rfl
theorem balancedN_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) : M.BalancedN (K.closeChain n c) := by
  intro v
  show M.chainBd (K.closeChain n c) v = 0
  rw [K.chainBd_closeChain]
  by_cases hvω : v = K.ω
  · subst hvω
    rw [hω, zero_add]
    have : ∀ i, c i * ((if K.ω = K.ω then (1 : ℤ) else 0) - (if K.t i = K.ω then 1 else 0)) =
        c i := fun i => by rw [if_pos rfl, if_neg (t_ne_ω'_m161 K i)]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), hsum]
  · by_cases hvt : ∃ j, v = K.t j
    · obtain ⟨j, rfl⟩ := hvt
      rw [hterm, Finset.sum_eq_single j]
      · rw [if_neg (fun h => hvω h.symm), if_pos rfl]
        ring
      · intro i _ hij
        rw [if_neg (fun h => hvω h.symm),
          if_neg (show ¬ K.t i = K.t j from fun h => hij (K.term_inj i j h))]
        ring
      · simp
    · have hvt' : ∀ i, v ≠ K.t i := fun i h => hvt ⟨i, h⟩
      rw [hbal v hvω hvt', zero_add]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hvω h.symm), if_neg (fun h => hvt' i h.symm)]
      ring
public abbrev prevIdx (i : Fin K.n) : Fin K.n :=
  ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
private lemma σ_tDart_prevIdx (i : Fin K.n) : M.σ (K.tDart (K.prevIdx i)) = K.tDart i := by
  have hlt := i.isLt
  show M.σ ((M.σ ^ (((i : ℕ) + K.n - 1) % K.n)) K.x0) = (M.σ ^ (i : ℕ)) K.x0
  rw [← Perm.mul_apply, ← pow_succ', σpow_mod K (((i : ℕ) + K.n - 1) % K.n + 1), Nat.mod_add_mod,
    show (i : ℕ) + K.n - 1 + 1 = i + K.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
theorem exists_facePot_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN (K.closeChain n c) (M.σ d)) ∧
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i + M.flowN n (K.tDart i)) := by
  obtain ⟨h, hh⟩ := M.exists_facePot_of_sphere K.sphere
    (K.balancedN_closeChain n c hbal hterm hω hsum)
  refine ⟨h, hh, fun d hd hd' => ?_, fun i => ?_⟩
  · rw [hh d]
    congr 1
    have hv : M.vert (M.σ d) ≠ K.ω := by rw [M.vert_σ]; exact hd
    have hv' : M.vert (M.α (M.σ d)) ≠ K.ω := hd'
    simp only [CMap.flowN, K.closeChain_apply, corr_off K c hv, corr_off K c hv']
    ring
  · have := hh (K.tDart (K.prevIdx i))
    rw [σ_tDart_prevIdx K i] at this
    rw [this]
    have hv' : M.vert (M.α (K.tDart i)) ≠ K.ω := t_ne_ω'_m161 K i
    simp only [CMap.flowN, K.closeChain_apply, corr_tDart K c i, corr_off K c hv']
    ring
theorem exists_facePot_disc (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i)
    (havoid : ∀ d, M.vert d = K.ω → M.flowN n d = 0) (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i) := by
  have hω : M.chainBd n K.ω = 0 :=
    Finset.sum_eq_zero fun d hd => havoid d (Finset.mem_filter.1 hd).2
  obtain ⟨h, -, h2, h3⟩ := K.exists_facePot_closeChain n c hbal hterm hω hsum
  refine ⟨h, h2, fun i => ?_⟩
  rw [h3 i, havoid _ (vert_tDart' K i), add_zero]
end Disc
end GNW
end

-- === MOD 162: GNW.TorusFoldHB ===
section
open Equiv Function
namespace GNW.CMap
section Corner
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem hb_abs_corner_sub_le (N : CMap E) (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex} (x₀ : E)
    (hx₀ : N.vert x₀ = v)
    (hf : ∀ x, N.vert x = v → x ≠ x₀ → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  have hstep : ∀ y, b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
    intro y; rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
  have hpot : ∀ k, b (N.cornerFace ((N.σ ^ k) x₀)) =
      b (N.cornerFace x₀) + ∑ t ∈ Finset.range k, -f ((N.σ ^ (t + 1)) x₀) :=
    fun k => potential_pow' (π := N.σ) (h := fun x => -f x)
      (G := fun y => b (N.cornerFace y)) hstep k x₀
  have hvp : ∀ k, N.vert ((N.σ ^ k) x₀) = v := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
  have hbound : ∀ T : Finset E, (∀ x ∈ T, N.vert x = v ∧ x ≠ x₀) → |∑ x ∈ T, f x| ≤ 1 := by
    intro T hT
    have hpt : ∀ x ∈ T,
        f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
      intro x hx
      rcases hf x (hT x hx).1 (hT x hx).2 with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hp x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hq x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    rw [abs_le]
    constructor <;> omega
  have key : ∀ k k', k' ≤ k → (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) →
      (∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀) →
      |b (N.cornerFace ((N.σ ^ k) x₀)) - b (N.cornerFace ((N.σ ^ k') x₀))| ≤ 1 := by
    intro k k' hkk h1 h2
    rw [hpot k, hpot k', ← Finset.sum_range_add_sum_Ico _ hkk]
    simp only [Finset.sum_neg_distrib]
    rw [show ∀ a b c : ℤ, a + (-b + -c) - (a + -b) = -c from fun a b c => by ring, abs_neg]
    have e2 : ∑ t ∈ Finset.Ico k' k, f ((N.σ ^ (t + 1)) x₀) =
        ∑ x ∈ (Finset.Ico k' k).image (fun t => (N.σ ^ (t + 1)) x₀), f x := by
      rw [Finset.sum_image]
      intro s hs t ht hst
      simp only [Finset.coe_Ico, Set.mem_Ico] at hs ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h2 s t hlt ht.2 hst
      · exact h2 t s hlt hs.2 hst.symm
    rw [e2]
    apply hbound
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ht
    exact ⟨hvp _, h1 t ht.2⟩
  have hgood : ∀ y, N.vert y = v → ∃ k, (N.σ ^ k) x₀ = y ∧ (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) ∧
      ∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀ := by
    intro y hy
    have hex : ∃ k : ℕ, (N.σ ^ k) x₀ = y :=
      ((N.vert_eq_iff x₀ y).1 (hx₀.trans hy.symm)).exists_nat_pow_eq
    have hback : ∀ p, 0 < p → p ≤ Nat.find hex → (N.σ ^ p) x₀ ≠ x₀ := by
      intro p hp0 hpk heq
      apply Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
      have h1 : (N.σ ^ Nat.find hex) x₀ = (N.σ ^ (Nat.find hex - p)) ((N.σ ^ p) x₀) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpk]
      rw [heq] at h1
      rw [← h1]
      exact Nat.find_spec hex
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => hback (t + 1) (by omega) (by omega), ?_⟩
    intro s t hst ht heq
    apply hback (t - s) (by omega) (by omega)
    apply (N.σ ^ (s + 1)).injective
    rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← heq]
  obtain ⟨k, hk, hk1, hk2⟩ := hgood c hc
  obtain ⟨k', hk', hk1', hk2'⟩ := hgood c' hc'
  rcases le_total k' k with h | h
  · have := key k k' h hk1 hk2
    rwa [hk, hk'] at this
  · have := key k' k h hk1' hk2'
    rw [hk, hk'] at this
    rwa [abs_sub_comm]
end Corner
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
lemma hb_sum_sector {τ : M.TorusCoords} (hτ : τ.IsGood) {C : Finset D} (hC : M.IsFamily C)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls C) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow C d = 1 := by
  classical
  obtain ⟨⟨d0, hd0C, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hC S hSN i
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (S.sector i).filter (· ∈ C) = {d0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hds, hdC⟩
      exact hC.out_unique hdC hd0C
        ((VFCurve.mem_sector_vert hds).trans (VFCurve.mem_sector_vert hd0s).symm)
    · rintro rfl
      exact ⟨hd0s, hd0C⟩
  have h2 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hds hαd
    have := hin (M.α d) hαd (by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']
      exact VFCurve.mem_sector_vert hds)
    rw [M.α_α'] at this
    exact this hds
  rw [h1, h2]
  simp
lemma hb_sum_vertex {C : Finset D} (hC : M.IsFamily C) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow C d = 0 :=
  (M.balanced_iff_balancedN C).1 hC.balanced v
lemma hb_arc_step {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (CA : CylArc S)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S)) (hpos : CA.APos A)
    (g : S.cut.Face → ℤ)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (k : Fin (CA.m + 1)) :
    g (S.cut.cornerFace (CA.arc.inC k)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
  classical
  have hex : ∃ t : ℕ, (S.cut.σ ^ t) (CA.arc.inC k) = CA.arc.outC k :=
    (CA.arc.same_vertex k).exists_nat_pow_eq
  obtain ⟨T, hTe, hTmin⟩ : ∃ T, (S.cut.σ ^ T) (CA.arc.inC k) = CA.arc.outC k ∧
      ∀ t < T, (S.cut.σ ^ t) (CA.arc.inC k) ≠ CA.arc.outC k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      apply CA.arc.ne k
      rw [h, pow_zero, Perm.one_apply] at hTe
      exact hTe
    · exact h
  have hpot : g (S.cut.cornerFace (CA.arc.outC k)) = g (S.cut.cornerFace (CA.arc.inC k)) +
      ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    rw [← hTe]
    exact potential_pow' (π := S.cut.σ) (h := fun x => M.flow A x - M.flow B x)
      (G := fun y => g (S.cut.cornerFace y)) hg T _
  have hvert : ∀ s, S.cut.vert ((S.cut.σ ^ s) (CA.arc.inC k)) = CA.arc.vertex k := by
    intro s
    induction s with
    | zero => rw [pow_zero, Perm.one_apply]; rfl
    | succ s ih => rw [pow_succ', Perm.mul_apply, S.cut.vert_σ, ih]
  have hsec : ∀ x, x ∈ CA.sector k ↔ ∃ s < T, (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = x := by
    intro x
    simp only [CylArc.sector, sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj0, rfl, hj⟩
      refine ⟨j - 1, ?_, by rw [Nat.sub_add_cancel hj0]⟩
      by_contra hjT
      exact hj T hT0 (by omega) hTe
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + 1, Nat.succ_pos s, rfl, fun j' _ hj' => hTmin j' (by omega)⟩
  have aux : ∀ s t, s < t → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ≠ (S.cut.σ ^ (t + 1)) (CA.arc.inC k) := by
    intro s t hst ht h
    have h1 : (S.cut.σ ^ (t - s)) (CA.arc.inC k) = CA.arc.inC k := by
      apply (S.cut.σ ^ (s + 1)).injective
      rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← h]
    apply hTmin (T - (t - s)) (by omega)
    have h2 : (S.cut.σ ^ T) (CA.arc.inC k) =
        (S.cut.σ ^ (T - (t - s))) ((S.cut.σ ^ (t - s)) (CA.arc.inC k)) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1] at h2
    rw [← h2]
    exact hTe
  have hinj : ∀ s t, s < T → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = (S.cut.σ ^ (t + 1)) (CA.arc.inC k) → s = t := by
    intro s t hs ht h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux s t hlt ht h
    · exact aux t s hlt hs h.symm
  have hnoin : ∀ s < T, M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) ∉ A := by
    intro s hs hαA
    have hys : (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ CA.sector k := (hsec _).2 ⟨s, hs, rfl⟩
    have hhead : S.cut.head (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) = CA.arc.vertex k := by
      show S.cut.vert (M.α (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)))) = CA.arc.vertex k
      rw [M.α_α']
      exact hvert (s + 1)
    exact hpos.2.1 k _ hαA hhead (by rw [M.α_α']; exact hys)
  have hcard : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤
      ((Finset.range T).filter (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card := by
    have hB1 : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter, Finset.mem_range] at hs ht
      refine hinj s t hs.1 ht.1 (hB.out_unique hs.2 ht.2 ?_)
      exact VFCurve.vert_eq_of_cut_vert_eq ((hvert (s + 1)).trans (hvert (t + 1)).symm)
    rcases Nat.eq_zero_or_pos ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card with h0 | hp0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 hp0
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hxv := hvert (s + 1)
      obtain ⟨d', hd'A, hd'v⟩ : ∃ d' ∈ A, S.cut.vert d' = CA.arc.vertex k := by
        by_cases hon : ∃ i, M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) = S.vertex i
        · obtain ⟨i, hi⟩ := hon
          have hxs := (TorusCoords.tight_local hτ hB S hSNB i).2.1 _ hs.2 hi
          obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
          exact ⟨d', hd'A, (((VFCurve.cut_vert_eq_outC_iff hS i d').2 hd's).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 hxs).symm).trans hxv⟩
        · push_neg at hon
          have hM : M.vert (CA.arc.inC k) = M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) :=
            VFCurve.vert_eq_of_cut_vert_eq hxv.symm
          exact hpos.2.2 k (fun i h => hon i (hM.symm.trans h))
      obtain ⟨s', hs', hs'e⟩ := (hsec d').1 (hpos.1 k d' hd'A hd'v)
      have h1 : 1 ≤ ((Finset.range T).filter
          (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card :=
        Finset.card_pos.2 ⟨s', Finset.mem_filter.2 ⟨Finset.mem_range.2 hs', by rw [hs'e]; exact hd'A⟩⟩
      omega
  have hle : ∀ s ∈ Finset.range T,
      ((if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A then (1 : ℤ) else 0) -
        (if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B then (1 : ℤ) else 0)) ≤
      M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) := by
    intro s hs
    have hnA := hnoin s (Finset.mem_range.1 hs)
    unfold CMap.flow
    rw [if_neg hnA]
    split_ifs <;> omega
  have hsum : 0 ≤ ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    refine le_trans ?_ (Finset.sum_le_sum hle)
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact sub_nonneg.2 (by exact_mod_cast hcard)
  rw [hpot]
  linarith
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma hb_face_step (hS : S.IsSimple) {w : D} (hw : ∀ j, w ≠ M.α (CD.c j)) :
    S.cut.face (CA.disc.φ w) = S.cut.face w := by
  obtain ⟨-, harc, -⟩ := CD.order hS
  have h1 : ∀ k, M.α w ≠ CA.arc.inC k ∧ M.α w ≠ CA.arc.outC k := by
    intro k
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := harc k
    exact ⟨fun h => hw j (by rw [hj, ← h, M.α_α']), fun h => hw j' (by rw [hj', ← h, M.α_α'])⟩
  have h2 : CA.disc.φ w = S.cut.φ w := by
    rw [φ_apply, φ_apply]
    exact VFArc.cut_σ_of_ne (A := CA.arc) h1
  rw [h2, face_φ]
lemma hb_face_firstHit (hS : S.IsSimple) {z : D} {j : Fin (CD.m' + 1)} {k : ℕ}
    (h : CA.disc.FirstHitAt CD.c z j k) : S.cut.face z = S.cut.face (M.α (CD.c j)) := by
  have key : ∀ t ≤ k, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (h.2 t (by omega)), ih (by omega)]
  calc S.cut.face z = S.cut.face ((CA.disc.φ ^ k) z) := (key k le_rfl).symm
    _ = S.cut.face (M.α (CD.c j)) := congrArg S.cut.face h.1
lemma hb_face_of_not_B (hS : S.IsSimple) {z z' : D} (hz : CA.disc.face z ≠ CD.B)
    (h : CA.disc.φ.SameCycle z z') : S.cut.face z = S.cut.face z' := by
  have hne : ∀ t j, (CA.disc.φ ^ t) z ≠ M.α (CD.c j) := by
    intro t j hj
    apply hz
    have h1 : CA.disc.face z = CA.disc.face ((CA.disc.φ ^ t) z) :=
      (CA.disc.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
    rw [h1, hj]
    exact (CA.disc.cornerFace_eq (CD.c j)).symm.trans (CD.hB j)
  have key : ∀ t, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (hne t), ih]
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (key k).symm
lemma hb_face_wd (hS : S.IsSimple) {z z' : D}
    (h : (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl z')) :
    S.cut.face z = S.cut.face z' := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have h' := ((CA.disc.addApex CD.m' CD.c).face_eq_iff _ _).1 h
  by_cases hz : CA.disc.face z = CD.B
  · by_cases hz' : CA.disc.face z' = CD.B
    · have hfh : ∀ w, CA.disc.face w = CD.B → ∃ j k, CA.disc.FirstHitAt CD.c w j k := by
        intro w hw
        apply exists_firstHitAt
        have h1 : CA.disc.face w = CA.disc.face (M.α (CD.c 0)) :=
          hw.trans ((CA.disc.cornerFace_eq (CD.c 0)).symm.trans (CD.hB 0)).symm
        obtain ⟨t, ht⟩ := ((CA.disc.face_eq_iff _ _).1 h1).exists_nat_pow_eq
        exact ⟨t, 0, ht⟩
      obtain ⟨j, k, hk⟩ := hfh z hz
      obtain ⟨j', k', hk'⟩ := hfh z' hz'
      have h1 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k, hk⟩
      have h2 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k', hk'⟩
      have h4 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j, false))
          (Sum.inr (j - 1, true)) := by
        rw [← addApex_φ_inr_false (M := CA.disc) (c := CD.c) j]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      have h3 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j - 1, true))
          (Sum.inr (j', false)) := h4.symm.trans (h1.symm.trans (h'.trans h2))
      obtain ⟨nn, hnn⟩ := CD.hseg (j - 1)
      rcases (addApex_face_apex_iff (M := CA.disc) hc CD.hB CD.hseg (j - 1) hnn _).1 h3 with
        h5 | h5 | ⟨_, _, h5⟩
      · simp at h5
      · have hjj : j' = j := by
          have h6 := Prod.mk.inj (Sum.inr_injective h5)
          rw [h6.1, sub_add_cancel]
        rw [CD.hb_face_firstHit hS hk, CD.hb_face_firstHit hS hk', hjj]
      · exact absurd h5 Sum.inr_ne_inl
    · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz' _).1 h'.symm
      cases Sum.inl_injective he
      exact (CD.hb_face_of_not_B hS hz' hze).symm
  · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz _).1 h'
    cases Sum.inl_injective he
    exact CD.hb_face_of_not_B hS hz hze
theorem heightB_core {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) (hS : S.IsSimple) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d) (hpos : CA.APos A)
    (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ)
    (hfstep : ∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z)
    (hfgap : ∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) :
    ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, (CD.K hMs hZ).IsLip φ ∧
      ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
        (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n),
        CD.Kk < n + 1 + i → i < n + 1 → CD.Kk < n + 1 + j → j < n + 1 →
        φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) - φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          (i : ℤ) - j - d := by
  classical
  obtain ⟨-, -, hSc, -, hE3'⟩ := CD.order hS
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  have hgd : g S.hOut - g S.hIn = d := by
    have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
    have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
      rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
      unfold TorusCoords.pairN
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
    rw [hpAB, hd] at hpair
    have hC : τ.curveCls S ≠ 0 := by
      intro h
      rw [h] at hSN
      simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
      omega
    have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
        τ.curveCls S = 0 := by
      rw [sub_smul, hpair, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
      linarith
    · exact absurd h hC
  have hbL : CA.bL = S.hIn := by
    have hgc : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)) :=
      fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x)))
    have hmono : ∀ k : Fin (CA.m + 1),
        g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
      intro k
      induction k using Fin.induction with
      | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
      | succ i ih =>
        have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
        rw [← CA.arc.same_face i] at h2
        linarith
    have hLR : g CA.bL ≤ g CA.bR := by
      have h := hmono (Fin.last CA.m)
      rwa [CA.arc.start, CA.arc.stop] at h
    rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
    · exfalso
      rw [hL, hR] at hLR
      linarith
    · exact hL
  obtain ⟨r₀, r₁, hE3⟩ := hE3' hbL
  obtain ⟨gt, hgt⟩ : ∃ gt : (CA.disc.addApex CD.m' CD.c).Face → ℤ,
      ∀ z, gt ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) = g (S.cut.face z) := by
    refine ⟨fun F => if h : ∃ z, (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) = F then
      g (S.cut.face h.choose) else 0, fun z => ?_⟩
    have h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) := ⟨z, rfl⟩
    show (if h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) then g (S.cut.face h.choose) else 0) = _
    rw [dif_pos h]
    exact congrArg g (CD.hb_face_wd hS h.choose_spec)
  obtain ⟨φ, hφ⟩ : ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, ∀ F, φ F = f F - gt F :=
    ⟨_, fun _ => rfl⟩
  have hφstep : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) =
      φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) + M.flow B e := by
    intro e
    rw [hφ, hφ, hfstep e, hgt, hgt, hg2 e, hflowAB e]
    ring
  refine ⟨φ, ?_, ?_⟩
  ·
    intro x x' hxx hxω
    have hω : ∀ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, true)) ≠
        (CA.disc.addApex CD.m' CD.c).vert x := by
      intro j h
      exact hxω (h.symm.trans (CA.disc.addApex_vert_inr_true j))
    have hx0 : ∃ x₀, (CA.disc.addApex CD.m' CD.c).vert x₀ = (CA.disc.addApex CD.m' CD.c).vert x ∧
        ∀ y, (CA.disc.addApex CD.m' CD.c).vert y = (CA.disc.addApex CD.m' CD.c).vert x →
          y ≠ x₀ → ∃ e, y = Sum.inl e := by
      by_cases h : ∃ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, false)) =
          (CA.disc.addApex CD.m' CD.c).vert x
      · obtain ⟨j, hj⟩ := h
        refine ⟨Sum.inr (j, false), hj, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exfalso
          apply hne
          have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 (hy.trans hj.symm)
          simp only [apexVLabel, Sum.inl.injEq] at h1
          rw [CD.hcv h1]
        · exact absurd hy (hω j')
      · push_neg at h
        refine ⟨x, rfl, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exact absurd hy (h j')
        · exact absurd hy (hω j')
    obtain ⟨x₀, hx₀v, hx₀⟩ := hx0
    have hfK : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α (Sum.inl e))) =
          -M.flow B e := by
      intro e
      show φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) = _
      rw [hφstep e]
      ring
    have hvert_inl : ∀ e e', (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') → M.vert e = M.vert e' := by
      intro e e' h
      have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 h
      simp only [apexVLabel, Sum.inl.injEq] at h1
      exact CA.vert_eq_of_disc_vert_eq h1
    have hfl3 : ∀ e, M.flow B e = -1 ∨ M.flow B e = 0 ∨ M.flow B e = 1 := by
      intro e
      unfold CMap.flow
      split_ifs <;> simp
    have hflp : ∀ e, M.flow B e = 1 → e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, zero_sub] at h
      split_ifs at h <;> omega
    have hfln : ∀ e, M.flow B e = -1 → M.α e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, sub_zero] at h
      split_ifs at h <;> omega
    refine hb_abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) φ
      (fun y => φ ((CA.disc.addApex CD.m' CD.c).face y) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α y)))
      (fun y => rfl) x₀ hx₀v ?_ ?_ ?_ rfl hxx.symm
    · intro y hy hne
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      simp only [hfK]
      rcases hfl3 e with h | h | h <;> rw [h] <;> norm_num
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : M.α e ∈ B := hfln e (by linarith)
      have h2 : M.α e' ∈ B := hfln e' (by linarith)
      have h3 : M.vert e = M.vert e' := hvert_inl e e' (hy.trans hy'.symm)
      have h4 := hB.in_unique h1 h2 (by
        show M.vert (M.α (M.α e)) = M.vert (M.α (M.α e'))
        rw [M.α_α', M.α_α', h3])
      rw [M.α.injective h4]
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : e ∈ B := hflp e (by linarith)
      have h2 : e' ∈ B := hflp e' (by linarith)
      rw [hB.out_unique h1 h2 (hvert_inl e e' (hy.trans hy'.symm))]
  ·
    intro i j hi hj hKi hi1 hKj hj1
    have hn := CD.hn
    have he1 := CD.he1
    have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
    have hmn : n + 1 ≤ CD.m' + 1 := by
      choose jf hjf using fun i => (hSc i).2
      have hinj : Injective jf := fun a b h =>
        VFCurve.outC_injective hS (by rw [← hjf a, ← hjf b, h])
      simpa using Fintype.card_le_of_injective jf hinj
    have hKk : n + 1 ≤ CD.Kk := by
      by_contra hlt
      push_neg at hlt
      have p1 : 2 * CD.Kk + CD.e1 - (n + 1) < CD.m' + 1 := by omega
      have h1 := (hE3 (n + 1) (by omega) p1 (by omega) le_rfl).2
      have p2 : 2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1 < CD.m' + 1 := by omega
      have h2 := (hE3 (2 * CD.Kk + CD.e1 - (n + 1) + 1) p2 (by omega) (by omega) (by omega)).1
      have e : (⟨2 * CD.Kk + CD.e1 - (n + 1), p1⟩ : Fin (CD.m' + 1)) =
          ⟨2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1, p2⟩ := Fin.ext (by simp)
      rw [e, h2] at h1
      exact VFCurve.inC_ne_outC hS _ _ h1.symm
    have htD : ∀ x : Fin (CD.K hMs hZ).n,
        (CD.K hMs hZ).tDart x = Sum.inr (-(Fin.cast hKn x), true) := fun x =>
      CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
        (Fin.cast hKn x)
    have hgapF : ∀ (x : Fin (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), x.val = y.val →
        (CD.K hMs hZ).gap x = (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-y)))) := by
      intro x y hxy
      have hy : Fin.cast hKn x = y := Fin.ext hxy
      rw [← (CD.K hMs hZ).face_α_tDart x, htD x, hy, addApex_α_inr, Bool.not_true,
        ← addApex_φ_inl_αc CA.disc hc (-y), face_φ]
      rfl
    have hφgap : ∀ (a : ℕ) (hx : a < (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), a = y.val →
        φ ((CD.K hMs hZ).gap ⟨a, hx⟩) =
          c0 + stripVal CD.Kk CD.e1 a - g (S.cut.face (M.α (CD.c (-y)))) := by
      intro a hx y hay
      rw [hφ, hfgap ⟨a, hx⟩, hgapF ⟨a, hx⟩ y hay, hgt]
    have hout : ∀ k, S.cut.face (M.α (S.outC k)) = S.hOut := by
      intro k
      show S.cut.face (S.cut.α (S.outC k)) = S.cut.cornerFace (S.outC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS k 0]
    have hin : ∀ k, S.cut.face (M.α (S.inC k)) = S.hIn := by
      intro k
      show S.cut.face (S.cut.α (S.inC k)) = S.cut.cornerFace (S.inC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS k 0]
    have hi₁ : i - 1 < CD.m' + 1 := hi
    have hp := (hE3 i hi₁ (by omega) hKi (by omega)).1
    have hpv : φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = c0 + i - g S.hOut := by
      rw [hφgap (i - 1) hi ⟨i - 1, hi₁⟩ rfl, hp, hout]
      have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
        unfold stripVal
        rw [if_pos (by omega)]
        omega
      rw [hsv]
    have hq2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by omega
    have hq := (hE3 (j + 1) (by omega) hq2 (by omega) (by omega)).2
    have hqv : φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) = c0 + j - g S.hIn := by
      rw [hφgap _ hj ⟨2 * CD.Kk + CD.e1 - (j + 1), hq2⟩
        (by change _ = 2 * CD.Kk + CD.e1 - (j + 1); omega), hq, hin]
      have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
        unfold stripVal
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      rw [hsv]
    rw [hpv, hqv]
    linarith
end CylDisc
end GNW.CMap
end

-- === MOD 163: GNW.TorusFoldConnComb ===
section
namespace GNW
lemma stripFoldNat_of_out {Kk e1 s e t : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (ht : t < Kk) (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) :
    stripFoldNat Kk e1 s e t = 2 * Kk + e1 - 1 - t := by
  unfold stripFoldNat stripNat
  split_ifs <;> omega
lemma not_inBlock_of_out {Kk e1 s e t : ℕ} (heK : e ≤ Kk) (ht : t < Kk)
    (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) : ¬ InBlock Kk e1 s e t := by
  unfold InBlock
  omega
theorem foldConn_of_tau {β γ : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (pF qF : Fin Kk → Fin n) (hpF : ∀ t, (pF t : ℕ) = t)
    (hqF : ∀ t, (qF t : ℕ) = 2 * Kk + e1 - 1 - t)
    (τ : Fin Kk → Fin Kk) (cyc : Fin Kk → γ)
    (h1 : ∀ t, π (qF t) = π (pF (τ t)))
    (h2 : ∀ t, cyc (τ t) = cyc t)
    (h3 : ∀ t t' : Fin Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 → t'.val + 1 ≤ e →
      cyc t = cyc t' → t = t')
    (h4 : ∀ t, ∃ t' : Fin Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧ cyc t' = cyc t)
    (h5 : ∀ t t', cyc t' = cyc t → ∃ a : ℕ, τ^[a] t = t')
    (h6 : ∀ x : Fin n, ∃ t, π x = π (pF t)) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  classical
  set Rout : Fin n → Fin n → Prop :=
    fun a b => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b with hRout
  have hpq : ∀ t : Fin Kk, ¬ (s ≤ t.val + 1 ∧ t.val + 1 ≤ e) → Rout (pF t) (qF t) := by
    intro t ht
    left
    refine ⟨?_, Fin.ext ?_⟩
    · rw [hpF]
      exact not_inBlock_of_out heK t.isLt ht
    · rw [hP', hpF, hqF]
      exact stripFoldNat_of_out hs hse heK t.isLt ht
  have hqp : ∀ t : Fin Kk, Rout (qF t) (pF (τ t)) := fun t => Or.inr (h1 t)
  have hchain : ∀ (a : ℕ) (t : Fin Kk),
      (∀ b < a, ¬ (s ≤ (τ^[b] t).val + 1 ∧ (τ^[b] t).val + 1 ≤ e)) →
      Relation.ReflTransGen Rout (pF t) (pF (τ^[a] t)) := by
    intro a
    induction a with
    | zero => intro t _; exact Relation.ReflTransGen.refl
    | succ a ih =>
      intro t hb
      have h0 := ih t (fun b hb' => hb b (by omega))
      have hstep : Relation.ReflTransGen Rout (pF (τ^[a] t)) (pF (τ^[a + 1] t)) := by
        rw [Function.iterate_succ_apply']
        exact (Relation.ReflTransGen.single (hpq _ (hb a (by omega)))).tail (hqp _)
      exact h0.trans hstep
  have hcyc_iter : ∀ (b : ℕ) (u : Fin Kk), cyc (τ^[b] u) = cyc u := by
    intro b
    induction b with
    | zero => intro u; rfl
    | succ b ih => intro u; rw [Function.iterate_succ_apply', h2, ih]
  refine stripFold_conn hs hse heK hn P' hP' π ?_ ?_
  ·
    intro i hi1 hi2 hsi hie
    set t : Fin Kk := ⟨i - 1, by omega⟩ with ht
    have htb : s ≤ t.val + 1 ∧ t.val + 1 ≤ e := by
      simp only [ht]
      omega
    have eq1 : (⟨2 * Kk + e1 - i, hi2⟩ : Fin n) = qF t := Fin.ext (by rw [hqF]; simp only [ht]; omega)
    have eq2 : (⟨i - 1, hi1⟩ : Fin n) = pF t := Fin.ext (by rw [hpF])
    rw [eq1, eq2]
    have hex : ∃ a, τ^[a] (τ t) = t := h5 (τ t) t (h2 t).symm
    have ha₀ : τ^[Nat.find hex] (τ t) = t := Nat.find_spec hex
    have hmin : ∀ b < Nat.find hex,
        ¬ (s ≤ (τ^[b] (τ t)).val + 1 ∧ (τ^[b] (τ t)).val + 1 ≤ e) := by
      intro b hb hin
      have hc : cyc (τ^[b] (τ t)) = cyc t := (hcyc_iter b (τ t)).trans (h2 t)
      exact Nat.find_min hex hb (h3 _ _ hin.1 hin.2 htb.1 htb.2 hc)
    have hc := hchain (Nat.find hex) (τ t) hmin
    rw [ha₀] at hc
    exact (Relation.ReflTransGen.single (hqp t)).trans hc
  ·
    intro x
    obtain ⟨t, ht⟩ := h6 x
    obtain ⟨t', ht'b, ht'c⟩ := h4 t
    have hex : ∃ a, s ≤ (τ^[a] t).val + 1 ∧ (τ^[a] t).val + 1 ≤ e := by
      obtain ⟨a, ha⟩ := h5 t t' ht'c
      exact ⟨a, by rw [ha]; exact ht'b⟩
    have hspec := Nat.find_spec hex
    have hc := hchain (Nat.find hex) t (fun b hb => Nat.find_min hex hb)
    refine ⟨(τ^[Nat.find hex] t).val + 1, by have := (τ^[Nat.find hex] t).isLt; omega,
      hspec.1, hspec.2, ?_⟩
    have eq : (⟨(τ^[Nat.find hex] t).val + 1 - 1, by have := (τ^[Nat.find hex] t).isLt; omega⟩ :
        Fin n) = pF (τ^[Nat.find hex] t) := Fin.ext (by rw [hpF]; simp)
    rw [eq]
    exact (Relation.ReflTransGen.single (show Rout x (pF t) from Or.inr ht)).trans hc
end GNW
end

-- === MOD 164: GNW.TorusFoldConn ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
lemma fc_not_out_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {x x' : D} (hx : x ∈ A) (hxs : CA.Split x) (hx' : M.α x' ∈ A)
    (hv : CA.disc.vert x = CA.disc.vert x') : False := by
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hx
  have hL : CA.Low x' := by
    have := CylArc.lk_low_of_mem hτ hA hSN hpos hx'
    rwa [M.α_α'] at this
  have hx's : CA.Split x' := CylArc.lk_split_of_disc_vert hv hxs
  obtain ⟨j, hj⟩ := CD.split x hxs
  rcases Nat.lt_or_ge j.val CD.Kk with h1 | h1
  · exact CylArc.lk_not_high_low hx's (CD.high j h1 x' (hv.symm.trans hj)) hL
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨h1, h2⟩) x hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hxs hH (CD.low j h2 h3 x hj)
  · exact (CD.mixed j (Or.inr h3) x hj).1 hH
lemma fc_exists_hi {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {d : D} (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ ∃ d1 ∈ A,
      CA.disc.vert d1 = CA.disc.vert (CD.c (-j)) ∧ M.vert d1 = M.vert d := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos hd
  have hd1s : CA.Split d1 := (CA.split_iff_of_vert_eq hd1v).2 hd
  obtain ⟨j, hj⟩ := CD.split d1 hd1s
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hd1A
  refine ⟨j, ?_, d1, hd1A, hj, hd1v⟩
  by_contra hjK
  have hjK' : CD.Kk ≤ j.val := not_lt.1 hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨hjK', h2⟩) d1 hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hd1s hH (CD.low j h2 h3 d1 hj)
  · exact (CD.mixed j (Or.inr h3) d1 hj).1 hH
lemma fc_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  exact ⟨d1, hd1A, CD.high_all j hj d1 hd1v (CylArc.lk_high_of_mem hτ hA hSN hpos hd1A)⟩
lemma fc_exists_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (h1 : CD.Kk + CD.e1 ≤ j.val) (h2 : j.val < 2 * CD.Kk + CD.e1) :
    ∃ e ∈ A, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert (CD.c (-j)))).2 ⟨d1, hd1A, hd1v⟩
  exact ⟨e1, he1A, CD.low_all j h1 h2 (M.α e1) he1v (CylArc.lk_low_of_mem hτ hA hSN hpos he1A)⟩
lemma fc_K_t (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (i : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t i = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-i))) := by
  rw [CA.disc.addApex_vert_inl CD.lk_hc]
  exact CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg i
lemma fc_mem_AK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.AK A ↔ ∃ y, x = Sum.inl y ∧ (y ∈ A ∨ M.α y ∈ A) := by
  unfold AK
  simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, rfl, ?_⟩
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact Or.inl hy
    · right
      rwa [M.α_α']
  · rintro ⟨y, rfl, hy⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr ⟨M.α y, hy, M.α_α' y⟩
lemma fc_seg {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) {o : D} (ho : o ∈ A)
    (hov : CA.disc.vert o = CA.disc.vert (CD.c (-j))) {R : ℕ}
    (hR : CA.Split (M.α ((M.famNext A)^[R] o)))
    (hRmin : ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] o))) :
    M.head ((M.famNext A)^[R] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
  have hos : CA.Split o := CylArc.lk_split_of_disc_vert hov.symm (CD.term_split (-j))
  have hfr : ∀ r, (M.famNext A)^[r] o ∈ A := hA.famNext_iterate_mem ho
  have hstep : ∀ y y', (∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o)) →
      (y' ∈ A ∨ M.α y' ∈ A) → CA.disc.vert y' = CA.disc.vert (M.α y) →
      ∃ r, r ≤ R ∧ (y' = (M.famNext A)^[r] o ∨ M.α y' = (M.famNext A)^[r] o) := by
    rintro y y' ⟨r, hrR, hy | hy⟩ hy' hv
    · subst hy
      have hMv : M.vert y' = M.head ((M.famNext A)^[r] o) := CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · rcases Nat.lt_or_ge r R with hr | hr
        · refine ⟨r + 1, by omega, Or.inl ?_⟩
          rw [Function.iterate_succ_apply']
          exact (hA.famNext_eq_of (hfr r) hy' hMv).symm
        · have hrR' : r = R := by omega
          subst hrR'
          exact (CD.fc_not_out_in hτ hA hSN hpos hy' ((CA.split_iff_of_vert_eq hMv).2 hR)
            (by rw [M.α_α']; exact hfr r) hv).elim
      · refine ⟨r, hrR, Or.inr ?_⟩
        exact hA.in_unique hy' (hfr r) (by rw [CMap.head_α]; exact hMv)
    · have hMv : M.vert y' = M.vert ((M.famNext A)^[r] o) := by
        rw [← hy]; exact CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · exact ⟨r, hrR, Or.inl (hA.out_unique hy' (hfr r) hMv)⟩
      · rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy'
            (by rw [hv, hy]; rfl)).elim
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          refine ⟨r', by omega, Or.inr ?_⟩
          apply hA.in_unique hy' (hfr r')
          rw [CMap.head_α, hMv, Function.iterate_succ_apply']
          exact hA.vert_famNext (hfr r')
  have hall : ∀ z, (CA.disc.addApex CD.m' CD.c).FReach (CD.AK A) ((CD.K hMs hZ).t j) z →
      ∀ y, (y ∈ A ∨ M.α y ∈ A) → (CA.disc.addApex CD.m' CD.c).vert (Sum.inl y) = z →
        ∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o) := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy hyz
      rw [CD.fc_K_t hMs hZ j, CD.lk_vert_inl] at hyz
      rcases hy with hy | hy
      · exact ⟨0, Nat.zero_le _, Or.inl
          (hA.out_unique hy ho (CA.vert_eq_of_disc_vert_eq (hyz.trans hov.symm)))⟩
      · exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy (hov.trans hyz.symm)).elim
    | tail _ hst ih =>
      obtain ⟨d, hd, hdv, hdh⟩ := hst
      obtain ⟨y, rfl, hy⟩ := CD.fc_mem_AK.1 hd
      have hSy := ih y hy hdv
      intro y' hy' hy'w
      have hv : CA.disc.vert y' = CA.disc.vert (M.α y) := by
        have h := hdh.trans hy'w.symm
        rw [CD.lk_head_inl] at h
        exact h.symm
      exact hstep y y' hSy hy' hv
  have hreach := hFlink.conn j
  have hπj : (CD.pairing.π j).val = 2 * CD.Kk + CD.e1 - 1 - j.val := by
    show stripNat CD.Kk CD.e1 j = _
    unfold stripNat
    simp [hj]
  obtain ⟨e', he'A, he'v⟩ := CD.fc_exists_in hτ hA hSN hpos (CD.pairing.π j) (by omega) (by omega)
  obtain ⟨r, hrR, h | h⟩ := hall _ hreach (M.α e') (Or.inr (by rw [M.α_α']; exact he'A))
    (by rw [CD.fc_K_t hMs hZ, CD.lk_vert_inl]; exact he'v)
  · exact (hA.α_not_mem _ he'A (by rw [h]; exact hfr r)).elim
  · rw [M.α_α'] at h
    have hhead : M.head ((M.famNext A)^[r] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
      rw [← h]
      exact CA.vert_eq_of_disc_vert_eq he'v
    have hrR' : r = R := by
      by_contra hne
      exact hRmin r (lt_of_le_of_ne hrR hne)
        ((CA.split_iff_of_vert_eq hhead).2 (CD.term_split _))
    rw [← hrR']
    exact hhead
theorem fold_conn_core {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ}
    (hk : (M.famCycles A).card = k)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1) :
    ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => (CD.foldPairing s e hs hse heK).π a = b ∨
        M.vert (CD.c (-a)) = M.vert (CD.c (-b))) a b := by
  classical
  have hn := CD.hn
  obtain ⟨pF, hpF⟩ : ∃ pF : Fin CD.Kk → Fin (CD.m' + 1), ∀ t, (pF t : ℕ) = t :=
    ⟨fun t => ⟨t, by have := t.isLt; omega⟩, fun t => rfl⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : Fin CD.Kk → Fin (CD.m' + 1),
      ∀ t, (qF t : ℕ) = 2 * CD.Kk + CD.e1 - 1 - t :=
    ⟨fun t => ⟨2 * CD.Kk + CD.e1 - 1 - t, by have := t.isLt; omega⟩, fun t => rfl⟩
  have hpq : ∀ t, CD.pairing.π (pF t) = qF t := by
    intro t
    apply Fin.ext
    show stripNat CD.Kk CD.e1 (pF t) = _
    rw [hpF, hqF]
    unfold stripNat
    simp [t.isLt]
  have hhi : ∀ t, ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-(pF t))) :=
    fun t => CD.fc_exists_out hτ hA hSN hpos (pF t) (by rw [hpF]; exact t.isLt)
  choose o hoA hov using hhi
  have hos : ∀ t, CA.Split (o t) := fun t =>
    CylArc.lk_split_of_disc_vert (hov t).symm (CD.term_split _)
  have hoinj : ∀ t t', o t = o t' → t = t' := by
    intro t t' h
    have h1 : CA.disc.vert (CD.c (-(pF t))) = CA.disc.vert (CD.c (-(pF t'))) := by
      rw [← hov t, ← hov t', h]
    have h2 := neg_injective (CD.hcv h1)
    apply Fin.ext
    rw [← hpF t, ← hpF t', h2]
  have hfr : ∀ t r, (M.famNext A)^[r] (o t) ∈ A := fun t => hA.famNext_iterate_mem (hoA t)
  have hRex : ∀ t, ∃ R, CA.Split (M.α ((M.famNext A)^[R] (o t))) ∧
      ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
    intro t
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have hex : ∃ r, CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
      have h := hN (o t) (hoA t)
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      have hv : M.vert (o t) = M.head ((M.famNext A)^[N - 1] (o t)) := by
        rw [← hA.vert_famNext (hfr t (N - 1)), h]
      exact ⟨N - 1, (CA.split_iff_of_vert_eq hv).1 (hos t)⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  choose R hR hRmin using hRex
  have htnex : ∀ t, ∃ t' : Fin CD.Kk,
      M.vert (CD.c (-(pF t'))) = M.head ((M.famNext A)^[R t] (o t)) := by
    intro t
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (hR t)
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj']
    exact (CA.vert_eq_of_disc_vert_eq hd1).symm.trans hd1v
  choose tn htn using htnex
  have hseg : ∀ t, M.head ((M.famNext A)^[R t] (o t)) = M.vert (CD.c (-(qF t))) := by
    intro t
    rw [← hpq t]
    exact CD.fc_seg hτ hA hSN hpos hMs hZ hFlink (pF t) (by rw [hpF]; exact t.isLt) (hoA t)
      (hov t) (hR t) (hRmin t)
  have hnext : ∀ t, M.famNext A ((M.famNext A)^[R t] (o t)) = o (tn t) := by
    intro t
    apply hA.famNext_eq_of (hfr t (R t)) (hoA (tn t))
    rw [CA.vert_eq_of_disc_vert_eq (hov (tn t)), htn t]
  have h1 : ∀ t, M.vert (CD.c (-(qF t))) = M.vert (CD.c (-(pF (tn t)))) := by
    intro t
    rw [htn t, hseg t]
  have h2 : ∀ t, M.famCycle A (o (tn t)) = M.famCycle A (o t) := by
    intro t
    apply hA.famCycle_eq_of_mem (hoA t)
    refine IsFamily.mem_famCycle.2 ⟨hoA _, R t + 1, ?_⟩
    rw [Function.iterate_succ_apply', hnext]
  obtain ⟨-, -, -, ⟨r₀, r₁, hE3⟩, -⟩ := CD.order hS
  have hblk : ∀ t : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e →
      M.vert (o t) = S.vertex ⟨(r₀ + (t.val + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro t h1 h2
    have hi : t.val + 1 - 1 < CD.m' + 1 := by have := t.isLt; omega
    have hi' : 2 * CD.Kk + CD.e1 - (t.val + 1) < CD.m' + 1 := by omega
    have hE := (hE3 (t.val + 1) hi hi' (by omega) (by omega)).1
    have hpe : (⟨t.val + 1 - 1, hi⟩ : Fin (CD.m' + 1)) = pF t := Fin.ext (by rw [hpF]; simp)
    rw [hpe] at hE
    rw [CA.vert_eq_of_disc_vert_eq (hov t), hE]
  have hkN : (k : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    have hclsA : τ.cls A = k • a := by
      rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
    rw [hSN, hclsA]
    refine ⟨det a (τ.curveCls S), ?_⟩
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have h3 : ∀ t t' : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 →
      t'.val + 1 ≤ e → M.famCycle A (o t) = M.famCycle A (o t') → t = t' := by
    intro t t' h1 h2 h1' h2' hcc
    have hC : M.famCycle A (o t) ∈ M.famCycles A :=
      IsFamily.mem_famCycles_iff.2 ⟨o t, hoA t, rfl⟩
    have hd := TorusCoords.dvd_sub_of_mem_cyc hτ hA hcyc hk S hSN hC
      ⟨o t, IsFamily.self_mem_famCycle (hoA t), hblk t h1 h2⟩
      ⟨o t', by rw [hcc]; exact IsFamily.self_mem_famCycle (hoA t'), hblk t' h1' h2'⟩
    obtain ⟨c1, hc1⟩ := hd
    obtain ⟨c2, hc2⟩ := hkN
    have e1 := Nat.mod_add_div (r₀ + (t.val + 1)) (n + 1)
    have e2 := Nat.mod_add_div (r₀ + (t'.val + 1)) (n + 1)
    have e1' : (((r₀ + (t.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t.val : ℤ) + 1) := by exact_mod_cast e1
    have e2' : (((r₀ + (t'.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t'.val : ℤ) + 1) := by exact_mod_cast e2
    have hdiff : (k : ℤ) ∣ (t.val : ℤ) - t'.val := by
      refine ⟨c1 + c2 * ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)), ?_⟩
      simp only at hc1
      linear_combination e2' - e1' + hc1 + ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)) * hc2
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiff (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  have h4 : ∀ t : Fin CD.Kk, ∃ t' : Fin CD.Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧
      M.famCycle A (o t') = M.famCycle A (o t) := by
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Finset D, ∀ x (hx : x < CD.Kk), g x = M.famCycle A (o ⟨x, hx⟩) :=
      ⟨fun x => if hx : x < CD.Kk then M.famCycle A (o ⟨x, hx⟩) else ∅,
        fun x hx => by simp [hx]⟩
    have hsub : (Finset.Ico (s - 1) e).image g ⊆ M.famCycles A := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      rw [Finset.mem_Ico] at hx
      rw [hg x (by omega)]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA _, rfl⟩
    have hinj : Set.InjOn g (Finset.Ico (s - 1) e : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hxK : x < CD.Kk := by omega
      have hyK : y < CD.Kk := by omega
      rw [hg x hxK, hg y hyK] at hxy
      have := h3 ⟨x, hxK⟩ ⟨y, hyK⟩ (by show s ≤ x + 1; omega) (by show x + 1 ≤ e; omega)
        (by show s ≤ y + 1; omega) (by show y + 1 ≤ e; omega) hxy
      exact congrArg Fin.val this
    have hcard : ((Finset.Ico (s - 1) e).image g).card = k := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
    have heq : (Finset.Ico (s - 1) e).image g = M.famCycles A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hk])
    intro t
    have hC : M.famCycle A (o t) ∈ (Finset.Ico (s - 1) e).image g := by
      rw [heq]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA t, rfl⟩
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 hC
    rw [Finset.mem_Ico] at hx
    have hxK : x < CD.Kk := by omega
    refine ⟨⟨x, hxK⟩, ⟨by show s ≤ x + 1; omega, by show x + 1 ≤ e; omega⟩, ?_⟩
    rw [← hg x hxK]
    exact hgx
  have h5 : ∀ t t' : Fin CD.Kk, M.famCycle A (o t') = M.famCycle A (o t) →
      ∃ a : ℕ, tn^[a] t = t' := by
    intro t t' hcc
    have hmem : o t' ∈ M.famCycle A (o t) := by
      rw [← hcc]
      exact IsFamily.self_mem_famCycle (hoA t')
    obtain ⟨-, m, hm⟩ := IsFamily.mem_famCycle.1 hmem
    have hclaim : ∀ m, ∃ a r, r ≤ R (tn^[a] t) ∧
        (M.famNext A)^[m] (o t) = (M.famNext A)^[r] (o (tn^[a] t)) := by
      intro m
      induction m with
      | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
      | succ m ih =>
        obtain ⟨a, r, hr, h⟩ := ih
        rcases Nat.lt_or_ge r (R (tn^[a] t)) with hlt | hge
        · refine ⟨a, r + 1, hlt, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h,
            Function.iterate_succ_apply' (M.famNext A) r]
        · have hrR : r = R (tn^[a] t) := by omega
          refine ⟨a + 1, 0, Nat.zero_le _, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h, hrR, hnext,
            Function.iterate_zero_apply, Function.iterate_succ_apply' tn]
    obtain ⟨a, r, hr, h⟩ := hclaim m
    rw [hm] at h
    refine ⟨a, ?_⟩
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      exact (hoinj _ _ h).symm
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exfalso
      have hv : M.vert (o t') = M.head ((M.famNext A)^[r'] (o (tn^[a] t))) := by
        rw [h, Function.iterate_succ_apply', hA.vert_famNext (hfr _ r')]
      exact hRmin (tn^[a] t) r' (by omega) ((CA.split_iff_of_vert_eq hv).1 (hos t'))
  have h6 : ∀ x : Fin (CD.m' + 1), ∃ t, M.vert (CD.c (-x)) = M.vert (CD.c (-(pF t))) := by
    intro x
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (CD.term_split (-x))
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj', ← hd1v]
    exact CA.vert_eq_of_disc_vert_eq hd1
  exact foldConn_of_tau hs hse heK CD.hn (CD.foldPairing s e hs hse heK) (fun j => rfl)
    (fun x => M.vert (CD.c (-x))) pF qF hpF hqF tn (fun t => M.famCycle A (o t))
    h1 h2 h3 h4 h5 h6
end CylDisc
end GNW.CMap
end

-- === MOD 167: GNW.TorusFold ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 800000 in
theorem fold_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (CA : CylArc S) (hpos : CA.APos A) (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < (CD.K ρ.toCMap_isSimple hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K ρ.toCMap_isSimple hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K ρ.toCMap_isSimple hZ).faceDist ((CD.K ρ.toCMap_isSimple hZ).gap ⟨i - 1, hi⟩)
        ((CD.K ρ.toCMap_isSimple hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  set K := CD.K hMs hZ with hKdef
  have hn : K.n = 2 * CD.Kk + CD.e1 + CD.e2 := CD.hn
  obtain ⟨f, c0, hfL, -, hfgap, hFf, hFlink⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  set P' := CD.foldPairing s e hs hse heK with hP'def
  obtain ⟨F'', hF'', hT''⟩ := K.exists_fold_tutte CD.he1 CD.he2 hs hse heK hn CD.pairing P'
    (fun j => rfl) (fun j => rfl) (CD.AK A) hFlink f hfL c0 hfgap hFf hdist
  have hfix : ∀ j, P'.π j = j ↔ CD.pairing.π j = j := by
    intro j
    have hj := j.isLt
    have h1 := CD.hn
    have h2 := CD.he1
    have h3 := CD.he2
    simp only [hP'def, CylDisc.foldPairing, CylDisc.pairing, Fin.ext_iff]
    unfold stripFoldNat stripNat
    split_ifs <;> omega
  have hspan := CD.spans' h4 hnp ρ hZ P' hfix F'' hF'' hT''
  exact CD.isHamiltonian_of_spanning h4 ρ hZ P' hfix F'' hF'' hspan
    (CD.fold_conn_core hT hMs hZ hτ hS hA hcyc hk hSA hpos hFlink hs hse heK hek hs0 heN)
end GNW.CMap.TorusCoords
end

-- === MOD 168: GNW.TorusFiveAbstract ===
section
namespace GNW.Five
open GNW
universe u
public structure RowGraph : Type (u + 1) where
  X : Type u
  add : X → ℤ × ℤ → X
  add_zero : ∀ g, add g 0 = g
  add_add : ∀ g v w, add (add g v) w = add g (v + w)
  add_inj : ∀ g v w, add g v = add g w → v = w
  row : X → ℤ
  Acls : ℤ × ℤ
  row_add : ∀ g w, row (add g w) = row g + det Acls w
  next : Equiv.Perm X
  row_next : ∀ g, row (next g) = row g
  next_add : ∀ g w, next (add g w) = add (next g) w
  same_row : ∀ g h, row g = row h → ∃ k : ℤ, (next ^ k) g = h
  next_pow_ne : ∀ g (k : ℤ), k ≠ 0 → (next ^ k) g ≠ g
  arc : X → X → Prop
  arc_next : ∀ g, arc g (next g)
  arc_row : ∀ g h, arc g h → row h ≤ row g + 1 ∧ row g ≤ row h + 1
  arc_add : ∀ g h w, arc g h → arc (add g w) (add h w)
  Γ : ℤ × ℤ
  T : ℤ × ℤ
  hTΓ : det T Γ = 1
  k : ℕ
  ℓ : ℕ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  hσk : (k : ℤ) ≤ det Acls T
  hβ : (k : ℤ) + ℓ - 1 ≤ det Acls Γ - det Acls T
  hNkℓ : (k : ℤ) * ℓ ≤ det Acls Γ
  seven : ∀ g w, Relation.ReflTransGen arc g (add g w) →
    0 ≤ det w Γ ∧ (det w Γ = 0 → ∃ j : ℕ, w = (j : ℤ) • Γ)
  cycΓ : ∃ g, Relation.ReflTransGen arc g (add g Γ)
namespace RowGraph
variable (Rg : RowGraph)
public def Reach : Rg.X → Rg.X → Prop := Relation.ReflTransGen Rg.arc
public structure IsSep (R : Set Rg.X) : Prop where
  closed : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R
  shiftT : ∀ g, g ∈ R → Rg.add g Rg.T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R ∧ Rg.add ((Rg.next ^ k) g) (-Rg.T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∉ R
public def ShortArc : Prop :=
  ∀ R : Set Rg.X, Rg.IsSep R → ∀ g h, g ∈ R → Rg.Reach g h →
    ((Rg.ℓ : ℤ) ≤ Rg.row g - Rg.row h → Rg.add h (-Rg.T) ∈ R) ∧
    (2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row g - Rg.row h - 1 → Rg.add h (-(2 • Rg.T)) ∈ R)
public def RewiringPoints (Pm Qm : Rg.X) : Prop :=
  let P := Rg.next Pm
  let Q := Rg.next Qm
  Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) ∧
  Rg.Reach Pm Qm ∧ Rg.Reach P Q ∧ ¬ Rg.Reach P Qm ∧
  (∀ h : ℤ, ¬ Rg.Reach P (Rg.add Qm (h • Rg.Γ))) ∧
  (∀ h : ℤ, h ≤ -1 → ¬ Rg.Reach P (Rg.add Qm (Rg.T + h • Rg.Γ))) ∧
  (∀ w : ℤ × ℤ, w ≠ 0 → ∀ g,
    ((Rg.Reach P g ∧ Rg.Reach g Q) ∨ (Rg.Reach Pm g ∧ Rg.Reach g Qm)) →
    ¬ ((Rg.Reach P (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Q) ∨
       (Rg.Reach Pm (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Qm))) ∧
  (∃ R : Set Rg.X, Rg.IsSep R ∧ P ∈ R ∧ Pm ∉ R ∧ Q ∈ R ∧ Qm ∉ R)
end RowGraph
namespace Rew
variable {Rg : RowGraph}
lemma det_zsmul_r (x y : ℤ × ℤ) (a : ℤ) : det x (a • y) = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma det_zsmul_l (x y : ℤ × ℤ) (a : ℤ) : det (a • x) y = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
variable (Rg) in
lemma k_ge : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
variable (Rg) in
lemma l_ge : (2 : ℤ) ≤ Rg.ℓ := by exact_mod_cast Rg.hℓ2
variable (Rg) in
lemma N_pos : 0 < det Rg.Acls Rg.Γ := by
  nlinarith [Rg.hNkℓ, k_ge Rg, l_ge Rg]
variable (Rg) in
lemma decompTΓ (X : ℤ × ℤ) : X = det X Rg.Γ • Rg.T + det Rg.T X • Rg.Γ := by
  have h := Rg.hTΓ
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h
lemma eq_of_det_one {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : w = Rg.T + det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, one_smul]
lemma eq_of_det_zero {w : ℤ × ℤ} (hw : det w Rg.Γ = 0) : w = det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, zero_smul, zero_add]
lemma reach_refl (g : Rg.X) : Rg.Reach g g := Relation.ReflTransGen.refl
lemma reach_trans {a b c : Rg.X} (h1 : Rg.Reach a b) (h2 : Rg.Reach b c) : Rg.Reach a c :=
  Relation.ReflTransGen.trans h1 h2
lemma reach_arc {a b : Rg.X} (h : Rg.arc a b) : Rg.Reach a b := Relation.ReflTransGen.single h
lemma reach_next (g : Rg.X) : Rg.Reach g (Rg.next g) := reach_arc (Rg.arc_next g)
lemma reach_congr {a b a' b' : Rg.X} (h : Rg.Reach a b) (ha : a = a') (hb : b = b') :
    Rg.Reach a' b' := by
  subst ha; subst hb; exact h
lemma reach_shift {a b : Rg.X} (h : Rg.Reach a b) (v : ℤ × ℤ) :
    Rg.Reach (Rg.add a v) (Rg.add b v) := by
  unfold RowGraph.Reach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Rg.arc_add _ _ _ hbc)
lemma shift_cancel (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g v) (-v) = g := by
  rw [Rg.add_add, add_neg_cancel, Rg.add_zero]
lemma shift_cancel' (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g (-v)) v = g := by
  rw [Rg.add_add, neg_add_cancel, Rg.add_zero]
lemma shift_comm (g : Rg.X) (v w : ℤ × ℤ) :
    Rg.add (Rg.add g v) w = Rg.add (Rg.add g w) v := by
  rw [Rg.add_add, Rg.add_add, add_comm]
lemma reach_mem {R : Set Rg.X} (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) {g h : Rg.X}
    (hr : Rg.Reach g h) (hg : g ∈ R) : h ∈ R := by
  unfold RowGraph.Reach at hr
  induction hr with
  | refl => exact hg
  | tail _ hbc ih => exact hcl _ _ ih hbc
lemma reach_iter {g : Rg.X} {v : ℤ × ℤ} (h : Rg.Reach g (Rg.add g v)) (n : ℕ) :
    Rg.Reach g (Rg.add g ((n : ℤ) • v)) := by
  induction n with
  | zero => simpa [Rg.add_zero] using reach_refl g
  | succ n ih =>
    have h2 := reach_shift ih v
    rw [Rg.add_add] at h2
    have e : ((n + 1 : ℕ) : ℤ) • v = (n : ℤ) • v + v := by push_cast; rw [add_smul, one_smul]
    rw [e]
    exact reach_trans h h2
lemma reach_cross {x y : Rg.X} (h : Rg.Reach x y) :
    ∀ r : ℤ, Rg.row x ≤ r → r ≤ Rg.row y → ∃ z, Rg.Reach x z ∧ Rg.Reach z y ∧ Rg.row z = r := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => intro r h1 h2; exact ⟨x, reach_refl x, reach_refl x, le_antisymm h1 h2⟩
  | @tail b c hxb hbc ih =>
    intro r h1 h2
    by_cases hr : r ≤ Rg.row b
    · obtain ⟨z, hxz, hzb, hz⟩ := ih r h1 hr
      exact ⟨z, hxz, reach_trans hzb (reach_arc hbc), hz⟩
    · have := (Rg.arc_row b c hbc).1
      exact ⟨c, Relation.ReflTransGen.tail hxb hbc, reach_refl c, by omega⟩
lemma reach_pow (g : Rg.X) (n : ℕ) : Rg.Reach g ((Rg.next ^ n) g) := by
  induction n with
  | zero => simpa using reach_refl g
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact reach_trans ih (reach_next _)
lemma reach_of_pow {z y : Rg.X} {n : ℕ} (h : (Rg.next ^ n) z = y) : Rg.Reach z y := by
  subst h; exact reach_pow z n
lemma row_pow (n : ℕ) (g : Rg.X) : Rg.row ((Rg.next ^ n) g) = Rg.row g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Rg.row_next, ih]
lemma pow_shift (n : ℕ) (g : Rg.X) (v : ℤ × ℤ) :
    (Rg.next ^ n) (Rg.add g v) = Rg.add ((Rg.next ^ n) g) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, Rg.next_add]
lemma row_zpow (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, row_pow]
  · have h := row_pow n ((Rg.next ^ (-(n : ℤ))) g)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    exact h.symm
lemma row_cases {z y : Rg.X} (h : Rg.row z = Rg.row y) :
    (∃ n : ℕ, (Rg.next ^ n) z = y) ∨ (∃ n : ℕ, (Rg.next ^ n) (Rg.next y) = z) := by
  obtain ⟨j, hj⟩ := Rg.same_row z y h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · left; exact ⟨n, by rwa [zpow_natCast] at hj⟩
  · have hz : (Rg.next ^ n) y = z := by
      rw [← hj, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rcases n with _ | n
    · left; exact ⟨0, by simpa using hz.symm⟩
    · right; refine ⟨n, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hz
public def RG (x y : Rg.X) : Prop := ∃ a : ℤ, Rg.Reach x (Rg.add y (a • Rg.Γ))
public def InC (g₀ x : Rg.X) : Prop := RG x g₀ ∧ RG g₀ x
public def C1 (g₀ y : Rg.X) : Prop := InC g₀ (Rg.add y (-Rg.T))
public def IsLeft (g₀ y : Rg.X) : Prop :=
  C1 g₀ y ∧ ∀ z, C1 g₀ z → Rg.row z = Rg.row y → ∃ n : ℕ, (Rg.next ^ n) y = z
lemma RG_refl (x : Rg.X) : RG x x := ⟨0, by rw [zero_smul, Rg.add_zero]; exact reach_refl x⟩
lemma RG_of_reach {x y : Rg.X} (h : Rg.Reach x y) : RG x y :=
  ⟨0, by rw [zero_smul, Rg.add_zero]; exact h⟩
lemma RG_trans {x y z : Rg.X} (h1 : RG x y) (h2 : RG y z) : RG x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨b + a, ?_⟩
  have h := reach_shift hb (a • Rg.Γ)
  rw [Rg.add_add, ← add_smul] at h
  exact reach_trans ha h
lemma RG_shift {x y : Rg.X} (h : RG x y) (v : ℤ × ℤ) : RG (Rg.add x v) (Rg.add y v) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [shift_comm]; exact reach_shift ha v⟩
lemma RG_addΓ_right {x y : Rg.X} (a : ℤ) : RG x (Rg.add y (a • Rg.Γ)) ↔ RG x y := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨a + b, by rwa [Rg.add_add, ← add_smul] at hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Rg.add_add, ← add_smul, show a + (b - a) = b by ring]; exact hb
lemma RG_addΓ_left {x y : Rg.X} (a : ℤ) : RG (Rg.add x (a • Rg.Γ)) y ↔ RG x y := by
  constructor
  · intro h
    have h2 := RG_shift h (-(a • Rg.Γ))
    rw [shift_cancel, ← neg_smul, RG_addΓ_right] at h2
    exact h2
  · intro h
    have h2 := RG_shift h (a • Rg.Γ)
    rwa [RG_addΓ_right] at h2
lemma InC_of {g₀ u u' x : Rg.X} (hu : InC g₀ u) (hu' : InC g₀ u') (h1 : RG u x) (h2 : RG x u') :
    InC g₀ x :=
  ⟨RG_trans h2 hu'.1, RG_trans hu.2 h1⟩
lemma InC_addΓ {g₀ x : Rg.X} (a : ℤ) : InC g₀ (Rg.add x (a • Rg.Γ)) ↔ InC g₀ x := by
  unfold InC; rw [RG_addΓ_left, RG_addΓ_right]
lemma C1_shiftT {g₀ x : Rg.X} : C1 g₀ (Rg.add x Rg.T) ↔ InC g₀ x := by
  unfold C1; rw [shift_cancel]
lemma C1_addΓ {g₀ y : Rg.X} {a : ℤ} : C1 g₀ (Rg.add y (a • Rg.Γ)) ↔ C1 g₀ y := by
  unfold C1; rw [shift_comm, InC_addΓ]
section Cycle
variable {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ))
include hg₀
lemma InC_large {x y : Rg.X} (hx : InC g₀ x) (hy : InC g₀ y) :
    ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → Rg.Reach x (Rg.add y (t • Rg.Γ)) := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.2
  refine ⟨a + b, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t - a - b :=
    ⟨(t - a - b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 := reach_shift (reach_iter hg₀ n) (a • Rg.Γ)
  have h2 := reach_shift hb ((n : ℤ) • Rg.Γ + a • Rg.Γ)
  rw [Rg.add_add] at h1 h2
  refine reach_trans ha (reach_trans h1 ?_)
  have e : t • Rg.Γ = b • Rg.Γ + ((n : ℤ) • Rg.Γ + a • Rg.Γ) := by
    rw [← add_smul, ← add_smul, hn]; congr 1; ring
  rw [e]; exact h2
lemma class_order {c c' : Rg.X} (hc : InC g₀ c) (hc' : InC g₀ c') {v v' : ℤ × ℤ}
    (h : Rg.Reach (Rg.add c v) (Rg.add c' v')) : det v Rg.Γ ≤ det v' Rg.Γ := by
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc' hc
  have h1 := reach_trans h (reach_shift (ht t₀ le_rfl) v')
  have e : Rg.add (Rg.add c (t₀ • Rg.Γ)) v' = Rg.add (Rg.add c v) (t₀ • Rg.Γ + v' - v) := by
    ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
  rw [e] at h1
  have h2 := (Rg.seven _ _ h1).1
  simp only [sub_eq_add_neg, GNW.det_add_left, GNW.det_neg_left, det_zsmul_l, GNW.det_self,
    mul_zero, zero_add] at h2
  linarith
lemma C1_not_reach {z x : Rg.X} (hz : C1 g₀ z) (hx : InC g₀ x) : ¬ Rg.Reach z x := by
  intro h
  have h' : Rg.Reach (Rg.add (Rg.add z (-Rg.T)) Rg.T) (Rg.add x 0) := by
    rw [shift_cancel', Rg.add_zero]; exact h
  have := class_order hg₀ hz hx h'
  rw [Rg.hTΓ, GNW.det_zero_left] at this
  omega
lemma exists_InC_row (r : ℤ) : ∃ x, InC g₀ x ∧ Rg.row x = r := by
  have hN := N_pos Rg
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hg₀ (Rg.row g₀ + (r - Rg.row g₀) % det Rg.Acls Rg.Γ)
    (by have := Int.emod_nonneg (r - Rg.row g₀) hN.ne'; linarith)
    (by have := Int.emod_lt_of_pos (r - Rg.row g₀) hN; rw [Rg.row_add]; linarith)
  refine ⟨Rg.add z (((r - Rg.row g₀) / det Rg.Acls Rg.Γ) • Rg.Γ), ?_, ?_⟩
  · rw [InC_addΓ]
    exact ⟨⟨1, by rw [one_smul]; exact hz2⟩, RG_of_reach hz1⟩
  · rw [Rg.row_add, det_zsmul_r, hz]
    have := Int.emod_add_ediv_mul (r - Rg.row g₀) (det Rg.Acls Rg.Γ)
    linarith
lemma exists_left (r : ℤ) : ∃ y, IsLeft g₀ y ∧ Rg.row y = r := by
  obtain ⟨x₀, hx₀, hr₀⟩ := exists_InC_row hg₀ r
  obtain ⟨x₁, hx₁, hr₁⟩ := exists_InC_row hg₀ (r - det Rg.Acls Rg.T)
  obtain ⟨j₁, hj₁⟩ := Rg.same_row x₀ (Rg.add x₁ Rg.T) (by rw [Rg.row_add, hr₀, hr₁]; ring)
  have hbdd : ∃ b : ℤ, ∀ j : ℤ, C1 g₀ ((Rg.next ^ j) x₀) → b ≤ j := by
    refine ⟨0, fun j hj => ?_⟩
    by_contra hneg
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -j by omega)
    apply C1_not_reach hg₀ hj hx₀
    refine reach_of_pow (n := n) ?_
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd hbdd
    ⟨j₁, show C1 g₀ ((Rg.next ^ j₁) x₀) by rw [hj₁, C1_shiftT]; exact hx₁⟩
  refine ⟨(Rg.next ^ lb) x₀, ⟨hlb, fun z hz hzr => ?_⟩, ?_⟩
  · rw [row_zpow] at hzr
    obtain ⟨j, hj⟩ := Rg.same_row x₀ z hzr.symm
    have hle := hmin j (show C1 g₀ ((Rg.next ^ j) x₀) by rw [hj]; exact hz)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j - lb by omega)
    refine ⟨n, ?_⟩
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hj]
  · rw [row_zpow, hr₀]
end Cycle
lemma IsLeft.reach {g₀ y z : Rg.X} (hy : IsLeft g₀ y) (hz : C1 g₀ z) (hr : Rg.row z = Rg.row y) :
    Rg.Reach y z := by
  obtain ⟨n, hn⟩ := hy.2 z hz hr; exact reach_of_pow hn
lemma IsLeft.addΓ {g₀ y : Rg.X} (hy : IsLeft g₀ y) (a : ℤ) : IsLeft g₀ (Rg.add y (a • Rg.Γ)) := by
  refine ⟨C1_addΓ.2 hy.1, fun z hz hzr => ?_⟩
  have hz' : C1 g₀ (Rg.add z ((-a) • Rg.Γ)) := C1_addΓ.2 hz
  obtain ⟨n, hn⟩ := hy.2 _ hz' (by rw [Rg.row_add, hzr, Rg.row_add, det_zsmul_r, det_zsmul_r]; ring)
  refine ⟨n, ?_⟩
  rw [pow_shift, hn, Rg.add_add, ← add_smul, neg_add_cancel, zero_smul, Rg.add_zero]
lemma left_step {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (hr : Rg.row y' = Rg.row y + 1) : Rg.Reach y y' := by
  have hN := N_pos Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hy'.1 hy'.1
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have e0 : -Rg.T + (t • Rg.Γ + (Rg.T + (-t) • Rg.Γ)) = 0 := by (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring)
  have h1 : Rg.Reach (Rg.add y' ((-t) • Rg.Γ)) y' := by
    refine reach_congr (reach_shift (ht t htt) (Rg.T + (-t) • Rg.Γ)) ?_ ?_
    · ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
    · rw [Rg.add_add, Rg.add_add, e0, Rg.add_zero]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross h1 (Rg.row y)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
    (by omega)
  have hzC : C1 g₀ z := by
    refine InC_of hy'.1 hy'.1 ((RG_addΓ_left (-t)).1 ?_) (RG_of_reach (reach_shift hz2 (-Rg.T)))
    rw [shift_comm]
    exact RG_of_reach (reach_shift hz1 (-Rg.T))
  exact reach_trans (hy.reach hzC hz) hz2
lemma left_mono_nat {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (n : ℕ) :
    ∀ {y y' : Rg.X}, IsLeft g₀ y → IsLeft g₀ y' → Rg.row y' = Rg.row y + n → Rg.Reach y y' := by
  induction n with
  | zero => intro y y' hy hy' hr; exact hy.reach hy'.1 (by simpa using hr)
  | succ n ih =>
    intro y y' hy hy' hr
    obtain ⟨y'', hy'', hr''⟩ := exists_left hg₀ (Rg.row y + n)
    exact reach_trans (ih hy hy'' hr'') (left_step hg₀ hy'' hy' (by rw [hr, hr'']; push_cast; ring))
lemma left_mono {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (h : Rg.row y ≤ Rg.row y') : Rg.Reach y y' := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Rg.row y' - Rg.row y by omega)
  exact left_mono_nat hg₀ n hy hy' (by omega)
lemma exists_row0 {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) :
    ∃ i₀ : ℤ, ∀ x, InC g₀ x → Rg.row x = i₀ → ∀ y, IsLeft g₀ y →
      Rg.row y = i₀ + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y := by
  by_contra hcon
  push_neg at hcon
  have hN := N_pos Rg
  have hα : 1 ≤ det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1) := by linarith [Rg.hσk]
  have step : ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro y y' hy hy' hr
    obtain ⟨x, hx, hxr, y₁, hy₁, hy₁r, hreach⟩ := hcon (Rg.row y - ((Rg.k : ℤ) - 1))
    have h1 : Rg.Reach y₁ y := left_mono hg₀ hy₁ hy (by rw [hy₁r]; linarith)
    have h2 : Rg.Reach y' (Rg.add x Rg.T) :=
      hy'.reach (C1_shiftT.2 hx) (by rw [Rg.row_add, hxr, hr]; ring)
    exact reach_trans h2 (reach_trans hreach h1)
  have iter : ∀ n : ℕ, ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro n
    induction n with
    | zero => intro y y' hy hy' hr; exact left_mono hg₀ hy' hy (by simp at hr; omega)
    | succ n ih =>
      intro y y' hy hy' hr
      obtain ⟨y'', hy'', hr''⟩ :=
        exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
      exact reach_trans (step y'' y' hy'' hy' (by rw [hr, hr'']; push_cast; ring))
        (ih y y'' hy hy'' hr'')
  obtain ⟨y, hy, -⟩ := exists_left hg₀ 0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hN.le
  obtain ⟨y'', hy'', hr''⟩ :=
    exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
  have h1 : Rg.Reach (Rg.add y Rg.Γ) y'' := by
    have := left_mono hg₀ (hy.addΓ 1) hy'' (by
      rw [Rg.row_add, hr'', det_zsmul_r, ← hn]
      nlinarith [mul_le_mul_of_nonneg_left hα hN.le])
    rwa [one_smul] at this
  have h2 := reach_trans h1 (iter n y y'' hy hy'' hr'')
  have h3 : Rg.Reach (Rg.add y Rg.Γ) (Rg.add (Rg.add y Rg.Γ) (-Rg.Γ)) := by
    rw [shift_cancel]; exact h2
  obtain ⟨j, hj⟩ := (Rg.seven _ _ h3).2 (by rw [GNW.det_neg_left, GNW.det_self, neg_zero])
  have := congrArg (det Rg.T) hj
  rw [GNW.det_neg_right, det_zsmul_r, Rg.hTΓ] at this
  omega
lemma not_C1_of_left_next {g₀ Qm : Rg.X} (hQ : IsLeft g₀ (Rg.next Qm)) : ¬ C1 g₀ Qm := by
  intro h
  obtain ⟨n, hn⟩ := hQ.2 Qm h (Rg.row_next Qm).symm
  apply Rg.next_pow_ne Qm ((n + 1 : ℕ) : ℤ) (by omega)
  rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, hn]
lemma reach_Qm {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {c Qm : Rg.X} (hc : InC g₀ c)
    (hQ : IsLeft g₀ (Rg.next Qm)) (hr : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)) :
    Rg.Reach c Qm := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hNk : (Rg.k : ℤ) - 1 < det Rg.Acls Rg.Γ := by nlinarith [Rg.hNkℓ, l_ge Rg]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross (ht t htt) (Rg.row Qm) (by omega)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
  have hzC : InC g₀ z := InC_of hc hc (RG_of_reach hz1) ⟨t, hz2⟩
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact reach_trans hz1 (reach_of_pow hn)
  · exact absurd (reach_of_pow hn) (C1_not_reach hg₀ hQ.1 hzC)
public def SepOf (g₀ : Rg.X) (u : ℤ × ℤ) : Set Rg.X := {g | ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u)}
lemma mem_SepOf {g₀ g : Rg.X} {u : ℤ × ℤ} :
    g ∈ SepOf g₀ u ↔ ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u) := Iff.rfl
lemma isSep_of {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {R : Set Rg.X} (u : ℤ × ℤ)
    (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) (hper : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R)
    (hin : ∀ x, InC g₀ x → Rg.add x (u + Rg.T) ∈ R)
    (hout : ∀ x, InC g₀ x → Rg.add x u ∉ R) : Rg.IsSep R where
  closed := hcl
  periodic := hper
  shiftT := by
    intro g hg
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    rcases row_cases (z := g) (y := Rg.add x u) (by rw [Rg.row_add, hxr]; ring) with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (reach_mem hcl (reach_of_pow hn) hg) (hout x hx)
    · have h1 := reach_shift (reach_trans (reach_next _) (reach_of_pow hn)) Rg.T
      rw [Rg.add_add] at h1
      exact reach_mem hcl h1 (hin x hx)
  strictT := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    refine ⟨j, ?_, ?_⟩
    · rw [hj]; exact hin x hx
    · rw [hj, Rg.add_add, add_neg_cancel_right]; exact hout x hx
  row_in := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hin x hx⟩
  row_out := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x u) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hout x hx⟩
lemma isSep_SepOf {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (u : ℤ × ℤ) :
    Rg.IsSep (SepOf g₀ u) := by
  refine isSep_of hg₀ u ?_ ?_ ?_ ?_
  · intro g h hg hgh
    rw [mem_SepOf] at hg ⊢
    intro x hx hr
    exact hg x hx (reach_trans (reach_arc hgh) hr)
  · intro g
    simp only [mem_SepOf]
    constructor
    · intro hg x hx hr
      apply hg (Rg.add x ((-1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr (-Rg.Γ)
      rw [shift_cancel] at this
      rw [shift_comm, neg_one_smul]; exact this
    · intro hg x hx hr
      apply hg (Rg.add x ((1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr Rg.Γ
      rw [shift_comm, one_smul]; exact this
  · intro x hx
    rw [mem_SepOf]
    intro x' hx' hr
    have := class_order hg₀ hx hx' hr
    rw [GNW.det_add_left, Rg.hTΓ] at this
    omega
  · intro x hx h
    rw [mem_SepOf] at h
    exact h x hx (reach_refl _)
public structure Choice (Rg : RowGraph) where
  g₀ : Rg.X
  hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)
  c : Rg.X
  Pm : Rg.X
  Qm : Rg.X
  hc : InC g₀ c
  hcPm : Rg.Reach c Pm
  hPmrow : Rg.row Pm = Rg.row c
  hQ : IsLeft g₀ (Rg.next Qm)
  hQrow : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)
  hPmQm : Rg.Reach Pm Qm
  hPQ : Rg.Reach (Rg.next Pm) (Rg.next Qm)
  hPQm : ¬ Rg.Reach (Rg.next Pm) Qm
  hrow0 : ∀ x, InC g₀ x → Rg.row x = Rg.row c → ∀ y, IsLeft g₀ y →
    Rg.row y = Rg.row c + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y
namespace Choice
variable (D : Choice Rg)
lemma reach_cP : Rg.Reach D.c (Rg.next D.Pm) := reach_trans D.hcPm (reach_next _)
lemma reach_cQm : Rg.Reach D.c D.Qm := reach_trans D.hcPm D.hPmQm
lemma row_P : Rg.row (Rg.next D.Pm) = Rg.row D.c := by rw [Rg.row_next, D.hPmrow]
lemma C1_not_reach_Qm {x : Rg.X} (hx : C1 D.g₀ x) (a : ℤ) :
    ¬ Rg.Reach x (Rg.add D.Qm (a • Rg.Γ)) := by
  intro h
  apply not_C1_of_left_next D.hQ
  refine InC_of hx D.hQ.1 ⟨a, ?_⟩ (RG_of_reach (reach_shift (reach_next D.Qm) (-Rg.T)))
  rw [shift_comm]; exact reach_shift h (-Rg.T)
lemma ten_pos {h : ℤ} (hh : 0 < h) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hhN : 0 < h * det Rg.Acls Rg.Γ := mul_pos hh hN
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hr (Rg.row D.Qm) (by rw [D.row_P, D.hQrow]; linarith)
    (by rw [Rg.row_add, det_zsmul_r]; linarith)
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact D.hPQm (reach_trans hz1 (reach_of_pow hn))
  · exact D.C1_not_reach_Qm D.hQ.1 h (reach_trans (reach_of_pow hn) hz2)
lemma P_not_C0 {x : Rg.X} (hx : InC D.g₀ x) : ¬ Rg.Reach (Rg.next D.Pm) x := by
  intro hr
  obtain ⟨t₀, ht⟩ := InC_large D.hg₀ hx D.hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  exact D.ten_pos (h := t) (by omega)
    (reach_trans hr (reach_trans (ht t htt) (reach_shift D.reach_cQm _)))
lemma isSep_PR : Rg.IsSep {g | RG (Rg.next D.Pm) g} := by
  refine isSep_of D.hg₀ 0 ?_ ?_ ?_ ?_
  · intro g h hg hgh
    exact RG_trans hg (RG_of_reach (reach_arc hgh))
  · intro g
    show RG _ g ↔ RG _ (Rg.add g Rg.Γ)
    have := RG_addΓ_right (x := Rg.next D.Pm) (y := g) 1
    rw [one_smul] at this
    exact this.symm
  · intro x hx
    show RG _ _
    rw [zero_add]
    obtain ⟨t₀, ht⟩ := InC_large D.hg₀ D.hQ.1 hx
    refine RG_trans (RG_of_reach D.hPQ) ⟨t₀, ?_⟩
    have := reach_shift (ht t₀ le_rfl) Rg.T
    rwa [shift_cancel', shift_comm] at this
  · intro x hx hmem
    obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
    exact D.P_not_C0 ((InC_addΓ a).2 (by rwa [Rg.add_zero])) ha
lemma ten (hS : Rg.ShortArc) (h : ℤ) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · intro hr
    have hN := N_pos Rg
    have hP : Rg.next D.Pm ∈ SepOf D.g₀ 0 := by
      rw [mem_SepOf]; intro x hx; rw [Rg.add_zero]; exact D.P_not_C0 hx
    have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (h • Rg.Γ)) := by
      rw [D.row_P, Rg.row_add, D.hQrow, det_zsmul_r]
      nlinarith [Rg.hβ, Rg.hσk, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
    have hmem := (hS _ (isSep_SepOf D.hg₀ 0) _ _ hP hr).1 hrow
    rw [mem_SepOf] at hmem
    refine hmem (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) (h • Rg.Γ)) ((InC_addΓ h).2 D.hQ.1) ?_
    refine reach_congr (reach_shift (reach_next D.Qm) (h • Rg.Γ + -Rg.T)) ?_ ?_ <;> ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
  · rw [zero_smul, Rg.add_zero]; exact D.hPQm
  · exact D.ten_pos hh
lemma eleven (hS : Rg.ShortArc) (h : ℤ) (hh : h ≤ -1) :
    ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
    rw [D.row_P, Rg.row_add, D.hQrow, GNW.det_add_right, det_zsmul_r]
    nlinarith [Rg.hβ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
  have hmem := (hS _ D.isSep_PR _ _ (RG_refl _) hr).1 hrow
  obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
  apply D.ten hS (h + a)
  refine reach_congr ha rfl ?_
  ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
public def J (g : Rg.X) : Prop :=
  (Rg.Reach (Rg.next D.Pm) g ∧ Rg.Reach g (Rg.next D.Qm)) ∨ (Rg.Reach D.Pm g ∧ Rg.Reach g D.Qm)
lemma det_le_one {s e : Rg.X} {w : ℤ × ℤ} (hs : Rg.Reach D.c s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : det w Rg.Γ ≤ 1 := by
  have h1 := reach_trans (reach_shift hs w) (reach_trans h he)
  have h2 : Rg.Reach (Rg.add D.c w) (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) Rg.T) := by
    rwa [shift_cancel']
  have := class_order D.hg₀ D.hc D.hQ.1 h2
  rwa [Rg.hTΓ] at this
lemma C1_cw {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : C1 D.g₀ (Rg.add D.c w) := by
  unfold C1
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel]
  exact (InC_addΓ _).2 D.hc
lemma n1_e {s : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) (hs : Rg.Reach D.c s) :
    ¬ Rg.Reach (Rg.add s w) D.Qm := by
  intro h
  apply D.C1_not_reach_Qm (D.C1_cw hw) 0
  rw [zero_smul, Rg.add_zero]
  exact reach_trans (reach_shift hs w) h
lemma n1_s {e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (h : Rg.Reach (Rg.add (Rg.next D.Pm) w) e) (he : Rg.Reach e (Rg.next D.Qm)) : False := by
  have hC : InC D.g₀ (Rg.add (Rg.add (Rg.next D.Pm) w) (-Rg.T)) :=
    InC_of (D.C1_cw hw) D.hQ.1 (RG_of_reach (reach_shift (reach_shift D.reach_cP w) (-Rg.T)))
      (RG_of_reach (reach_shift (reach_trans h he) (-Rg.T)))
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel, InC_addΓ] at hC
  exact D.P_not_C0 hC (reach_refl _)
lemma n1_main (hS : Rg.ShortArc) {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (hB : Rg.Reach (Rg.add D.Pm w) (Rg.next D.Qm))
    (hA : Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm w)) : False := by
  rw [eq_of_det_one hw] at hA hB
  by_cases hh : 0 ≤ det Rg.T w
  · have hN := N_pos Rg
    have h1 : Rg.Reach (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) (Rg.next D.Qm) :=
      left_mono D.hg₀ (D.hQ.addΓ _) D.hQ
        (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_nonneg hh hN.le])
    have h2 : Rg.Reach (Rg.add D.Pm Rg.T) (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) := by
      refine reach_congr (reach_shift hB ((-(det Rg.T w)) • Rg.Γ)) ?_ rfl
      ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
    exact D.hrow0 D.c D.hc rfl (Rg.next D.Qm) D.hQ (by rw [Rg.row_next, D.hQrow])
      (reach_trans (reach_shift D.hcPm Rg.T) (reach_trans h2 h1))
  · exact D.eleven hS (det Rg.T w) (by omega) hA
lemma n0 (hS : Rg.ShortArc) {s e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 0)
    (hpos : 0 < det Rg.T w) (hs : Rg.Reach D.Pm s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : False := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hl := l_ge Rg
  have hr := reach_trans (reach_shift hs w) (reach_trans h he)
  have hmemP : Rg.add D.Pm w ∈ SepOf D.g₀ (-Rg.T) := by
    rw [mem_SepOf]
    intro x hx hx'
    have := class_order D.hg₀ D.hc hx (reach_trans (reach_shift D.hcPm w) hx')
    rw [hw, GNW.det_neg_left, Rg.hTΓ] at this
    omega
  have hrow : 2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row (Rg.add D.Pm w) - Rg.row (Rg.next D.Qm) - 1 := by
    rw [eq_of_det_zero hw, Rg.row_add, Rg.row_next, D.hQrow, D.hPmrow, det_zsmul_r]
    nlinarith [Rg.hNkℓ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ det Rg.T w by omega) hN.le,
      mul_nonneg (show (0 : ℤ) ≤ Rg.k - 2 by omega) (show (0 : ℤ) ≤ Rg.ℓ - 1 by omega)]
  have hmem := (hS _ (isSep_SepOf D.hg₀ (-Rg.T)) _ _ hmemP hr).2 hrow
  rw [mem_SepOf] at hmem
  apply hmem (Rg.add (Rg.next D.Qm) (-Rg.T)) D.hQ.1
  refine reach_congr (reach_refl (Rg.add (Rg.next D.Qm) (-(2 • Rg.T)))) rfl ?_
  ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
lemma no_overlap_pos (hS : Rg.ShortArc) {w : ℤ × ℤ}
    (hw : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)) {g : Rg.X}
    (hg : D.J g) (hgw : D.J (Rg.add g w)) : False := by
  have cP : Rg.Reach D.c (Rg.next D.Pm) := D.reach_cP
  have cPm : Rg.Reach D.c D.Pm := D.hcPm
  have PmP : Rg.Reach D.Pm (Rg.next D.Pm) := reach_next _
  have PmPm : Rg.Reach D.Pm D.Pm := reach_refl _
  have QmQ : Rg.Reach D.Qm (Rg.next D.Qm) := reach_next _
  have QQ : Rg.Reach (Rg.next D.Qm) (Rg.next D.Qm) := reach_refl _
  rcases hw with hpos | ⟨h0, hT⟩
  · have hone : ∀ {s e : Rg.X}, Rg.Reach D.c s → Rg.Reach e (Rg.next D.Qm) →
        Rg.Reach (Rg.add s w) e → det w Rg.Γ = 1 := by
      intro s e hs he h; have := D.det_le_one hs he h; omega
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_s (hone cP QQ hB) hB QQ
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cP QmQ hB) cP hB
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_main hS (hone cPm QQ hB) hB (reach_trans h3 (reach_shift h2 w))
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cPm QmQ hB) cPm hB
  · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact D.n0 hS h0 hT PmP QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmP QmQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QmQ (reach_trans (reach_shift h1 w) h4)
lemma rewiring (hS : Rg.ShortArc) : Rg.RewiringPoints D.Pm D.Qm := by
  refine ⟨by rw [D.hQrow, D.hPmrow], D.hPmQm, D.hPQ, D.hPQm, D.ten hS,
    fun h hh => D.eleven hS h hh, ?_, ⟨{g | RG (Rg.next D.Pm) g}, D.isSep_PR, RG_refl _, ?_,
      RG_of_reach D.hPQ, ?_⟩⟩
  rotate_left
  · rintro ⟨a, ha⟩
    exact D.ten hS a (reach_trans ha (reach_shift D.hPmQm _))
  · rintro ⟨a, ha⟩
    exact D.ten hS a ha
  intro w hw0 g hg hgw
  by_cases hlex : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)
  · exact D.no_overlap_pos hS hlex hg hgw
  · refine D.no_overlap_pos hS (w := -w) (g := Rg.add g w) ?_ hgw ?_
    · rw [GNW.det_neg_left, GNW.det_neg_right]
      by_contra hcon
      apply hw0
      push_neg at hlex hcon
      obtain ⟨h1, h2⟩ := hlex
      obtain ⟨h3, h4⟩ := hcon
      have ha : det w Rg.Γ = 0 := by omega
      have hb1 := h2 ha
      have hb2 := h4 (by omega)
      rw [decompTΓ Rg w, ha, show det Rg.T w = 0 by omega, zero_smul, zero_smul, add_zero]
    · show D.J (Rg.add (Rg.add g w) (-w))
      rw [shift_cancel]; exact hg
end Choice
end Rew
namespace RowGraph
variable (Rg : RowGraph)
theorem exists_rewiring_points (hS : Rg.ShortArc) : ∃ Pm Qm, Rg.RewiringPoints Pm Qm := by
  classical
  obtain ⟨g₀, hg₀⟩ := Rg.cycΓ
  obtain ⟨i₀, hi₀⟩ := Rew.exists_row0 hg₀
  obtain ⟨c, hc, hcr⟩ := Rew.exists_InC_row hg₀ i₀
  obtain ⟨d₀, hd₀, hd₀r⟩ := Rew.exists_left hg₀ i₀
  obtain ⟨Q, hQ, hQr⟩ := Rew.exists_left hg₀ (i₀ + ((Rg.k : ℤ) - 1))
  have hQQ : Rg.next (Rg.next.symm Q) = Q := Equiv.apply_symm_apply Rg.next Q
  have hQ' : Rew.IsLeft g₀ (Rg.next (Rg.next.symm Q)) := by rw [hQQ]; exact hQ
  have hQmr : Rg.row (Rg.next.symm Q) = Rg.row c + ((Rg.k : ℤ) - 1) := by
    have := Rg.row_next (Rg.next.symm Q)
    rw [hQQ] at this
    rw [← this, hQr, hcr]
  have hcQm : Rg.Reach c (Rg.next.symm Q) := Rew.reach_Qm hg₀ hc hQ' hQmr
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, (Rg.next ^ n) c = d₀ := by
    rcases Rew.row_cases (z := d₀) (y := c) (by rw [hd₀r, hcr]) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (Rew.reach_of_pow hn) (Rew.C1_not_reach hg₀ hd₀.1 hc)
    · exact ⟨n + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hn]⟩
  have hd₀Qm : ¬ Rg.Reach d₀ (Rg.next.symm Q) := by
    intro h
    apply Rew.not_C1_of_left_next hQ'
    exact Rew.InC_of hd₀.1 hQ'.1 (Rew.RG_of_reach (Rew.reach_shift h (-Rg.T)))
      (Rew.RG_of_reach (Rew.reach_shift (Rew.reach_next _) (-Rg.T)))
  have hex : ∃ n : ℕ, ¬ Rg.Reach ((Rg.next ^ n) c) (Rg.next.symm Q) :=
    ⟨nd, by rw [hnd]; exact hd₀Qm⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ nd := Nat.find_min' hex (by rw [hnd]; exact hd₀Qm)
  obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := by
    rcases hfind : Nat.find hex with _ | n'
    · exact absurd hcQm (by rw [hfind] at hspec; simpa using hspec)
    · exact ⟨n', rfl⟩
  have hPP : Rg.next ((Rg.next ^ n') c) = (Rg.next ^ (Nat.find hex)) c := by
    rw [hn', pow_succ', Equiv.Perm.mul_apply]
  have hPmQm : Rg.Reach ((Rg.next ^ n') c) (Rg.next.symm Q) := by
    by_contra h
    exact Nat.find_min hex (show n' < Nat.find hex by omega) h
  have hPd₀ : Rg.Reach (Rg.next ((Rg.next ^ n') c)) d₀ := by
    rw [hPP]
    refine Rew.reach_of_pow (n := nd - Nat.find hex) ?_
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hnd]
  have hd₀Q : Rg.Reach d₀ Q :=
    Rew.left_mono hg₀ hd₀ hQ (by rw [hd₀r, hQr]; linarith [Rew.k_ge Rg])
  let D : Rew.Choice Rg :=
    { g₀ := g₀, hg₀ := hg₀, c := c, Pm := (Rg.next ^ n') c, Qm := Rg.next.symm Q,
      hc := hc, hcPm := Rew.reach_pow c n', hPmrow := Rew.row_pow n' c, hQ := hQ',
      hQrow := hQmr, hPmQm := hPmQm,
      hPQ := by rw [hQQ]; exact Rew.reach_trans hPd₀ hd₀Q,
      hPQm := by rw [hPP]; exact hspec,
      hrow0 := by rw [hcr]; exact hi₀ }
  exact ⟨D.Pm, D.Qm, D.rewiring hS⟩
end RowGraph
end GNW.Five
end

-- === MOD 184: GNW.TorusFiveRowsCore ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
section Setup
variable {τ : M.TorusCoords}
private lemma fr_det_zsmul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma fr_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]
private lemma fr_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel
theorem cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcA, Finset.sum_const, natCast_zsmul]
lemma fr_hpY {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) (hN : 0 < det (τ.cls A) Γ) : 0 < det a Γ := by
  rw [cls_eq_card_smul hA hcA, fr_det_zsmul] at hN
  exact pos_of_mul_pos_right hN (Int.natCast_nonneg _)
theorem exists_potential_of_max {A : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    ∃ P : M.Node → ℤ, ∀ x : M.Arc, M.IsArc A x → P x.src ≤ P x.tgt + det (M.arcCls τ.ω x) Γ := by
  refine exists_arcPotential (fun x => det (M.arcCls τ.ω x) Γ) fun W hW => ?_
  have hfam := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W := hW.rewire_sum τ.ω τ.ω_α hA
  have hle := hmax _ hfam
  rw [hc, tdet_sub_left] at hle
  have : det (M.walkCls τ.ω W) Γ = (W.map fun x => det (M.arcCls τ.ω x) Γ).sum := by
    unfold walkCls
    rw [fr_det_list_sum, List.map_map]
    rfl
  linarith
public noncomputable def frG (τ : M.TorusCoords) : D → ℤ × ℤ := Classical.choose τ.exists_facePotential
lemma frG_spec (τ : M.TorusCoords) (d : D) : frG τ (M.φ d) = frG τ d + τ.ω d :=
  Classical.choose_spec τ.exists_facePotential d
public noncomputable def frH (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) : τ.cover.Face → ℤ :=
  Classical.choose (exists_height hτ A hA.balanced)
lemma frH_σ (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (p : D × ℤ × ℤ) :
    frH hτ hA (τ.cover.cornerFace (M.σ p.1, p.2)) =
      frH hτ hA (τ.cover.cornerFace p) + M.flow A (M.σ p.1) :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).1 p
lemma frH_shift (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (F : τ.cover.Face)
    (w : ℤ × ℤ) : frH hτ hA (τ.shiftFace w F) = frH hτ hA F + det (τ.cls A) w :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).2 F w
public noncomputable def rowSetup (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hN : 0 < det (τ.cls A) Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    τ.TightSetup where
  A := A
  hA := hA
  Y := Γ
  p := a
  hp := ha
  hpY := fr_hpY hA hcA hN
  hcyc := fun d hd => hcA _ (Finset.mem_image_of_mem _ hd)
  hN := hN
  G := frG τ
  hG := frG_spec τ
  P := Classical.choose (exists_potential_of_max hA hmax)
  hP := Classical.choose_spec (exists_potential_of_max hA hmax)
  H := fun q => frH hτ hA (τ.cover.cornerFace q)
  H_σ := fun d z => frH_σ hτ hA (d, z)
  H_face := fun d z d' z' hf hw => by
    show frH hτ hA (τ.cover.face (M.σ d, z)) = frH hτ hA (τ.cover.face (M.σ d', z'))
    rw [fr_cover_face_eq τ (frG_spec τ) hf hw]
  H_shift := fun d z w => by
    show frH hτ hA (τ.cover.face (M.σ d, z + w)) = frH hτ hA (τ.cover.face (M.σ d, z)) + _
    rw [← frH_shift]
    rfl
  hsurj := hτ.2.1 Γ (by rintro rfl; rw [det_zero_right] at hN; exact lt_irrefl 0 hN)
theorem kℓ_le_N {k ℓ : ℕ} {a b Γ T XA XB : ℤ × ℤ} (hXA : XA = (k : ℤ) • a)
    (hXB : XB = (ℓ : ℤ) • b) (hd : XA - XB = Γ) (hTΓ : det T Γ = 1)
    (hSB : det XB Γ = det XA Γ) (hN : 0 < det XA Γ) : (k : ℤ) * ℓ ≤ det XA Γ := by
  have hXB' : XB = XA - Γ := by rw [← hd]; abel
  obtain ⟨x, hx⟩ : (k : ℤ) ∣ det XA T := ⟨det a T, by rw [hXA, fr_det_zsmul]⟩
  obtain ⟨y, hy⟩ : (ℓ : ℤ) ∣ det XA T + 1 := ⟨det b T, by
    have h1 : det XB T = det XA T + 1 := by
      rw [hXB', tdet_sub_left]
      have : det Γ T = -det T Γ := by simp only [det]; ring
      rw [this, hTΓ]; ring
    rw [← h1, hXB, fr_det_zsmul]⟩
  have hcop : IsCoprime (k : ℤ) ℓ := ⟨-x, y, by linear_combination hx - hy⟩
  have h1 : (k : ℤ) ∣ det XA Γ := ⟨det a Γ, by rw [hXA, fr_det_zsmul]⟩
  have h2 : (ℓ : ℤ) ∣ det XA Γ := ⟨det b Γ, by rw [← hSB, hXB, fr_det_zsmul]⟩
  exact Int.le_of_dvd hN (hcop.mul_dvd h1 h2)
end Setup
namespace TightSetup
variable {τ : M.TorusCoords} (St : τ.TightSetup)
public abbrev Gap : Type _ := {q : D × ℤ × ℤ // q.1 ∈ St.A}
public def gAdd (g : St.Gap) (w : ℤ × ℤ) : St.Gap := ⟨(g.1.1, g.1.2 + w), g.2⟩
public noncomputable def gNext : Perm St.Gap where
  toFun g := ⟨(M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1), St.hA.rowNext_mem g.2⟩
  invFun g := ⟨(M.rowPrev St.A g.1.1, g.1.2 - τ.ω (M.rowPrev St.A g.1.1)), St.hA.rowPrev_mem g.2⟩
  left_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowPrev_rowNext ho) ?_)
    show z + τ.ω o - τ.ω (M.rowPrev St.A (M.rowNext St.A o)) = z
    rw [St.hA.rowPrev_rowNext ho, add_sub_cancel_right]
  right_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowNext_rowPrev ho) ?_)
    show z - τ.ω (M.rowPrev St.A o) + τ.ω (M.rowPrev St.A o) = z
    exact sub_add_cancel _ _
public def gRow (g : St.Gap) : ℤ := St.lev g.1.1 g.1.2
public def gArc (g h : St.Gap) : Prop :=
  ∃ x : M.Arc, M.IsArc St.A x ∧ x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧
    h.1.2 = g.1.2 + M.arcCls τ.ω x
@[simp] lemma gAdd_val (g : St.Gap) (w : ℤ × ℤ) : (St.gAdd g w).1 = (g.1.1, g.1.2 + w) := rfl
@[simp] lemma gNext_val (g : St.Gap) :
    (St.gNext g).1 = (M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl
lemma gAdd_zero (g : St.Gap) : St.gAdd g 0 = g := Subtype.ext (Prod.ext rfl (add_zero _))
lemma gAdd_add (g : St.Gap) (v w : ℤ × ℤ) : St.gAdd (St.gAdd g v) w = St.gAdd g (v + w) :=
  Subtype.ext (Prod.ext rfl (add_assoc _ _ _))
lemma gAdd_inj (g : St.Gap) (v w : ℤ × ℤ) (h : St.gAdd g v = St.gAdd g w) : v = w :=
  add_left_cancel (congrArg (fun x : St.Gap => x.1.2) h)
lemma gRow_add (g : St.Gap) (w : ℤ × ℤ) :
    St.gRow (St.gAdd g w) = St.gRow g + det (τ.cls St.A) w :=
  St.lev_shift _ _ _
lemma gRow_next (g : St.Gap) : St.gRow (St.gNext g) = St.gRow g :=
  St.lev_rowNext g.2 g.1.2
lemma gNext_add (g : St.Gap) (w : ℤ × ℤ) : St.gNext (St.gAdd g w) = St.gAdd (St.gNext g) w :=
  Subtype.ext (Prod.ext rfl (add_right_comm _ _ _))
lemma gNext_pow_val (n : ℕ) (g : St.Gap) : ((St.gNext ^ n) g).1 = St.rowsPf_nx^[n] g.1 := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]; rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl
lemma gNext_zpow_sub (m n : ℕ) (x : St.Gap) :
    (St.gNext ^ ((m : ℤ) - n)) ((St.gNext ^ n) x) = (St.gNext ^ m) x := by
  rw [zpow_sub, Perm.mul_apply, zpow_natCast, zpow_natCast, Perm.inv_def, Equiv.symm_apply_apply]
theorem gSame_row (g h : St.Gap) (hr : St.gRow g = St.gRow h) :
    ∃ k : ℤ, (St.gNext ^ k) g = h := by
  obtain ⟨⟨o₁, z₁⟩, h₁⟩ := g
  obtain ⟨⟨o₂, z₂⟩, h₂⟩ := h
  have hl : St.lev o₁ z₁ = St.lev o₂ z₂ := hr
  obtain ⟨j, hj⟩ := St.rowsPf_same_orb h₁ h₂ hl
  have hiter : St.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + St.rowsPf_S o₁ j) := by
    rw [St.rowsPf_nx_iter, hj]
  have hlev : St.lev o₂ (z₁ + St.rowsPf_S o₁ j) = St.lev o₁ z₁ := by
    have h := St.rowsPf_lev_iter (q := (o₁, z₁)) h₁ j
    rw [hiter] at h
    exact h
  have hw : det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by
    have h := St.lev_shift o₂ (z₁ + St.rowsPf_S o₁ j) (z₂ - (z₁ + St.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := St.rowsPf_k_pos
    have h0 : (St.rowsPf_k : ℤ) * det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero St.hp (V := z₂ - (z₁ + St.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b :=
    ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  let g₀ : St.Gap := ⟨(o₁, z₁ - (b : ℤ) • St.p), h₁⟩
  have e1 : (St.gNext ^ (b * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₁, z₁), h₁⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[b * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) = (o₁, z₁)
    rw [St.rowsPf_nx_period_mul h₁, sub_add_cancel]
  have e2 : (St.gNext ^ (j + a * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₂, z₂), h₂⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[j + a * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) =
      (o₂, z₂)
    rw [Function.iterate_add_apply, St.rowsPf_nx_period_mul h₁, St.rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + St.rowsPf_S o₁ j)) + (z₁ + St.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  refine ⟨((j + a * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ) -
    ((b * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ), ?_⟩
  rw [← e1, St.gNext_zpow_sub, e2]
theorem gNext_pow_ne (g : St.Gap) (k : ℤ) (hk : k ≠ 0) : (St.gNext ^ k) g ≠ g := by
  have hnat : ∀ n : ℕ, 0 < n → (St.gNext ^ n) g ≠ g := by
    intro n hn h
    obtain ⟨⟨o, z⟩, ho⟩ := g
    have hfix : IsPeriodicPt St.rowsPf_nx n (o, z) := by
      have := congrArg Subtype.val h
      rw [gNext_pow_val] at this
      exact this
    have h2 : St.rowsPf_nx^[n * minimalPeriod (M.rowNext St.A) o] (o, z) = (o, z) :=
      hfix.mul_const _
    rw [St.rowsPf_nx_period_mul ho] at h2
    have h3 : (n : ℤ) • St.p = 0 :=
      add_left_cancel ((congrArg Prod.snd h2).trans (add_zero z).symm)
    have h4 := Lattice.eq_zero_of_smul_eq_zero St.hp.ne_zero h3
    omega
  rcases lt_or_gt_of_ne hk with hk | hk
  · intro h
    apply hnat k.natAbs (by omega)
    have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    calc (St.gNext ^ k.natAbs) g = (St.gNext ^ ((k.natAbs : ℕ) : ℤ)) g := by rw [zpow_natCast]
      _ = (St.gNext ^ (-k)) g := by rw [e]
      _ = (St.gNext ^ (-k)) ((St.gNext ^ k) g) := by rw [h]
      _ = g := by rw [zpow_neg, Perm.inv_def, Equiv.symm_apply_apply]
  · have e : k = ((k.natAbs : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]
    exact hnat _ (by omega)
lemma H_bound {o : D} (ho : o ∈ St.A) {c : D} (hc : M.vert c = M.vert o) (z : ℤ × ℤ) :
    St.lev o z ≤ St.H (c, z) ∧ St.H (c, z) ≤ St.lev o z + 1 := by
  obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := St.vertex_struct ho
  obtain ⟨j, hj, rfl⟩ := hcov c hc
  rw [hH j hj z]
  split_ifs <;> omega
theorem gArc_next (g : St.Gap) : St.gArc g (St.gNext g) := by
  obtain ⟨⟨o, z⟩, ho⟩ := g
  refine ⟨⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩, Or.inl ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · exact St.hA.vIn_head ho
  · show M.vOut St.A (M.head o) = Sum.inl (M.rowNext St.A o)
    rw [← St.hA.vert_rowNext ho]
    exact St.hA.vOut_vert (St.hA.rowNext_mem ho)
  · show z + τ.ω o = z + M.arcCls τ.ω ⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩
    simp only [arcCls, St.hA.vIn_head ho, nodeVolt, labVolt, add_zero]
theorem gArc_row {g h : St.Gap} (hgh : St.gArc g h) :
    St.gRow h ≤ St.gRow g + 1 ∧ St.gRow g ≤ St.gRow h + 1 := by
  obtain ⟨⟨d1, z⟩, hd1'⟩ := g
  obtain ⟨⟨d2, z2⟩, hd2'⟩ := h
  have hd1 : d1 ∈ St.A := hd1'
  have hd2 : d2 ∈ St.A := hd2'
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  show St.lev d2 z2 ≤ St.lev d1 z + 1 ∧ St.lev d1 z ≤ St.lev d2 z2 + 1
  have hsrc' : x.src = Sum.inl d1 := hsrc
  have htgt' : x.tgt = Sum.inl d2 := htgt
  have hpos' : z2 = z + M.arcCls τ.ω x := hpos
  clear hsrc htgt hpos
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have he : d2 = M.rowNext St.A d1 := St.hA.eq_rowNext hd1 hd2 (h2.trans h1.symm)
    subst he
    have hz : z2 = z + τ.ω d1 := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
    subst hz
    have := St.lev_rowNext hd1 z
    omega
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have ho1 := St.hA.rowNext_mem hd1
    have hvo1 : M.vert (M.rowNext St.A d1) = M.vert e := (St.hA.vert_rowNext hd1).trans h1
    have hz : z2 = z + τ.ω d1 + τ.ω e := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_assoc]
    subst hz
    have hr1 := St.lev_rowNext hd1 z
    have hc1 : M.vert (M.σ.symm e) = M.vert (M.rowNext St.A d1) := by
      rw [hvo1, ← M.vert_σ (M.σ.symm e), Equiv.apply_symm_apply]
    have hc2 : M.vert (M.α e) = M.vert d2 := h2.symm
    have B1 := St.H_bound ho1 hc1 (z + τ.ω d1)
    have B2 := St.H_bound hd2 hc2 (z + τ.ω d1 + τ.ω e)
    have heq : St.H (M.σ.symm e, z + τ.ω d1) = St.H (M.α e, z + τ.ω d1 + τ.ω e) := by
      apply St.H_face
      · rw [Equiv.apply_symm_apply, M.face_eq_iff]
        exact ⟨1, by rw [zpow_one]; rfl⟩
      · rw [Equiv.apply_symm_apply]
        have e' : St.G (M.σ (M.α e)) = St.G e + τ.ω e := St.hG e
        rw [e']
        abel
    omega
theorem gArc_add (g h : St.Gap) (w : ℤ × ℤ) (hgh : St.gArc g h) :
    St.gArc (St.gAdd g w) (St.gAdd h w) := by
  obtain ⟨x, hx, hs, ht, hp⟩ := hgh
  refine ⟨x, hx, hs, ht, ?_⟩
  show h.1.2 + w = g.1.2 + w + M.arcCls τ.ω x
  rw [hp, add_right_comm]
lemma isArc_src (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.src = Sum.inl d := by
  have : ∃ v, x.src = M.vIn St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨_, St.hA.rowPrev_mem hd, hv.trans (St.hA.vIn_vert hd)⟩
lemma isArc_tgt (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.tgt = Sum.inl d := by
  have : ∃ v, x.tgt = M.vOut St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨d, hd, hv.trans (St.hA.vOut_vert hd)⟩
theorem reach_walk {g h : St.Gap} (hr : Relation.ReflTransGen St.gArc g h) :
    ∃ W : List M.Arc, (∀ x ∈ W, M.IsArc St.A x) ∧
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [Sum.inl h.1.1] ∧
      h.1.2 = g.1.2 + M.walkCls τ.ω W := by
  induction hr with
  | refl => exact ⟨[], fun x hx => by simp at hx, rfl, by simp [walkCls]⟩
  | tail _ hbc ih =>
    obtain ⟨W, hW, hch, hpos⟩ := ih
    obtain ⟨x, hx, hsrc, htgt, hp⟩ := hbc
    refine ⟨W ++ [x], fun y hy => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hW y hy
      · rw [List.mem_singleton.1 hy]; exact hx
    · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        ← List.cons_append, hch, hsrc, htgt]
    · rw [hp, hpos, walkCls_append, add_assoc]
      simp [walkCls]
theorem walk_reach (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) :
    ∀ (W : List M.Arc) (g : St.Gap) (y : M.Node), (∀ x ∈ W, M.IsArc St.A x) →
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [y] →
      ∃ h : St.Gap, Sum.inl h.1.1 = y ∧ h.1.2 = g.1.2 + M.walkCls τ.ω W ∧
        Relation.ReflTransGen St.gArc g h
  | [], g, y, _, hch => ⟨g, by simpa using hch, by simp [walkCls], .refl⟩
  | x :: W, g, y, hW, hch => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨d, hd, hdt⟩ := St.isArc_tgt hspan (hW x (by simp))
    obtain ⟨h, hy, hpos, hr⟩ := walk_reach hspan W ⟨(d, g.1.2 + M.arcCls τ.ω x), hd⟩ y
      (fun x' hx' => hW x' (List.mem_cons_of_mem _ hx'))
      (by show Sum.inl d :: _ = _; rw [← hdt]; exact h2)
    refine ⟨h, hy, ?_, Relation.ReflTransGen.head ⟨x, hW x (by simp), h1.symm, hdt, rfl⟩ hr⟩
    rw [hpos]
    simp only [walkCls, List.map_cons, List.sum_cons]
    abel
private lemma fr_rotate_one (x : M.Arc) (W : List M.Arc) : (x :: W).rotate 1 = W ++ [x] :=
  (List.rotate_cons_succ W x 0).trans (List.rotate_zero _)
theorem gSeven (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (g : St.Gap) (w : ℤ × ℤ) (hr : Relation.ReflTransGen St.gArc g (St.gAdd g w)) :
    0 ≤ det w St.Y ∧ (det w St.Y = 0 → ∃ j : ℕ, w = (j : ℤ) • St.Y) := by
  obtain ⟨W, hW, hch, hpos⟩ := St.reach_walk hr
  have hw : w = M.walkCls τ.ω W := add_left_cancel hpos
  subst hw
  cases W with
  | nil => exact ⟨by simp [walkCls, det_zero_left], fun _ => ⟨0, by simp [walkCls]⟩⟩
  | cons x W =>
    refine hseven _ ⟨List.cons_ne_nil _ _, hW, ?_⟩
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    rw [fr_rotate_one, List.map_append, List.map_singleton, List.map_cons, ← h1]
    exact h2
theorem gCyc (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    ∃ g : St.Gap, Relation.ReflTransGen St.gArc g (St.gAdd g St.Y) := by
  obtain ⟨W, hW, hcls⟩ := hcyc
  obtain ⟨x, W', rfl⟩ := List.exists_cons_of_ne_nil hW.ne_nil
  obtain ⟨d, hd, hsrc⟩ := St.isArc_src hspan (hW.arc x (by simp))
  have hchain : (x :: W').map Arc.tgt = W'.map Arc.src ++ [x.src] := by
    have := hW.chain
    rw [fr_rotate_one, List.map_append, List.map_singleton] at this
    exact this
  have hch : (Sum.inl d :: (x :: W').map Arc.tgt) = (x :: W').map Arc.src ++ [x.src] := by
    rw [hchain, List.map_cons, List.cons_append, hsrc]
  obtain ⟨h, hy, hpos, hr⟩ := St.walk_reach hspan (x :: W') ⟨(d, 0), hd⟩ x.src hW.arc hch
  refine ⟨⟨(d, 0), hd⟩, ?_⟩
  have e : h = St.gAdd ⟨(d, 0), hd⟩ St.Y := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hsrc] at hy
      exact Sum.inl.inj hy
    · show h.1.2 = 0 + St.Y
      rw [hpos, hcls]
  rw [← e]
  exact hr
public noncomputable def coverRowGraph (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (T : ℤ × ℤ) (hTΓ : det T St.Y = 1) (k ℓ : ℕ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    (hσk : (k : ℤ) ≤ det (τ.cls St.A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls St.A) St.Y - det (τ.cls St.A) T)
    (hNkℓ : (k : ℤ) * ℓ ≤ det (τ.cls St.A) St.Y)
    (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    GNW.Five.RowGraph where
  X := St.Gap
  add := St.gAdd
  add_zero := St.gAdd_zero
  add_add := St.gAdd_add
  add_inj := St.gAdd_inj
  row := St.gRow
  Acls := τ.cls St.A
  row_add := St.gRow_add
  next := St.gNext
  row_next := St.gRow_next
  next_add := St.gNext_add
  same_row := St.gSame_row
  next_pow_ne := St.gNext_pow_ne
  arc := St.gArc
  arc_next := St.gArc_next
  arc_row := fun _ _ h => St.gArc_row h
  arc_add := St.gArc_add
  Γ := St.Y
  T := T
  hTΓ := hTΓ
  k := k
  ℓ := ℓ
  hk2 := hk2
  hℓ2 := hℓ2
  hσk := hσk
  hβ := hβ
  hNkℓ := hNkℓ
  seven := St.gSeven hseven
  cycΓ := St.gCyc hspan hcyc
end TightSetup
end GNW.CMap.TorusCoords
end

-- === MOD 185: GNW.TorusFiveSeven ===
section
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords)
private lemma det_sub_left_aux (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
lemma ne_zero_of_det_eq_one {T Γ : ℤ × ℤ} (h : det T Γ = 1) : Γ ≠ 0 := by
  rintro rfl
  rw [GNW.det_zero_right] at h
  exact zero_ne_one h
theorem walkCls_seven_simple {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsSimpleClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ) := by
  have hF : M.IsFamily (M.rewire A W) := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W :=
    hW.rewire_sum τ.ω τ.ω_α hA
  have h1 := hmax _ hF
  rw [hc, det_sub_left_aux] at h1
  refine ⟨by linarith, fun h0 => ?_⟩
  have heq : det (τ.cls (M.rewire A W)) Γ = det (τ.cls A) Γ := by
    rw [hc, det_sub_left_aux, h0, sub_zero]
  rcases hedge _ hF heq with h | h
  · rw [hc] at h
    exact Or.inl (sub_eq_self.1 h)
  · rw [hc] at h
    right
    rw [← hd, ← h]
    abel
private lemma list_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∀ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) →
      0 ≤ det (Ws.map (M.walkCls τ.ω)).sum Γ ∧
      (det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 →
        ∀ W ∈ Ws, M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ)
  | [], _ => by
    refine ⟨?_, fun _ W hW => by simp at hW⟩
    simp only [List.map_nil, List.sum_nil, GNW.det_zero_left, le_refl]
  | W :: Ws, hWs => by
    have h1 := walkCls_seven_simple τ hA hmax hedge hd (hWs W (by simp))
    have h2 := list_seven hA hmax hedge hd Ws (fun W' h => hWs W' (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, GNW.det_add_left]
    refine ⟨by linarith [h1.1, h2.1], fun h0 W' hW' => ?_⟩
    have e1 : det (M.walkCls τ.ω W) Γ = 0 := by linarith [h1.1, h2.1]
    have e2 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by linarith [h1.1, h2.1]
    rcases List.mem_cons.1 hW' with rfl | hW'
    · exact h1.2 e1
    · exact h2.2 e2 W' hW'
private lemma sum_eq_nsmul_of_zero_or (Γ : ℤ × ℤ) :
    ∀ L : List (ℤ × ℤ), (∀ x ∈ L, x = 0 ∨ x = Γ) → ∃ j : ℕ, L.sum = (j : ℤ) • Γ
  | [], _ => ⟨0, by simp⟩
  | x :: L, hL => by
    obtain ⟨j, hj⟩ := sum_eq_nsmul_of_zero_or Γ L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, hj]
    rcases hL x (by simp) with rfl | rfl
    · exact ⟨j, zero_add _⟩
    · refine ⟨j + 1, ?_⟩
      rw [Nat.cast_succ, add_smul, one_smul]
      abel
theorem walkCls_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • Γ) := by
  obtain ⟨Ws, hWs, -, hsum⟩ := hW.exists_simpleDecomp τ.ω
  rw [← hsum]
  have h := list_seven τ hA hmax hedge hd Ws hWs
  refine ⟨h.1, fun h0 => sum_eq_nsmul_of_zero_or Γ _ fun x hx => ?_⟩
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact h.2 h0 W' hW'
theorem exists_simple_walkCls_eq {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ := by
  obtain ⟨Ws, hWs, -, hsum⟩ := CMap.arcsAB_decomp τ.ω τ.ω_α hA hB
  have hsum' : (Ws.map (M.walkCls τ.ω)).sum = Γ := hsum.trans hd
  have h := list_seven τ hA hmax hedge hd Ws hWs
  have h0 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by rw [hsum', GNW.det_self]
  by_contra hne
  apply hΓ
  rw [← hsum']
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact (h.2 h0 W' hW').resolve_right fun h' => hne ⟨W', hWs W' hW', h'⟩
theorem exists_simple_walkCls_eq_of_det {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ T : ℤ × ℤ} (hTΓ : det T Γ = 1)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ :=
  exists_simple_walkCls_eq τ hA hB (ne_zero_of_det_eq_one hTΓ) hmax hedge hd
end GNW.CMap.TorusCoords
end

-- === MOD 187: GNW.TorusFiveRows ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
section General
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public noncomputable def fiveRowGraph (hτ : τ.IsGood) {A B : Finset D} (hA : M.IsFamily A)
    (hB : M.IsFamily B) (hspan : ∀ v : M.Vertex, ∃ d ∈ A, M.vert d = v) {a b : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hcB : ∀ C ∈ M.famCycles B, τ.cls C = b) {k ℓ : ℕ} (hk : (M.famCycles A).card = k)
    (hℓ : (M.famCycles B).card = ℓ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) {Γ : ℤ × ℤ}
    (hN : 0 < det (τ.cls A) Γ) (hSB : det (τ.cls B) Γ = det (τ.cls A) Γ)
    (hd : τ.cls A - τ.cls B = Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T Γ = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls A) Γ - det (τ.cls A) T) : GNW.Five.RowGraph :=
  (rowSetup hτ hA ha hcA hN hmax).coverRowGraph hspan T hTΓ k ℓ hk2 hℓ2 hσk hβ
    (kℓ_le_N (XA := τ.cls A) (XB := τ.cls B) (a := a) (b := b)
      (by rw [cls_eq_card_smul hA hcA, hk]) (by rw [cls_eq_card_smul hB hcB, hℓ]) hd hTΓ hSB hN)
    (fun _ hW => walkCls_seven τ hA hmax hedge hd hW)
    ((exists_simple_walkCls_eq_of_det τ hA hB hTΓ hmax hedge hd).imp
      fun _ hW => ⟨hW.1.toIsClosedWalk, hW.2⟩)
end General
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma N_pos : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by
  rw [← F.hSA]; omega
lemma hβ' : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S) - det (τ.cls F.A) F.T := by
  have h := F.hSA
  push_cast at h
  rw [← h]
  exact F.hβ
public noncomputable def setup : τ.TightSetup := rowSetup F.hτ F.hA F.ha F.hcA F.N_pos F.hmax
public noncomputable def coverRowGraph : GNW.Five.RowGraph :=
  fiveRowGraph F.hτ F.hA F.hB F.hAspan F.ha F.hcA F.hcB F.hk F.hℓ F.hk2 F.hℓ2 F.N_pos F.hSB F.hd
    F.hmax F.hedge F.hTΓ F.hσk F.hβ'
lemma setup_A : F.setup.A = F.A := rfl
lemma setup_Y : F.setup.Y = τ.curveCls F.S := rfl
lemma setup_p : F.setup.p = F.a := rfl
lemma setup_H (q : G.Dart × ℤ × ℤ) : F.setup.H q = frH F.hτ F.hA (τ.cover.cornerFace q) := rfl
lemma setup_lev (o : G.Dart) (z : ℤ × ℤ) : F.setup.lev o z = F.setup.H (ρ.toCMap.σ.symm o, z) :=
  rfl
lemma coverRowGraph_X : F.coverRowGraph.X = {q : G.Dart × ℤ × ℤ // q.1 ∈ F.A} := rfl
lemma coverRowGraph_X' : F.coverRowGraph.X = F.setup.Gap := rfl
lemma coverRowGraph_add : F.coverRowGraph.add = F.setup.gAdd := rfl
lemma coverRowGraph_next : F.coverRowGraph.next = F.setup.gNext := rfl
lemma coverRowGraph_row : F.coverRowGraph.row = F.setup.gRow := rfl
lemma coverRowGraph_arc : F.coverRowGraph.arc = F.setup.gArc := rfl
lemma coverRowGraph_Acls : F.coverRowGraph.Acls = τ.cls F.A := rfl
lemma coverRowGraph_Γ : F.coverRowGraph.Γ = τ.curveCls F.S := rfl
lemma coverRowGraph_T : F.coverRowGraph.T = F.T := rfl
lemma coverRowGraph_k : F.coverRowGraph.k = F.k := rfl
lemma coverRowGraph_ℓ : F.coverRowGraph.ℓ = F.ℓ := rfl
lemma add_val (g : F.setup.Gap) (w : ℤ × ℤ) :
    (F.coverRowGraph.add g w : F.setup.Gap).1 = (g.1.1, g.1.2 + w) := rfl
lemma next_val (g : F.setup.Gap) :
    (F.coverRowGraph.next g : F.setup.Gap).1 =
      (ρ.toCMap.rowNext F.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl
lemma row_val (g : F.setup.Gap) : F.coverRowGraph.row g = F.setup.lev g.1.1 g.1.2 := rfl
lemma arc_iff (g h : F.setup.Gap) :
    F.coverRowGraph.arc g h ↔ ∃ x : ρ.toCMap.Arc, ρ.toCMap.IsArc F.A x ∧
      x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧ h.1.2 = g.1.2 + ρ.toCMap.arcCls τ.ω x :=
  Iff.rfl
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 188: GNW.TorusFiveMain ===
section
namespace GNW.CMap.TorusCoords.FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem hamiltonian_of_parts (hShort : ¬ G.IsHamiltonian → F.coverRowGraph.ShortArc)
    (hDisc : ∀ {Pm Qm : F.coverRowGraph.X}, F.coverRowGraph.RewiringPoints Pm Qm →
      G.IsHamiltonian) :
    G.IsHamiltonian := by
  by_contra hH
  obtain ⟨Pm, Qm, hPQ⟩ := F.coverRowGraph.exists_rewiring_points (hShort hH)
  exact hH (hDisc hPQ)
end GNW.CMap.TorusCoords.FiveData
end

-- === MOD 190: GNW.TorusStrip ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def sIdx (n : ℕ) (k : ℤ) : Fin (n + 1) :=
  ⟨(k % ((n : ℤ) + 1)).toNat, by
    have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
    have h1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
    omega⟩
lemma sIdx_val (n : ℕ) (k : ℤ) : ((sIdx n k : ℕ) : ℤ) = k % ((n : ℤ) + 1) := by
  have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
  simp [sIdx, Int.toNat_of_nonneg h0]
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public def InSec (d : D) : Prop := ∃ i, d ∈ S.sector i
public instance : DecidablePred S.InSec := fun _ => Fintype.decidableExistsFintype
public def secInd (d : D) : ℤ := if S.InSec d then 1 else 0
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)
public def CylStep (p q : D × ℤ × ℤ) : Prop := q = (S.cut.σ p.1, p.2) ∨ q = τ.cover.α p
public def CylReach : D × ℤ × ℤ → D × ℤ × ℤ → Prop := Relation.ReflTransGen (τ.CylStep S)
public def SameSV (p q : D × ℤ × ℤ) : Prop := p.2 = q.2 ∧ S.cut.σ.SameCycle p.1 q.1
public abbrev SFace := τ.cover.Face × S.cut.Face
public def sface (p : D × ℤ × ℤ) : τ.SFace S := (τ.cover.face p, S.cut.face p.1)
public def SAt (X : τ.SFace S) (p : D × ℤ × ℤ) : Prop := X = τ.sface S p ∨ X = τ.sface S (τ.cover.α p)
public def SAdj (X Y : τ.SFace S) : Prop :=
  X ≠ Y ∧ ∃ p q, SameSV S p q ∧ τ.SAt S X p ∧ τ.SAt S Y q
lemma SameSV.symm {p q : D × ℤ × ℤ} (h : SameSV S p q) : SameSV S q p := ⟨h.1.symm, h.2.symm⟩
public def stripGraph : SimpleGraph (τ.SFace S) where
  Adj := τ.SAdj S
  symm := ⟨fun _ _ ⟨hne, p, q, hpq, hX, hY⟩ => ⟨hne.symm, q, p, hpq.symm, hY, hX⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
public noncomputable def sdist (X Y : τ.SFace S) : ℕ := (τ.stripGraph S).dist X Y
public noncomputable def sPos (k : ℤ) : ℤ × ℤ :=
  (k / ((n : ℤ) + 1)) • τ.curveCls S +
    ∑ i ∈ Finset.range (k % ((n : ℤ) + 1)).toNat, τ.segDisp S (sIdx n i)
public noncomputable def lGap (k : ℤ) : τ.SFace S := τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
public noncomputable def rGap (T : ℤ × ℤ) (k : ℤ) : τ.SFace S := τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T)
public def SLip (ψ : τ.cover.Face → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X.1 - ψ Y.1| ≤ 1
public def SLip' (ψ : τ.SFace S → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X - ψ Y| ≤ 1
end TorusCoords
end GNW.CMap
end

-- === MOD 196: GNW.TorusStripWalk ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} {S : M.VFCurve n}
lemma strip_mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma strip_pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL
lemma strip_inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact strip_pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'
lemma strip_pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩
lemma strip_not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => strip_inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [strip_mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
lemma strip_cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using strip_pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (strip_not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact strip_pow_mem_sector (by omega) (by omega)
lemma strip_cut_σ_pow_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (k : ℕ) : (S.cut.σ ^ k) x ∈ S.sector i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact strip_cut_σ_mem_sector hS ih
lemma strip_mem_sector_of_cut_σ (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : S.cut.σ x ∈ S.sector i) : x ∈ S.sector i := by
  obtain ⟨k, hk⟩ := ((Equiv.Perm.SameCycle.refl S.cut.σ x).apply_left).exists_nat_pow_eq
  rw [← hk]
  exact strip_cut_σ_pow_mem_sector hS hx k
lemma strip_sector_disjoint (hS : S.IsSimple) {i j : Fin (n + 1)} {d : D} (hi : d ∈ S.sector i)
    (hj : d ∈ S.sector j) : i = j :=
  hS.1 ((strip_mem_sector_vert hi).symm.trans (strip_mem_sector_vert hj))
lemma inSec_cut_σ_iff (hS : S.IsSimple) (d : D) : S.InSec (S.cut.σ d) ↔ S.InSec d :=
  ⟨fun ⟨i, hi⟩ => ⟨i, strip_mem_sector_of_cut_σ hS hi⟩,
    fun ⟨i, hi⟩ => ⟨i, strip_cut_σ_mem_sector hS hi⟩⟩
lemma crossingN_single (hS : S.IsSimple) (e : D) :
    S.crossingN (fun d => if d = e then 1 else 0) = S.secInd e := by
  unfold crossingN secInd
  simp only [Finset.sum_ite_eq']
  by_cases h : S.InSec e
  · rw [if_pos h]
    obtain ⟨i0, hi0⟩ := h
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0]
    · intro j _ hj
      rw [if_neg]
      intro hej
      exact hj (strip_sector_disjoint hS hej hi0)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'⟩
lemma crossingN_add (f g : D → ℤ) :
    S.crossingN (fun d => f d + g d) = S.crossingN f + S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_add_distrib]
lemma crossingN_sub (f g : D → ℤ) :
    S.crossingN (fun d => f d - g d) = S.crossingN f - S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib]
lemma crossingN_comb (a b c : ℤ) (f g h : D → ℤ) :
    S.crossingN (fun d => a * f d - b * g d - c * h d) =
      a * S.crossingN f - b * S.crossingN g - c * S.crossingN h := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
lemma strip_vert_prod_swap (l : List (Fin (n + 1))) (z : D) :
    M.vert ((l.map fun i => swap (S.inC i) (S.outC i)).prod z) = M.vert z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [← ih]
    generalize (l.map fun i => swap (S.inC i) (S.outC i)).prod z = w
    by_cases h1 : w = S.inC i
    · rw [h1, swap_apply_left, S.vert_outC, S.vert_inC]
    by_cases h2 : w = S.outC i
    · rw [h2, swap_apply_right, S.vert_inC, S.vert_outC]
    rw [swap_apply_of_ne_of_ne h1 h2]
lemma strip_vert_cut_σ (d : D) : M.vert (S.cut.σ d) = M.vert d := by
  rw [VFCurve.cut_σ, Perm.mul_apply, M.vert_σ, strip_vert_prod_swap]
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)
lemma strip_sameCycle_invariant {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma pairN_comb (a b c : ℤ) (m₁ m₂ m₃ : D → ℤ) :
    τ.pairN (fun d => a * m₁ d - b * m₂ d - c * m₃ d) =
      a • τ.pairN m₁ - b • τ.pairN m₂ - c • τ.pairN m₃ := by
  unfold pairN
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
theorem crossingN_faceBd (b : M.Face → ℤ) :
    S.crossingN (fun d => b (M.face d) - b (M.face (M.α d))) = 0 := by
  have hQ : ∀ c, (fun c => -b (M.cornerFace c)) (M.σ c) =
      (fun c => -b (M.cornerFace c)) c +
        (fun d => b (M.face d) - b (M.face (M.α d))) (M.σ c) := by
    intro c
    simp only [CMap.cornerFace]
    rw [M.face_α_eq_face_σ (M.σ c)]
    ring
  rw [S.crossingN_eq_radSum (f := fun d => b (M.face d) - b (M.face (M.α d)))
    (Q := fun c => -b (M.cornerFace c)) hQ]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) (fun F => -b F)
  simpa only [zero_add] using h0
variable {τ}
theorem crossingN_balancedN (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {C₁ C₂ : Finset D}
    (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂) (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {m : D → ℤ} (hm : M.BalancedN m) :
    S.crossingN (M.flowN m) = det (τ.pairN m) (τ.curveCls S) := by
  have hb₁ := (M.balanced_iff_balancedN C₁).1 h₁
  have hb₂ := (M.balanced_iff_balancedN C₂).1 h₂
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = det (τ.cls C₁) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = det (τ.pairN m) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = det (τ.cls C₁) (τ.pairN m) := ⟨_, rfl⟩
  set m' : D → ℤ := fun d => δ * m d - x * ind C₁ d - y * ind C₂ d with hm'
  have hfl : ∀ d, M.flowN m' d =
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d := by
    intro d; simp only [flowN, hm']; ring
  have hbal : M.BalancedN m' := by
    intro v
    simp only [hfl, Finset.sum_sub_distrib, ← Finset.mul_sum, hm v, hb₁ v, hb₂ v]
    ring
  have hpair : τ.pairN m' = 0 := by
    rw [hm', pairN_comb, ← cls_eq_pairN, ← cls_eq_pairN, hδ, hx, hy]
    ext <;> simp [det] <;> ring
  obtain ⟨b, hb⟩ := hZ m' hbal hpair
  have h0 : S.crossingN (M.flowN m') = 0 := by
    rw [show M.flowN m' = fun d => b (M.face d) - b (M.face (M.α d)) from funext hb]
    exact crossingN_faceBd S b
  have hlin : S.crossingN (M.flowN m') =
      δ * S.crossingN (M.flowN m) - x * S.crossingN (M.flowN (ind C₁)) -
        y * S.crossingN (M.flowN (ind C₂)) := by
    rw [show M.flowN m' = fun d =>
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d from funext hfl]
    exact VFCurve.crossingN_comb _ _ _ _ _ _
  have e₁ : S.crossingN (M.flowN (ind C₁)) = det (τ.cls C₁) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₁ h₁
  have e₂ : S.crossingN (M.flowN (ind C₂)) = det (τ.cls C₂) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₂ h₂
  rw [hlin, e₁, e₂] at h0
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact hdet
  apply mul_left_cancel₀ hδ0
  rw [hδ, hx, hy] at h0
  rw [hδ]
  unfold det at h0 ⊢
  linear_combination h0
variable {S}
lemma secInd_cut_σ (hS : S.IsSimple) (d : D) : S.secInd (S.cut.σ d) = S.secInd d := by
  rw [VFCurve.secInd, VFCurve.secInd]
  by_cases h : S.InSec d
  · rw [if_pos ((VFCurve.inSec_cut_σ_iff hS d).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((VFCurve.inSec_cut_σ_iff hS d).1 h')), if_neg h]
variable (τ)
theorem cylReach_walk (hS : S.IsSimple) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    ∃ m : D → ℤ,
      (∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN m d =
        (if v = M.vert p.1 then 1 else 0) - (if v = M.vert q.1 then 1 else 0)) ∧
      τ.pairN m = q.2 - p.2 ∧
      S.crossingN (M.flowN m) = S.secInd p.1 - S.secInd q.1 := by
  induction h with
  | refl =>
    refine ⟨0, fun v => ?_, ?_, ?_⟩
    · simp [flowN]
    · simp [pairN]
    · simp [VFCurve.crossingN, flowN]
  | @tail x y _ hxy ih =>
    obtain ⟨m, hv, hp, hc⟩ := ih
    rcases hxy with rfl | rfl
    · refine ⟨m, fun v => ?_, hp, ?_⟩
      · rw [hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (S.cut.σ x.1) then 1 else 0)
        rw [VFCurve.strip_vert_cut_σ]
      · rw [hc]
        show _ = S.secInd p.1 - S.secInd (S.cut.σ x.1)
        rw [secInd_cut_σ hS]
    · have hαiff : ∀ d, (M.α d = x.1) ↔ (d = M.α x.1) := fun d =>
        ⟨fun h => by rw [← h, M.α_α'], fun h => by rw [h, M.α_α']⟩
      have hfl : ∀ d, M.flowN (fun d => m d + if d = x.1 then 1 else 0) d =
          M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) := by
        intro d
        simp only [flowN]
        rw [if_congr (hαiff d) rfl rfl]
        ring
      refine ⟨fun d => m d + if d = x.1 then 1 else 0, fun v => ?_, ?_, ?_⟩
      · simp only [hfl, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_filter, Finset.mem_univ, true_and, hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (M.α x.1) then 1 else 0)
        simp only [@eq_comm _ (M.vert x.1) v, @eq_comm _ (M.vert (M.α x.1)) v]
        ring
      · unfold pairN at hp ⊢
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp]
        show _ = (x.2 + τ.ω x.1) - p.2
        abel
      · rw [show M.flowN (fun d => m d + if d = x.1 then 1 else 0) = fun d =>
            M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) from
            funext hfl, VFCurve.crossingN_add, VFCurve.crossingN_sub,
          VFCurve.crossingN_single hS, VFCurve.crossingN_single hS, hc]
        show _ = S.secInd p.1 - S.secInd (M.α x.1)
        ring
variable {τ}
theorem cylReach_same_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) (hd : p.1 = q.1) :
    det (q.2 - p.2) (τ.curveCls S) = 0 := by
  obtain ⟨m, hv, hp, hc⟩ := cylReach_walk τ hS h
  have hbal : M.BalancedN m := fun v => by rw [hv v, hd, sub_self]
  have := crossingN_balancedN S hτ hZ h₁ h₂ hdet hbal
  rw [hc, hd, sub_self, hp] at this
  exact this.symm
end TorusCoords
end GNW.CMap
end

-- === MOD 197: GNW.TorusStripHeight ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)
public def InStrip (X : τ.SFace S) : Prop := (τ.stripGraph S).Reachable (τ.lGap S 0) X
public def sshift (w : ℤ × ℤ) (X : τ.SFace S) : τ.SFace S := (τ.shiftFace w X.1, X.2)
public structure IsHeight (C : Finset D) (ψ : τ.cover.Face → ℤ) : Prop where
  rot : ∀ p : D × ℤ × ℤ, ψ (τ.cover.cornerFace (M.σ p.1, p.2)) =
    ψ (τ.cover.cornerFace p) + M.flow C (M.σ p.1)
  shift : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), ψ (τ.shiftFace w F) = ψ F + det (τ.cls C) w
public def PosCross (C : Finset D) : Prop := ∀ i, ∑ d ∈ S.sector i, M.flow C d = 1
section Aux
variable {τ S}
lemma strip_cover_face_φ_pow (j : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ j) p) = τ.cover.face p :=
  (τ.cover.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma strip_cover_φ_pow (j : ℕ) (d : D) (z : ℤ × ℤ) :
    (τ.cover.φ ^ j) (d, z) = ((M.φ ^ j) d, z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply]
    refine Prod.ext ?_ ?_
    · show M.φ ((M.φ ^ j) d) = (M.φ ^ (j + 1)) d
      rw [pow_succ', Perm.mul_apply]
    · show z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d) + τ.ω ((M.φ ^ j) d) =
        z + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.φ ^ t) d)
      rw [Finset.sum_range_succ, add_assoc]
lemma strip_cover_α_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.cover.α (shift w p) = shift w (τ.cover.α p) := by
  refine Prod.ext rfl ?_
  show p.2 + w + τ.ω p.1 = p.2 + τ.ω p.1 + w
  abel
lemma strip_sface_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.sface S (shift w p) = τ.sshift S w (τ.sface S p) := rfl
lemma strip_shiftFace_neg (w : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace (-w) (τ.shiftFace w F) = F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w + -w = p.2
  abel
lemma strip_shiftFace_injective (w : ℤ × ℤ) : Injective (τ.shiftFace w) := fun F G h => by
  rw [← strip_shiftFace_neg w F, h, strip_shiftFace_neg]
lemma strip_sshift_neg (w : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S (-w) (τ.sshift S w X) = X :=
  Prod.ext (strip_shiftFace_neg w X.1) rfl
lemma strip_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y :=
  strip_sameCycle_invariant hv h
lemma strip_cover_face_proj {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) :
    M.face p.1 = M.face q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1)
    (fun r => by simp only [cover_φ_apply]; exact M.face_φ r.1)
    ((τ.cover.face_eq_iff _ _).1 h)
lemma strip_cover_face_inv {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) : p.2 - G p.1 = q.2 - G q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1)
    (fun r => by simp only [cover_φ_apply, hG]; abel) ((τ.cover.face_eq_iff _ _).1 h)
lemma sIdx_eq_iff {k l : ℤ} : sIdx n k = sIdx n l ↔ k % ((n : ℤ) + 1) = l % ((n : ℤ) + 1) := by
  rw [Fin.ext_iff, ← sIdx_val, ← sIdx_val, Nat.cast_inj]
lemma sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  rw [sIdx_eq_iff]
  have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
  rwa [one_mul] at this
lemma sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', ← Nat.cast_inj (R := ℤ), sIdx_val]
  push_cast
  rw [sIdx_val]
  exact Int.add_emod k 1 _
lemma sIdx_fin (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)
lemma emod_succ_cases (k : ℤ) :
    ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) ∧
        (k + 1) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) + 1 ∧ k % ((n : ℤ) + 1) + 1 < (n : ℤ) + 1) ∨
      ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 ∧ (k + 1) % ((n : ℤ) + 1) = 0 ∧
        k % ((n : ℤ) + 1) + 1 = (n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  have hr1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ hN
  have hqr : k % ((n : ℤ) + 1) + ((n : ℤ) + 1) * (k / ((n : ℤ) + 1)) = k :=
    Int.emod_add_mul_ediv k _
  rcases lt_or_eq_of_le (show k % ((n : ℤ) + 1) + 1 ≤ (n : ℤ) + 1 by omega) with hlt | heq
  · left
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := k % ((n : ℤ) + 1) + 1)
      (q := k / ((n : ℤ) + 1)) hN).2 ⟨by linear_combination hqr, by omega, hlt⟩
    exact ⟨h1, h2, hlt⟩
  · right
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := 0)
      (q := k / ((n : ℤ) + 1) + 1) hN).2 ⟨by linear_combination hqr - heq, le_refl _, hN⟩
    exact ⟨h1, h2, heq⟩
end Aux
variable {τ S}
lemma IsHeight.add_const {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (c : ℤ) :
    τ.IsHeight C (fun F => ψ F + c) :=
  ⟨fun p => by simp only [h.rot p]; ring, fun F w => by simp only [h.shift F w]; ring⟩
variable (τ S)
lemma sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  unfold sPos
  rcases emod_succ_cases (n := n) k with ⟨h1, h2, hlt⟩ | ⟨h1, h2, heq⟩
  · have e : sIdx n (((k % ((n : ℤ) + 1)).toNat : ℕ) : ℤ) = sIdx n k := by
      rw [Int.toNat_of_nonneg hr0, sIdx_eq_iff, Int.emod_emod]
    rw [h1, h2, show (k % ((n : ℤ) + 1) + 1).toNat = (k % ((n : ℤ) + 1)).toNat + 1 by omega,
      Finset.sum_range_succ, e]
    abel
  · have hn : (k % ((n : ℤ) + 1)).toNat = n := by omega
    have e : sIdx n k = sIdx n ((n : ℕ) : ℤ) := by
      rw [sIdx_eq_iff, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (n : ℤ)) (by omega)]
      omega
    rw [h1, h2, hn, e]
    simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero, add_smul, one_smul]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n]
    unfold curveCls
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) (n + 1)]
    simp only [sIdx_fin]
lemma sPos_add (k : ℤ) : τ.sPos S (k + (n + 1)) = τ.sPos S k + τ.curveCls S := by
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  unfold sPos
  have h1 : (k + ((n : ℤ) + 1)) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 := by
    have := Int.add_mul_ediv_right k 1 hN
    rwa [one_mul] at this
  have h2 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h1, h2, add_smul, one_smul]
  abel
section Shift
variable {τ S}
lemma stripGraph_adj_sshift_of (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) := by
  obtain ⟨hne, p, q, hpq, hX, hY⟩ := h
  refine ⟨fun h' => hne ?_, shift w p, shift w q, ⟨?_, hpq.2⟩, ?_, ?_⟩
  · rw [← strip_sshift_neg w X, h', strip_sshift_neg]
  · show p.2 + w = q.2 + w
    rw [hpq.1]
  · rcases hX with rfl | rfl
    · exact Or.inl (strip_sface_shift w p).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
  · rcases hY with rfl | rfl
    · exact Or.inl (strip_sface_shift w q).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
public def sshiftHom (w : ℤ × ℤ) : τ.stripGraph S →g τ.stripGraph S where
  toFun := τ.sshift S w
  map_rel' h := stripGraph_adj_sshift_of w h
lemma sshiftHom_apply (w : ℤ × ℤ) (X : τ.SFace S) :
    sshiftHom (τ := τ) (S := S) w X = τ.sshift S w X := rfl
lemma Reachable.sshift (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
  have := h.map (sshiftHom (τ := τ) (S := S) w)
  simpa only [sshiftHom_apply] using this
lemma sdist_sshift_le (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) ≤ τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  unfold sdist
  rw [← hp]
  have := SimpleGraph.dist_le (p.map (sshiftHom (τ := τ) (S := S) w))
  rw [SimpleGraph.Walk.length_map] at this
  simpa only [sshiftHom_apply] using this
end Shift
variable {τ S}
lemma stripGraph_adj_sshift (w : ℤ × ℤ) {X Y : τ.SFace S} :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) ↔ (τ.stripGraph S).Adj X Y := by
  refine ⟨fun h => ?_, stripGraph_adj_sshift_of w⟩
  have := stripGraph_adj_sshift_of (-w) h
  rwa [strip_sshift_neg, strip_sshift_neg] at this
lemma sdist_sshift (w : ℤ × ℤ) (X Y : τ.SFace S) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) = τ.sdist S X Y := by
  by_cases h : (τ.stripGraph S).Reachable X Y
  · apply le_antisymm (sdist_sshift_le w h)
    have := sdist_sshift_le (-w) (Reachable.sshift w h)
    rwa [strip_sshift_neg, strip_sshift_neg] at this
  · have h' : ¬ (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
      intro h'
      apply h
      have := Reachable.sshift (-w) h'
      rwa [strip_sshift_neg, strip_sshift_neg] at this
    unfold sdist
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']
lemma lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.cut.cornerFace (S.outC 0) := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = _
  rw [CMap.cornerFace_eq, VFCurve.cut_α, CMap.face_eq_iff]
  exact VFCurve.cut_sameCycle_outC hS _ _
lemma rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.cut.cornerFace (S.inC 0) := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = _
  rw [← VFCurve.cut_cornerFace_inC_eq_face hS]
  exact VFCurve.cut_cornerFace_inC hS _ _
lemma rGap_fst (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).1 = τ.shiftFace T (τ.lGap S k).1 := by
  show τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k + T) =
    τ.shiftFace T (τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)))
  rw [shiftFace_face, ← strip_cover_α_shift, τ.cover.face_α_eq_face_σ]
  rfl
lemma lGap_add (k : ℤ) : τ.lGap S (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.lGap S k) := by
  unfold lGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift, ← strip_cover_α_shift]
  rfl
lemma rGap_add (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S T (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.rGap S T k) := by
  unfold rGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift]
  show τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + τ.curveCls S + T) =
    τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T + τ.curveCls S)
  rw [add_right_comm]
lemma lGap_fst_eq (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  have e1 : (τ.lGap S k).1 = τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k) := by
    show τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) = _
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  have e2 : (τ.cover.φ ^ S.segLen (sIdx n k)) (M.σ (S.outC (sIdx n k)), τ.sPos S k) =
      (M.σ (S.inC (sIdx n k + 1)), τ.sPos S k + τ.segDisp S (sIdx n k)) := by
    rw [strip_cover_φ_pow, S.pow_segLen]
    rfl
  rw [e1, sPos_succ, sIdx_succ, ← e2, strip_cover_face_φ_pow]
lemma lGap_witness (hS : S.IsSimple) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.lGap S k) p ∧ τ.SAt S (τ.lGap S (k + 1)) q := by
  refine ⟨(M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)),
    (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)), ⟨rfl, ?_⟩, Or.inl ?_, Or.inr rfl⟩
  · have h : S.cut.σ.SameCycle (S.outC (sIdx n (k + 1))) (S.cut.σ (S.outC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rw [VFCurve.cut_σ_outC hS] at h
    exact h.symm
  · refine Prod.ext (lGap_fst_eq k) ?_
    rw [lGap_snd hS]
    show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
    rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
    exact VFCurve.cut_cornerFace_outC hS _ _
lemma rGap_witness (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.rGap S T k) p ∧ τ.SAt S (τ.rGap S T (k + 1)) q := by
  refine ⟨(S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T),
    (M.σ (S.outC (sIdx n (k + 1))), τ.sPos S (k + 1) + T), ⟨rfl, ?_⟩, Or.inr ?_, Or.inl rfl⟩
  · have h : S.cut.σ.SameCycle (S.inC (sIdx n (k + 1))) (S.cut.σ (S.inC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rwa [VFCurve.cut_σ_inC hS] at h
  · refine Prod.ext ?_ ?_
    · rw [rGap_fst, lGap_fst_eq]
      show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
        τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
      rw [τ.cover.face_α_eq_face_σ]
      rfl
    · rw [rGap_snd hS]
      exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)
lemma lGap_fst_ne (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.lGap S k).1 ≠ (τ.lGap S (k + 1)).1 := by
  intro h
  have h' : τ.cover.face (M.α (S.outC (sIdx n k)), τ.sPos S k + τ.ω (S.outC (sIdx n k))) =
      τ.cover.face (M.α (S.outC (sIdx n (k + 1))),
        τ.sPos S (k + 1) + τ.ω (S.outC (sIdx n (k + 1)))) := h
  have hf := strip_cover_face_proj h'
  dsimp only at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hi := hS.2 hf
  have hn : n = 0 := by
    have hm := sIdx_eq_iff.1 hi
    rcases emod_succ_cases (n := n) k with ⟨-, h2, -⟩ | ⟨-, h2, heq⟩
    · omega
    · omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hz := strip_cover_face_inv hG h'
  dsimp only at hz
  rw [← hi, sPos_succ] at hz
  have hseg : τ.segDisp S (sIdx n k) = 0 := by linear_combination -hz
  apply hΓ
  have hall : ∀ i : Fin (n + 1), i = sIdx n k := fun i =>
    Fin.ext (by have := i.isLt; have := (sIdx n k).isLt; omega)
  unfold curveCls
  rw [Finset.sum_eq_single (sIdx n k) (fun i _ hi' => absurd (hall i) hi')
    (fun h0 => absurd (Finset.mem_univ _) h0)]
  exact hseg
lemma lGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.lGap S k) (τ.lGap S (k + 1)) :=
  ⟨fun h => lGap_fst_ne hS hΓ k (congrArg Prod.fst h), lGap_witness hS k⟩
lemma rGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  refine ⟨fun h => ?_, rGap_witness hS T k⟩
  have h1 := congrArg Prod.fst h
  rw [rGap_fst, rGap_fst] at h1
  exact lGap_fst_ne hS hΓ k (strip_shiftFace_injective T h1)
lemma lGap_reach_succ (hS : S.IsSimple) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.lGap S k) (τ.lGap S (k + 1)) := by
  by_cases h : τ.lGap S k = τ.lGap S (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, lGap_witness hS k⟩
lemma rGap_reach_succ (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  by_cases h : τ.rGap S T k = τ.rGap S T (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, rGap_witness hS T k⟩
lemma inStrip_lGap (hS : S.IsSimple) (k : ℤ) : τ.InStrip S (τ.lGap S k) := by
  unfold InStrip
  induction k using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (lGap_reach_succ hS _)
  | pred i ih =>
    have h := lGap_reach_succ (τ := τ) hS (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.symm
lemma InStrip.of_adj {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    τ.InStrip S Y :=
  SimpleGraph.Reachable.trans hX h.reachable
lemma InStrip.sshift_curveCls (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.InStrip S (τ.sshift S (τ.curveCls S) X) := by
  have h1 := Reachable.sshift (τ.curveCls S) hX
  rw [← lGap_add] at h1
  exact SimpleGraph.Reachable.trans (inStrip_lGap hS _) h1
lemma IsHeight.lGap_succ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S (k + 1)).1 = ψ (τ.lGap S k).1 + 1 := by
  have e1 : (τ.lGap S k).1 = τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    lGap_fst_eq k
  have e2 : (τ.lGap S (k + 1)).1 =
      τ.cover.cornerFace (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    (τ.cover.cornerFace_eq _).symm
  rw [e1, e2, ← S.pow_sectorLen (sIdx n (k + 1))]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen (sIdx n (k + 1))) (S.inC (sIdx n (k + 1))),
      τ.sPos S (k + 1))) = ψ (τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1))) +
      ∑ j ∈ Finset.range (S.sectorLen (sIdx n (k + 1))),
        M.flow C ((M.σ ^ (j + 1)) (S.inC (sIdx n (k + 1)))) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, τ.sPos S (k + 1))))
      (h := M.flow C) (fun c => hC.rot (c, τ.sPos S (k + 1))) _ _
  rw [hP, ← S.sum_sector (M.flow C) (sIdx n (k + 1)), hpos (sIdx n (k + 1))]
lemma IsHeight.rGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (T : ℤ × ℤ)
    (k : ℤ) : ψ (τ.rGap S T k).1 = ψ (τ.lGap S k).1 + det (τ.cls C) T := by
  rw [rGap_fst, hC.shift]
lemma strip_abs_flow_partial {C : Finset D} (hC : M.IsFamily C) {P : D → ℤ}
    (hP : ∀ c, P (M.σ c) = P c + M.flow C (M.σ c)) {c c' : D} (h : M.vert c = M.vert c') :
    |P c' - P c| ≤ 1 := by
  classical
  have hex : ∃ t : ℕ, (M.σ ^ t) c = c' := ((M.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  have ht : (M.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (M.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' hP (Nat.find hex) c
  rw [ht] at hpot
  have hinj : Set.InjOn (fun j => (M.σ ^ (j + 1)) c) (Finset.range (Nat.find hex) : Set ℕ) := by
    have key : ∀ a b, a < b → b < Nat.find hex → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
      intro a b hab hb heq
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : (M.σ ^ (p + 1)) c = c := by
        have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
          rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
        exact (M.σ ^ (a + 1)).injective this
      have h2 : (M.σ ^ (Nat.find hex - (p + 1))) c = c' := by
        have : (M.σ ^ Nat.find hex) c = (M.σ ^ (Nat.find hex - (p + 1))) ((M.σ ^ (p + 1)) c) := by
          rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
        rw [h1] at this; rw [← this]; exact ht
      exact hmin _ (by omega) h2
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b hlt hb hab
    · exact key b a hlt ha hab.symm
  set T := (Finset.range (Nat.find hex)).image (fun j => (M.σ ^ (j + 1)) c) with hT
  have hsum : ∑ j ∈ Finset.range (Nat.find hex), M.flow C ((M.σ ^ (j + 1)) c) =
      ∑ d ∈ T, M.flow C d := (Finset.sum_image hinj).symm
  have hTv : ∀ d ∈ T, M.vert d = M.vert c := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hflow : ∑ d ∈ T, M.flow C d =
      ((T.filter (· ∈ C)).card : ℤ) - (T.filter (fun d => M.α d ∈ C)).card := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (T.filter (· ∈ C)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hC.out_le (M.vert c))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hTv d hd.1⟩
  have h2 : (T.filter (fun d => M.α d ∈ C)).card ≤ 1 := by
    rw [← Finset.card_image_of_injective _ M.α.injective]
    refine le_trans (Finset.card_le_card ?_) (hC.in_le (M.vert c))
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.2, ?_⟩
    show M.vert (M.α (M.α d)) = M.vert c
    rw [M.α_α']
    exact hTv d hd.1
  rw [hpot, add_sub_cancel_left, hsum, hflow, abs_le]
  constructor <;> omega
lemma strip_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · rw [← M.vert_σ (M.σ.symm p.1), Equiv.apply_symm_apply]
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply]
      simp
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩
lemma IsHeight.sLip {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hCf : M.IsFamily C) : τ.SLip S ψ := by
  intro X Y hXY
  obtain ⟨-, p, q, hpq, hX, hY⟩ := hXY
  obtain ⟨c, hc, hcX⟩ := strip_sAt_corner hX
  obtain ⟨c', hc', hcY⟩ := strip_sAt_corner hY
  have hv : M.vert p.1 = M.vert q.1 :=
    strip_sameCycle_inv (VFCurve.strip_vert_cut_σ (S := S)) hpq.2
  rw [hcX, hcY, ← hpq.1, abs_sub_comm]
  exact strip_abs_flow_partial (P := fun x => ψ (τ.cover.cornerFace (x, p.2))) hCf
    (fun x => hC.rot (x, p.2)) (hc.trans (hv.trans hc'.symm))
variable (τ S)
public noncomputable def fL (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + τ.sdist S (τ.lGap S k) X}
public noncomputable def gR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + 1 + τ.sdist S (τ.rGap S T k) X}
public noncomputable def hR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ := min (τ.fL S X) (τ.gR S T X)
public noncomputable def mdist (a : ℤ → ℤ) (G : ℤ → τ.SFace S) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}
variable {τ S}
section MDist
lemma SLip.abs_le_length {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (p : (τ.stripGraph S).Walk X Y) : |χ X.1 - χ Y.1| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U V W h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    have h1 := hχ U V h
    calc |χ U.1 - χ W.1| ≤ |χ U.1 - χ V.1| + |χ V.1 - χ W.1| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
lemma SLip.le_dist {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (hr : (τ.stripGraph S).Reachable X Y) : χ Y.1 ≤ χ X.1 + τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h := hχ.abs_le_length p
  rw [hp] at h
  have := (abs_le.1 h).1
  unfold sdist
  linarith
variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG
theorem mdist_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.mdist S a G X = a k + τ.sdist S (G k) X) ∧
      ∀ k, τ.mdist S a G X ≤ a k + τ.sdist S (G k) X := by
  have hbdd : BddBelow {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X} := by
    refine ⟨χ X.1, ?_⟩
    rintro v ⟨k, rfl⟩
    have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
    rw [hχG k] at this
    exact this
  have hne : {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}.Nonempty := ⟨_, 0, rfl⟩
  exact ⟨Int.csInf_mem hne hbdd, fun k => csInf_le hbdd ⟨k, rfl⟩⟩
theorem mdist_ge {X : τ.SFace S} (hX : τ.InStrip S X) : χ X.1 ≤ τ.mdist S a G X := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  rw [hk]
  have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
  rw [hχG k] at this
  exact this
theorem mdist_G (k : ℤ) : τ.mdist S a G (G k) = a k := by
  apply le_antisymm
  · have := (mdist_spec hG hχ hχG (hG k)).2 k
    simpa [sdist] using this
  · have := mdist_ge hG hχ hχG (hG k)
    rwa [hχG k] at this
theorem mdist_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.mdist S a G X - τ.mdist S a G Y| ≤ 1 := by
  have key : ∀ {U V : τ.SFace S}, τ.InStrip S U → (τ.stripGraph S).Adj U V →
      τ.mdist S a G V ≤ τ.mdist S a G U + 1 := by
    intro U V hU hUV
    obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hU
    have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hU hUV)).2 k
    have h2 : τ.sdist S (G k) V ≤ τ.sdist S (G k) U + 1 := by
      have := hUV.reachable.dist_triangle_right (G k)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hUV] at this
      exact this
    have h2' : (τ.sdist S (G k) V : ℤ) ≤ τ.sdist S (G k) U + 1 := by exact_mod_cast h2
    rw [hk]
    linarith
  rw [abs_le]
  constructor <;> linarith [key hX h, key (InStrip.of_adj hX h) h.symm]
theorem mdist_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ G k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.mdist S a G Y = τ.mdist S a G X - 1 := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  have hr : (τ.stripGraph S).Reachable X (G k) := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hX) (hG k)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (hne k) p
  refine ⟨Y, hXY, le_antisymm ?_ ?_⟩
  · have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hX hXY)).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have h2' : (τ.sdist S (G k) Y : ℤ) ≤ p'.length := by exact_mod_cast h2
    rw [hk, h3]
    push_cast
    linarith
  · have := mdist_lip hG hχ hχG hX hXY
    rw [abs_le] at this
    linarith [this.2]
theorem mdist_shift (c : ℤ × ℤ) (N : ℤ) (hGs : ∀ k, G (k + N) = τ.sshift S c (G k))
    (has : ∀ k, a (k + N) = a k + N) {X : τ.SFace S} (hX : τ.InStrip S X)
    (hX' : τ.InStrip S (τ.sshift S c X)) :
    τ.mdist S a G (τ.sshift S c X) = τ.mdist S a G X + N := by
  obtain ⟨⟨k, hk⟩, hle⟩ := mdist_spec hG hχ hχG hX
  obtain ⟨⟨k', hk'⟩, hle'⟩ := mdist_spec hG hχ hχG hX'
  apply le_antisymm
  · have := hle' (k + N)
    rw [hGs, sdist_sshift, has] at this
    rw [hk]
    linarith
  · have := hle (k' - N)
    have e1 := hGs (k' - N)
    rw [sub_add_cancel] at e1
    have e2 := has (k' - N)
    rw [sub_add_cancel] at e2
    rw [hk', e1, sdist_sshift, e2]
    linarith
end MDist
section F
variable (hS : S.IsSimple) {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ)
  (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
include hS hψ hψL
theorem fL_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.fL S X = k + τ.sdist S (τ.lGap S k) X) ∧
      ∀ k, τ.fL S X ≤ k + τ.sdist S (τ.lGap S k) X :=
  mdist_spec (a := fun k => k) (inStrip_lGap hS) hψ hψL hX
theorem fL_ge {X : τ.SFace S} (hX : τ.InStrip S X) : ψ X.1 ≤ τ.fL S X :=
  mdist_ge (a := fun k => k) (inStrip_lGap hS) hψ hψL hX
theorem fL_lGap (k : ℤ) : τ.fL S (τ.lGap S k) = k :=
  mdist_G (a := fun k => k) (inStrip_lGap hS) hψ hψL k
theorem fL_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.fL S X - τ.fL S Y| ≤ 1 :=
  mdist_lip (a := fun k => k) (inStrip_lGap hS) hψ hψL hX h
theorem fL_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.lGap S k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.fL S Y = τ.fL S X - 1 :=
  mdist_descent (a := fun k => k) (inStrip_lGap hS) hψ hψL hX hne
theorem fL_shift {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.fL S (τ.sshift S (τ.curveCls S) X) = τ.fL S X + (n + 1) :=
  mdist_shift (a := fun k => k) (inStrip_lGap hS) hψ hψL (τ.curveCls S) ((n : ℤ) + 1)
    lGap_add (fun _ => rfl) hX (InStrip.sshift_curveCls hS hX)
end F
section G
variable (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
  {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
include hS hR0 hφ hφR
lemma strip_sLip_add_one : τ.SLip S (fun F => φ F + 1) := fun X Y h => by
  show |φ X.1 + 1 - (φ Y.1 + 1)| ≤ 1
  rw [show φ X.1 + 1 - (φ Y.1 + 1) = φ X.1 - φ Y.1 by ring]
  exact hφ X Y h
lemma strip_rGap_add_one : ∀ k, (fun F => φ F + 1) (τ.rGap S T k).1 = (fun k : ℤ => k + 1) k :=
  fun k => by
    show φ (τ.rGap S T k).1 + 1 = k + 1
    rw [hφR]
theorem gR_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.gR S T X = k + 1 + τ.sdist S (τ.rGap S T k) X) ∧
      ∀ k, τ.gR S T X ≤ k + 1 + τ.sdist S (τ.rGap S T k) X :=
  mdist_spec (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX
theorem gR_ge {X : τ.SFace S} (hX : τ.InStrip S X) : φ X.1 + 1 ≤ τ.gR S T X :=
  mdist_ge (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX
theorem gR_rGap (k : ℤ) : τ.gR S T (τ.rGap S T k) = k + 1 :=
  mdist_G (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) k
theorem gR_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.gR S T X - τ.gR S T Y| ≤ 1 :=
  mdist_lip (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX h
theorem gR_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.rGap S T k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.gR S T Y = τ.gR S T X - 1 :=
  mdist_descent (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX hne
theorem gR_shift (hT : det T (τ.curveCls S) = 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.gR S T (τ.sshift S (τ.curveCls S) X) = τ.gR S T X + (n + 1) :=
  mdist_shift (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) (τ.curveCls S) ((n : ℤ) + 1) (rGap_add T)
    (fun k => by ring) hX (InStrip.sshift_curveCls hS hX)
end G
theorem le_hR (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) (hχL : ∀ k, χ (τ.lGap S k).1 = k)
    (hχR : ∀ k, χ (τ.rGap S T k).1 = k + 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    χ X.1 ≤ τ.hR S T X := by
  have hφ : τ.SLip S (fun F => χ F - 1) := fun X Y h => by
    show |χ X.1 - 1 - (χ Y.1 - 1)| ≤ 1
    rw [show χ X.1 - 1 - (χ Y.1 - 1) = χ X.1 - χ Y.1 by ring]
    exact hχ X Y h
  have hφR : ∀ k, (fun F => χ F - 1) (τ.rGap S T k).1 = k := fun k => by
    show χ (τ.rGap S T k).1 - 1 = k
    rw [hχR]
    ring
  have h1 := fL_ge hS hχ hχL hX
  have h2 := gR_ge hS hR0 hφ hφR hX
  unfold hR
  refine le_min h1 ?_
  have : χ X.1 - 1 + 1 ≤ τ.gR S T X := h2
  linarith
theorem fL_lt_gR_lGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφL : ∀ k, φ (τ.lGap S k).1 = k)
    (hφR : ∀ k, φ (τ.rGap S T k).1 = k) (k : ℤ) :
    τ.fL S (τ.lGap S k) = k ∧ k + 1 ≤ τ.gR S T (τ.lGap S k) := by
  refine ⟨fL_lGap hS hφ hφL k, ?_⟩
  have := gR_ge hS hR0 hφ hφR (inStrip_lGap hS k)
  rwa [hφL] at this
theorem gR_lt_fL_rGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    (hψR : ∀ k, k + 2 ≤ ψ (τ.rGap S T k).1) (k : ℤ) :
    τ.gR S T (τ.rGap S T k) = k + 1 ∧ k + 2 ≤ τ.fL S (τ.rGap S T k) := by
  refine ⟨gR_rGap hS hR0 hφ hφR k, ?_⟩
  exact le_trans (hψR k) (fL_ge hS hψ hψL (hR0 k))
end GNW.CMap.TorusCoords
end

-- === MOD 198: GNW.TorusInterval ===
section
namespace GNW.TorusInterval
public def InMod (N a b x y : ℤ) : Prop := ∃ j : ℤ, x ≤ a + j * N ∧ b + j * N ≤ y
theorem shift_mul (N : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (j : ℤ) :
    ∀ u v, P u v → P (u + j * N) (v + j * N) := by
  refine Int.induction_on j ?_ ?_ ?_
  · intro u v h
    simpa using h
  · intro k ih u v h
    have h' := hadd _ _ (ih u v h)
    have e1 : u + ((k : ℤ) + 1) * N = u + (k : ℤ) * N + N := by ring
    have e2 : v + ((k : ℤ) + 1) * N = v + (k : ℤ) * N + N := by ring
    rw [e1, e2]
    exact h'
  · intro k ih u v h
    have h' := hsub _ _ (ih u v h)
    have e1 : u + (-(k : ℤ) - 1) * N = u + -(k : ℤ) * N - N := by ring
    have e2 : v + (-(k : ℤ) - 1) * N = v + -(k : ℤ) * N - N := by ring
    rw [e1, e2]
    exact h'
theorem explicit_of_inMod (N x y : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N))
    (h : ∃ u v, P u v ∧ InMod N u v x y) :
    ∃ u v, P u v ∧ x ≤ u ∧ v ≤ y := by
  obtain ⟨u, v, hp, j, h1, h2⟩ := h
  exact ⟨u + j * N, v + j * N, shift_mul N P hadd hsub j u v hp, h1, h2⟩
theorem normalize (N x : ℤ) (hN : 0 < N) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (r s : ℤ) (h : P r s) :
    ∃ r' s', P r' s' ∧ s' - r' = s - r ∧ x ≤ r' ∧ r' < x + N := by
  have h1 := Int.mul_ediv_add_emod (r - x) N
  have h2 := Int.emod_nonneg (r - x) (ne_of_gt hN)
  have h3 := Int.emod_lt_of_pos (r - x) hN
  have hs := shift_mul N P hadd hsub (-((r - x) / N)) r s h
  have e1 : r + -((r - x) / N) * N = r - N * ((r - x) / N) := by ring
  have e2 : s + -((r - x) / N) * N = s - N * ((r - x) / N) := by ring
  rw [e1, e2] at hs
  generalize N * ((r - x) / N) = Q at h1 hs
  generalize (r - x) % N = t at h1 h2 h3
  exact ⟨_, _, hs, by omega, by omega, by omega⟩
theorem red_blue_everywhere (N m n : ℤ) (Red Blue : ℤ → ℤ → Prop)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 2 * (m + n) ≤ N)
    (hRed_le : ∀ u v, Red u v → u ≤ v)
    (hRed_add : ∀ u v, Red u v → Red (u + N) (v + N))
    (hRed_sub : ∀ u v, Red u v → Red (u - N) (v - N))
    (hBlue_add : ∀ a b, Blue a b → Blue (a + N) (b + N))
    (hBlue_sub : ∀ a b, Blue a b → Blue (a - N) (b - N))
    (fact1 : ∀ x a b, Blue a b → x + m < a → b < x + N →
        ∃ u v, Red u v ∧ InMod N u v x (x + m - 1))
    (fact2 : ∀ y u v, Red u v → y + n - 1 < u → v < y - 1 + N →
        ∃ a b, Blue a b ∧ InMod N a b y (y + n - 1))
    (R₀ : ∃ u v, Red u v ∧ v - u + 1 ≤ m) :
    (∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1) ∧
    (∀ y, ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1) := by
  have hN0 : 0 < N := by omega
  have redIn : ∀ x, (∃ u v, Red u v ∧ InMod N u v x (x + m - 1)) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 :=
    fun x h => explicit_of_inMod N x (x + m - 1) Red hRed_add hRed_sub h
  have blueIn : ∀ y, (∃ a b, Blue a b ∧ InMod N a b y (y + n - 1)) →
      ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1 :=
    fun y h => explicit_of_inMod N y (y + n - 1) Blue hBlue_add hBlue_sub h
  have fromY : ∀ x y u v, x + m + 1 ≤ y → y + n ≤ x + N → Red u v →
      y + n - 1 < u → v < y - 1 + N →
      ∃ u' v', Red u' v' ∧ x ≤ u' ∧ v' ≤ x + m - 1 := by
    intro x y u v hy1 hy2 hr hu hv
    obtain ⟨a, b, hb, ha1, hb1⟩ := blueIn y (fact2 y u v hr hu hv)
    exact redIn x (fact1 x a b hb (by omega) (by omega))
  have step : ∀ x r s, Red r s → s - r + 1 ≤ m → x ≤ r → r < x + N →
      (r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x r s hr hc hx1 hx2 hcase
    rcases hcase with h | h
    · by_cases hmt : s - x ≤ m - 1
      · exact fromY x (x + m + 1) (r + N) (s + N) le_rfl (by omega) (hRed_add r s hr)
          (by omega) (by omega)
      · exact fromY x (s + 2) (r + N) (s + N) (by omega) (by omega) (hRed_add r s hr)
          (by omega) (by omega)
    · exact fromY x (x + m + 1) r s le_rfl (by omega) hr (by omega) (by omega)
  have redAll : ∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x
    obtain ⟨r0, s0, hr0, hc0⟩ := R₀
    obtain ⟨r, s, hr, hrs, hx1, hx2⟩ := normalize N x hN0 Red hRed_add hRed_sub r0 s0 hr0
    by_cases hcase : r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x
    · exact step x r s hr (by omega) hx1 hx2 hcase
    ·
      obtain ⟨u1, v1, hr1, hu1, hv1⟩ :=
        step (x + 1) r s hr (by omega) (by omega) (by omega) (Or.inl (by omega))
      have hle := hRed_le u1 v1 hr1
      exact step x u1 v1 hr1 (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨redAll, fun y => ?_⟩
  obtain ⟨u, v, hr, hu, hv⟩ := redAll (y + n)
  exact blueIn y (fact2 y u v hr (by omega) (by omega))
end GNW.TorusInterval
end

-- === MOD 199: GNW.TorusStripReachAux ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma sr_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm
lemma sr_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm
lemma sr_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma sr_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]
lemma sr_ι_cover_φ {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (r : D × ℤ × ℤ) :
    (τ.cover.φ r).2 - G (τ.cover.φ r).1 = r.2 - G r.1 := by
  simp only [cover_φ_apply]
  rw [hG]
  abel
lemma sr_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, sr_ι_cover_φ hG]
    exact ih
lemma sr_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sr_cover_φ_pow_fst m p).trans hm
    have a2 := (sr_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)
lemma sr_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sr_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)
lemma sr_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm
lemma sr_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel
lemma sr_cylReach_σ_pow (x : D) (z : ℤ × ℤ) (k : ℕ) :
    τ.CylReach S (x, z) ((S.cut.σ ^ k) x, z) := by
  induction k with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]
lemma sr_cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q := by
  obtain ⟨k, hk⟩ := h.2.exists_nat_pow_eq
  have hq : q = ((S.cut.σ ^ k) p.1, p.2) := Prod.ext hk.symm h.1.symm
  rw [hq]
  exact sr_cylReach_σ_pow p.1 p.2 k
lemma sr_cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hst with rfl | rfl
    · exact sr_cylReach_of_sameSV ⟨rfl, ((Perm.SameCycle.refl _ _).apply_right).symm⟩
    · exact Relation.ReflTransGen.single (Or.inr (τ.cover.α_α _).symm)
lemma sr_cylStep_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    τ.CylStep S (p.1, p.2 + w) (q.1, q.2 + w) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
lemma sr_cylReach_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    τ.CylReach S (p.1, p.2 + w) (q.1, q.2 + w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (sr_cylStep_shift w hst)
lemma sr_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sr_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))
lemma sr_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']
lemma sr_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sr_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx
theorem sr_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sr_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sr_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, sr_cover_face_pow, h1])
          (by rw [sr_cover_φ_pow_fst, sr_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (sr_cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
      sr_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, h1]) (by rw [sr_cover_φ_pow_fst, hm])
    rwa [heq] at hr
lemma sr_reachable_of_cylStep {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  rcases eq_or_ne (τ.sface S p) (τ.sface S q) with he | he
  · rw [he]
  · apply SimpleGraph.Adj.reachable
    show τ.SAdj S _ _
    refine ⟨he, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨p, (S.cut.σ p.1, p.2), ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩,
        Or.inl rfl, Or.inl rfl⟩
    · exact ⟨p, p, ⟨rfl, Perm.SameCycle.refl _ _⟩, Or.inl rfl, Or.inr rfl⟩
lemma sr_reachable_of_cylReach {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih => exact ih.trans (sr_reachable_of_cylStep hst)
lemma sr_lstep (hS : S.IsSimple) (k : ℤ)
    (hsucc : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [sr_sIdx_succ k]
  generalize sIdx n k = i at hsucc ⊢
  have hface : τ.sface S (τ.cover.α (S.outC i, τ.sPos S k)) =
      τ.sface S (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)) := by
    refine Prod.ext ?_ ?_
    · show τ.cover.face _ = τ.cover.face _
      rw [sr_cover_face_eq_iff hG]
      refine ⟨?_, ?_⟩
      · show M.face (M.α (S.outC i)) = M.cornerFace (S.inC (i + 1))
        rw [← S.same_face, M.cornerFace_eq]
      · show (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i)) =
          τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1)))
        rw [hsucc, sr_segDisp_eq hG i]
        have := hG (M.α (S.outC i))
        rw [M.φ_apply, M.α_α', τ.ω_α] at this
        rw [this]
        abel
    · show S.cut.face (M.α (S.outC i)) = S.cut.face (M.σ (S.inC (i + 1)))
      rw [← VFCurve.cut_σ_outC hS (i + 1)]
      show S.cut.face (S.cut.α (S.outC i)) = S.cut.cornerFace (S.outC (i + 1))
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS i (i + 1)]
  refine (sr_cylReach_of_sface_eq hS hface).trans
    ((sr_cylReach_of_sameSV (p := (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)))
      (q := (S.outC (i + 1), τ.sPos S (k + 1))) ⟨rfl, ?_⟩).tail
      (Or.inr rfl))
  show S.cut.σ.SameCycle (M.σ (S.inC (i + 1))) (S.outC (i + 1))
  rw [← VFCurve.cut_σ_outC hS (i + 1)]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm
lemma sr_cylReach_lgap (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) (k : ℤ) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.trans (sr_lstep hS i (hsucc i))
  | pred i ih =>
    have := sr_lstep (τ := τ) hS (-(i : ℤ) - 1) (hsucc _)
    rw [sub_add_cancel] at this
    exact ih.trans (sr_cylReach_symm this)
lemma sr_cylReach_base_shift (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k))
    (hadd : τ.sPos S (0 + (n + 1)) = τ.sPos S 0 + τ.curveCls S) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
        (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) := by
  have h := sr_cylReach_lgap (τ := τ) hS hsucc (0 + (n + 1))
  rw [sr_sIdx_add, hadd] at h
  have e : ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
      (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) =
      τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0 + τ.curveCls S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
  rw [e]
  exact h
lemma sr_cylReach_zsmul_of {b : D × ℤ × ℤ} {w : ℤ × ℤ} (hb : τ.CylReach S b (b.1, b.2 + w))
    (k : ℤ) : τ.CylReach S b (b.1, b.2 + k • w) := by
  have hstep : ∀ x : ℤ × ℤ, τ.CylReach S (b.1, x) (b.1, x + w) := by
    intro x
    have := sr_cylReach_shift (τ := τ) (S := S) (x - b.2) hb
    have e1 : (b.1, b.2 + (x - b.2)) = (b.1, x) := by
      simp only [Prod.mk.injEq, true_and]; abel
    have e2 : ((b.1, b.2 + w).1, (b.1, b.2 + w).2 + (x - b.2)) = (b.1, x + w) := by
      simp only [Prod.mk.injEq, true_and]; abel
    rwa [e1, e2] at this
  induction k using Int.induction_on with
  | zero =>
    rewrite [zero_smul, add_zero]
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.trans ?_
    rw [add_smul, one_smul, ← add_assoc]
    exact hstep _
  | pred i ih =>
    rw [sub_smul, one_smul]
    refine ih.trans (sr_cylReach_symm ?_)
    have e : b.2 + (-(i : ℤ) • w - w) + w = b.2 + -(i : ℤ) • w := by
      rw [add_assoc, sub_add_cancel]
    have := hstep (b.2 + (-(i : ℤ) • w - w))
    rwa [e] at this
lemma sr_eq_smul_of_det {a Γ w : ℤ × ℤ} (ha : det a Γ = 1) (hw : det w Γ = 0) :
    w = det a w • Γ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  obtain ⟨w1, w2⟩ := w
  simp only [det] at ha hw ⊢
  refine Prod.ext ?_ ?_
  · show w1 = (a1 * w2 - a2 * w1) * g1
    linear_combination (-w1) * ha + a1 * hw
  · show w2 = (a1 * w2 - a2 * w1) * g2
    linear_combination (-w2) * ha + a2 * hw
end GNW.CMap.TorusCoords
end

-- === MOD 200: GNW.TorusStripReach ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)
public noncomputable def sBase : D × ℤ × ℤ := τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)
lemma sface_sBase : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
public def InStripD (p : D × ℤ × ℤ) : Prop := τ.CylReach S (τ.sBase S) p
variable {τ S}
lemma cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p :=
  sr_cylReach_symm h
lemma cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q :=
  sr_cylReach_of_sameSV h
lemma InStripD.cylReach {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (h : τ.CylReach S p q) :
    τ.InStripD S q :=
  Relation.ReflTransGen.trans hp h
lemma InStripD.α {p : D × ℤ × ℤ} (hp : τ.InStripD S p) : τ.InStripD S (τ.cover.α p) :=
  Relation.ReflTransGen.tail hp (Or.inr rfl)
lemma InStripD.inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) :
    τ.InStrip S (τ.sface S p) :=
  sr_reachable_of_cylReach hp
theorem inStrip_iff (hS : S.IsSimple) (X : τ.SFace S) :
    τ.InStrip S X ↔ ∃ p, τ.InStripD S p ∧ τ.sface S p = X := by
  constructor
  · intro hX
    have hX' : Relation.ReflTransGen (τ.stripGraph S).Adj (τ.lGap S 0) X :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).1 hX
    clear hX
    induction hX' with
    | refl => exact ⟨τ.sBase S, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨-, p', q', hpq', hX', hY'⟩ := hadj
      have hp' : τ.InStripD S p' := by
        rcases hX' with h | h
        · exact hp.cylReach (sr_cylReach_of_sface_eq hS h)
        · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS h)).α
          rwa [τ.cover.α_α] at h1
      have hq' := hp'.cylReach (cylReach_of_sameSV hpq')
      rcases hY' with h | h
      · exact ⟨q', hq', h.symm⟩
      · exact ⟨τ.cover.α q', hq'.α, h.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp.inStrip hS
theorem InStripD.shift (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) (k : ℤ) :
    τ.InStripD S (p.1, p.2 + k • τ.curveCls S) := by
  have h1 : τ.CylReach S (τ.sBase S) ((τ.sBase S).1, (τ.sBase S).2 + k • τ.curveCls S) :=
    sr_cylReach_zsmul_of (sr_cylReach_base_shift hS (τ.sPos_succ S) (τ.sPos_add S 0)) k
  exact Relation.ReflTransGen.trans h1 (sr_cylReach_shift _ hp)
theorem InStripD.eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (hq : τ.InStripD S q) (hpq : p.1 = q.1) :
    ∃ k : ℤ, q.2 = p.2 + k • τ.curveCls S := by
  have hr : τ.CylReach S p q := Relation.ReflTransGen.trans (cylReach_symm hp) hq
  have h0 : det (q.2 - p.2) (τ.curveCls S) = 0 := by
    exact cylReach_same_dart hτ hZ hS h₁ h₂ hdet hr hpq
  refine ⟨det a (q.2 - p.2), ?_⟩
  rw [← sr_eq_smul_of_det ha h0]
  abel
theorem inStrip_sface_eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {X Y : τ.SFace S} (hX : τ.InStrip S X) (hY : τ.InStrip S Y) (hXY : X.2 = Y.2)
    (hin : X.2 ≠ S.cut.cornerFace (S.inC 0)) (hout : X.2 ≠ S.cut.cornerFace (S.outC 0)) :
    ∃ k : ℤ, Y = τ.sshift S (k • τ.curveCls S) X := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨q, hq, rfl⟩ := (inStrip_iff hS Y).1 hY
  have hXY' : S.cut.face p.1 = S.cut.face q.1 := hXY
  have hnv : ∀ i, M.face p.1 ≠ S.face i := by
    intro i hi
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact hin h
    · exact hout h
  have hMf : M.face p.1 = M.face q.1 := (VFCurve.cut_face_eq_iff_of_not_mem hnv q.1).1 hXY'
  obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
  have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
    sr_cut_φ_of_not_mem fun i hi => hnv i (by
      rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
  have hr1 : ((τ.cover.φ ^ m) p).1 = q.1 := by rw [sr_cover_φ_pow_fst, hm]
  obtain ⟨k, hk⟩ := InStripD.eq_shift hτ hZ hS h₁ h₂ hdet ha (hp.cylReach hr) hq hr1
  refine ⟨k, ?_⟩
  have hq_eq : q = shift (k • τ.curveCls S) ((τ.cover.φ ^ m) p) := Prod.ext hr1.symm hk
  show (τ.cover.face q, S.cut.face q.1) =
    (τ.shiftFace (k • τ.curveCls S) (τ.cover.face p), S.cut.face p.1)
  rw [← hXY', hq_eq, ← shiftFace_face, sr_cover_face_pow]
end GNW.CMap.TorusCoords
end

-- === MOD 208: GNW.TorusSixDataAlg ===
section
open Equiv Function
namespace GNW
lemma sixa_det_smul_left (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma sixa_det_smul_right (t : ℤ) (x y : ℤ × ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma sixa_det_comm (x y : ℤ × ℤ) : det y x = - det x y := by
  unfold det; ring
lemma sixa_eq_smul_of_det {a w g : ℤ × ℤ} (h1 : det a g = 1) (h0 : det w g = 0) :
    w = det a w • g := by
  unfold det at h1 h0 ⊢
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination a.1 * h0 - w.1 * h1
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination a.2 * h0 - w.2 * h1
lemma sixa_eq_of_det {x y g : ℤ × ℤ} (hx : det x g = 1) (hy : det y g = 1) (hxy : det x y = 0) :
    x = y := by
  unfold det at hx hy hxy
  ext
  · linear_combination y.1 * hx - x.1 * hy - g.1 * hxy
  · linear_combination y.2 * hx - x.2 * hy - g.2 * hxy
namespace CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem sixa_cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hAa, Finset.sum_const, natCast_zsmul]
theorem sixa_cls_eq_of_famCycles (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) {C C' : Finset D}
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) : τ.cls C = τ.cls C' := by
  by_cases hne : C = C'
  · rw [hne]
  exact sixa_eq_of_det (hAc C hC) (hAc C' hC')
    (det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.1 (hA.mem_famCycles hC').1.1
      (hA.famCycles_vertex_disjoint hC hC' hne))
theorem sixa_exists_famCycles_cls (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} {n : ℕ} (hAk : (M.famCycles A).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) :
    ∃ a : ℤ × ℤ, (∀ C ∈ M.famCycles A, τ.cls C = a) ∧ det a g = 1 := by
  obtain ⟨C0, hC0⟩ : (M.famCycles A).Nonempty := by
    rw [← Finset.card_pos, hAk]; exact Nat.succ_pos n
  exact ⟨τ.cls C0, fun C hC => sixa_cls_eq_of_famCycles hτ hA hAc hC hC0, hAc C0 hC0⟩
theorem sixa_sum_sector_flow_of_tight (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d = 1 := by
  classical
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  exact (hflow i).trans (hone i)
end CMap.TorusCoords
end GNW
end

-- === MOD 209: GNW.TorusSixDataRGap ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma srg_cycle_vert (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1)
    {i : Fin (n + 1)} {d0 : D} (hd0A : d0 ∈ A) (hd0 : d0 ∈ S.sector i)
    {e : D} (he : e ∈ M.famCycle A d0) {j : Fin (n + 1)} (hej : M.vert e = S.vertex j) :
    e = d0 := by
  classical
  have hCmem : M.famCycle A d0 ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hCmem
  have hCbal : M.Balanced (M.famCycle A d0) := hCcyc.isFamily.balanced
  have hcross : S.crossing (M.famCycle A d0) = 1 := by
    rw [hτ.1 n S _ hCbal, hAa _ hCmem, ha]
  have hloc := tight_local hτ hA S htight
  have hflow : ∀ i', ∀ d ∈ S.sector i', M.flow (M.famCycle A d0) d =
      if d ∈ M.famCycle A d0 then 1 else 0 := by
    intro i' d hd
    have hα : M.α d ∉ M.famCycle A d0 := by
      intro hαC
      refine (hloc i').2.2 (M.α d) (hCA hαC) ?_ (by rw [M.α_α']; exact hd)
      rw [CMap.head, M.α_α']
      exact VFCurve.mem_sector_vert hd
    simp [CMap.flow, hα]
  have hnn : ∀ i', ∀ x ∈ S.sector i', 0 ≤ M.flow (M.famCycle A d0) x := by
    intro i' x hx
    rw [hflow i' x hx]
    split_ifs <;> norm_num
  have hfnn : ∀ i', 0 ≤ ∑ d ∈ S.sector i', M.flow (M.famCycle A d0) d := fun i' =>
    Finset.sum_nonneg (hnn i')
  have hfpos : ∀ i', ∀ d ∈ S.sector i', d ∈ M.famCycle A d0 →
      1 ≤ ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x := by
    intro i' d hd hdC
    have h1 := Finset.single_le_sum (f := M.flow (M.famCycle A d0)) (hnn i') hd
    rw [hflow i' d hd] at h1
    simpa [hdC] using h1
  have heA : e ∈ A := hCA he
  have hej' : e ∈ S.sector j := (hloc j).2.1 e heA hej
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hA.out_unique heA hd0A (hej.trans (VFCurve.mem_sector_vert hd0).symm))
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i' => ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x)
    (Finset.subset_univ ({i, j} : Finset (Fin (n + 1)))) (fun x _ _ => hfnn x)
  rw [Finset.sum_pair hij] at h2
  have h2' : (∑ x ∈ S.sector i, M.flow (M.famCycle A d0) x) +
      ∑ x ∈ S.sector j, M.flow (M.famCycle A d0) x ≤ S.crossing (M.famCycle A d0) := h2
  have h3 := hfpos i d0 hd0 (IsFamily.self_mem_famCycle hd0A)
  have h4 := hfpos j e hej' he
  omega
theorem srg_inStripD_rGap (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1) (k : ℤ) :
    τ.InStripD S (M.σ (S.outC (sIdx n k)), τ.sPos S k + a) := by
  classical
  have hloc := tight_local hτ hA S htight
  obtain ⟨d0, hd0A, hd0⟩ := (hloc (sIdx n k)).1
  have hL : τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) :=
    sr_cylReach_lgap hS (τ.sPos_succ S) k
  have hstart : τ.InStripD S (d0, τ.sPos S k) := by
    have h1 := hL.α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1
      ((VFCurve.cut_vert_eq_outC_iff hS _ d0).2 hd0).symm⟩)
  have hper : d0 ∈ periodicPts (M.famNext A) := by
    obtain ⟨N, hN, hperN⟩ := hA.famNext_exists_period
    exact ⟨N, hN, hperN d0 hd0A⟩
  have hLpos : 0 < minimalPeriod (M.famNext A) d0 := minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨L', hL'⟩ : ∃ L', minimalPeriod (M.famNext A) d0 = L' + 1 :=
    ⟨minimalPeriod (M.famNext A) d0 - 1, by omega⟩
  have hmemC : ∀ j, (M.famNext A)^[j] d0 ∈ M.famCycle A d0 := fun j =>
    IsFamily.mem_famCycle.2 ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hoff : ∀ j, 0 < j → j ≤ L' → ∀ i', M.vert ((M.famNext A)^[j] d0) ≠ S.vertex i' := by
    intro j hj0 hjL i' hv
    have h1 := srg_cycle_vert hτ hA htight hAa ha hd0A hd0 (hmemC j) hv
    have h2 : j = 0 := iterate_injOn_Iio_minimalPeriod (f := M.famNext A) (x := d0)
      (show j ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega)
      (show 0 ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega) h1
    omega
  have hwalk : ∀ j, j ≤ L' → τ.InStripD S (M.α ((M.famNext A)^[j] d0),
      τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := hstart.α
      simpa using h1
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hv := hoff (j + 1) (by omega) hj
      have hvj : M.vert (M.α ((M.famNext A)^[j] d0)) = M.vert ((M.famNext A)^[j + 1] d0) := by
        rw [Function.iterate_succ_apply']
        exact (hA.vert_famNext (hA.famNext_iterate_mem hd0A j)).symm
      have hsame : S.cut.vert (M.α ((M.famNext A)^[j] d0)) =
          S.cut.vert ((M.famNext A)^[j + 1] d0) :=
        (VFCurve.cut_vert_eq_iff_of_not (fun i' h => hv i' (hvj.symm.trans h)) _).2 hvj
      have h2 := (h1.cylReach (cylReach_of_sameSV (q := ((M.famNext A)^[j + 1] d0,
        τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)))
        ⟨rfl, (S.cut.vert_eq_iff _ _).1 hsame⟩)).α
      have e : (M.α ((M.famNext A)^[j + 1] d0),
          τ.sPos S k + ∑ t ∈ Finset.range (j + 1 + 1), τ.ω ((M.famNext A)^[t] d0)) =
          τ.cover.α ((M.famNext A)^[j + 1] d0,
            τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
        simp only [cover_α_apply]
        rw [Finset.sum_range_succ _ (j + 1), add_assoc]
      rw [e]
      exact h2
  have hCimage : M.famCycle A d0 =
      (Finset.range (minimalPeriod (M.famNext A) d0)).image (fun j => (M.famNext A)^[j] d0) := by
    ext x
    rw [IsFamily.mem_famCycle, Finset.mem_image]
    constructor
    · rintro ⟨_, m, rfl⟩
      exact ⟨m % _, Finset.mem_range.2 (Nat.mod_lt _ hLpos), iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hsumC : ∑ t ∈ Finset.range (L' + 1), τ.ω ((M.famNext A)^[t] d0) = a := by
    rw [← hAa (M.famCycle A d0) (IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩), ← hL']
    unfold cls
    rw [hCimage, Finset.sum_image]
    intro x hx y hy hxy
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy
  have hend := hwalk L' le_rfl
  rw [hsumC] at hend
  obtain ⟨e, he⟩ : ∃ e, e = (M.famNext A)^[L'] d0 := ⟨_, rfl⟩
  rw [← he] at hend
  have heA : e ∈ A := he ▸ hA.famNext_iterate_mem hd0A L'
  have hfe : M.famNext A e = d0 := by
    have h1 : (M.famNext A)^[L' + 1] d0 = d0 := by rw [← hL']; exact iterate_minimalPeriod
    rw [he]
    exact (Function.iterate_succ_apply' (M.famNext A) L' d0).symm.trans h1
  have hhead : M.head e = S.vertex (sIdx n k) := by
    rw [← hA.vert_famNext heA, hfe]
    exact VFCurve.mem_sector_vert hd0
  have hnot : M.α e ∉ S.sector (sIdx n k) := (hloc _).2.2 e heA hhead
  have hcut : S.cut.vert (M.α e) = S.cut.vert (M.σ (S.outC (sIdx n k))) := by
    rw [(VFCurve.cut_vert_eq_inC_iff hS _ (M.α e)).2 ⟨hhead, hnot⟩, ← VFCurve.cut_σ_inC hS]
    exact (S.cut.vert_σ _).symm
  exact hend.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1 hcut⟩)
end GNW.CMap.TorusCoords
end

-- === MOD 210: GNW.TorusSixData ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure SixData (τ : M.TorusCoords) where
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  hn : 1 ≤ n
  A : Finset D
  B : Finset D
  hA : M.IsFamily A
  hB : M.IsFamily B
  a : ℤ × ℤ
  b : ℤ × ℤ
  hAa : ∀ C ∈ M.famCycles A, τ.cls C = a
  hBb : ∀ C ∈ M.famCycles B, τ.cls C = b
  hAk : (M.famCycles A).card = n + 1
  hBk : (M.famCycles B).card = n + 1
  ha : det a (τ.curveCls S) = 1
  hb : det b (τ.curveCls S) = 1
  e : ℤ
  he : 1 ≤ e
  hab : a - b = e • τ.curveCls S
namespace SixData
variable {τ : M.TorusCoords}
theorem exists_of (hτ : τ.IsGood) {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAk : (M.famCycles A).card = n + 1) (hBk : (M.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ M.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) : Nonempty (SixData τ) := by
  obtain ⟨a, hAa, ha⟩ := sixa_exists_famCycles_cls hτ hA hAk hAc
  obtain ⟨b, hBb, hb⟩ := sixa_exists_famCycles_cls hτ hB hBk hBc
  have hclsA := sixa_cls_eq_card_smul (τ := τ) hA hAa
  have hclsB := sixa_cls_eq_card_smul (τ := τ) hB hBb
  rw [hAk] at hclsA
  rw [hBk] at hclsB
  have hab0 : det (a - b) (τ.curveCls S) = 0 := by
    simp only [det, Prod.fst_sub, Prod.snd_sub] at ha hb ⊢
    linear_combination ha - hb
  have hw := sixa_eq_smul_of_det ha hab0
  have he0 : det a (a - b) ≠ 0 := by
    intro h0
    apply hne
    have hab' : a = b := by
      rw [← sub_eq_zero, hw, h0, zero_smul]
    rw [hclsA, hclsB, hab']
  rcases lt_or_gt_of_ne he0 with hlt | hgt
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := B, B := A, hA := hB, hB := hA, a := b
      b := a, hAa := hBb, hBb := hAa, hAk := hBk, hBk := hAk, ha := hb, hb := ha
      e := -det a (a - b), he := by omega, hab := by rw [neg_smul, ← hw, neg_sub] }⟩
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := A, B := B, hA := hA, hB := hB, a := a
      b := b, hAa := hAa, hBb := hBb, hAk := hAk, hBk := hBk, ha := ha, hb := hb
      e := det a (a - b), he := by omega, hab := hw }⟩
variable (E : SixData τ)
theorem cls_A : τ.cls E.A = ((E.n + 1 : ℕ) : ℤ) • E.a := by
  rw [sixa_cls_eq_card_smul E.hA E.hAa, E.hAk]
theorem cls_B : τ.cls E.B = ((E.n + 1 : ℕ) : ℤ) • E.b := by
  rw [sixa_cls_eq_card_smul E.hB E.hBb, E.hBk]
theorem tight_A : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.A) (τ.curveCls E.S) := by
  rw [E.cls_A, sixa_det_smul_left, E.ha, mul_one]
theorem tight_B : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.B) (τ.curveCls E.S) := by
  rw [E.cls_B, sixa_det_smul_left, E.hb, mul_one]
theorem posCross_A (hτ : τ.IsGood) : PosCross E.S E.A :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hA E.S E.tight_A i
theorem posCross_B (hτ : τ.IsGood) : PosCross E.S E.B :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hB E.S E.tight_B i
theorem sixd_det_a_b : det E.a E.b = -E.e := by
  have hb' : E.b = E.a - E.e • τ.curveCls E.S := by rw [← E.hab, sub_sub_cancel]
  rw [hb', det_sub_right, det_self, sixa_det_smul_right, E.ha]
  ring
theorem det_cls_A_B : det (τ.cls E.A) (τ.cls E.B) ≠ 0 := by
  rw [E.cls_A, E.cls_B, sixa_det_smul_left, sixa_det_smul_right, E.sixd_det_a_b]
  have he := E.he
  have hN : (0 : ℤ) < ((E.n + 1 : ℕ) : ℤ) := by positivity
  exact mul_ne_zero hN.ne' (mul_ne_zero hN.ne' (by omega))
theorem det_a_a : det (τ.cls E.A) E.a = 0 := by
  rw [E.cls_A, sixa_det_smul_left, det_self, mul_zero]
theorem det_B_a : det (τ.cls E.B) E.a = ((E.n + 1 : ℕ) : ℤ) * E.e := by
  rw [E.cls_B, sixa_det_smul_left, sixa_det_comm, E.sixd_det_a_b, neg_neg]
theorem sixd_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross E.S C) (k : ℤ) : ψ (τ.lGap E.S k).1 = ψ (τ.lGap E.S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hC.lGap_succ E.hS hpos, ih]; ring
  | pred i ih =>
    have h1 := hC.lGap_succ E.hS hpos (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    linarith
theorem exists_heightA (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.A ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.A E.hA.balanced
  have hH : τ.IsHeight E.A h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_A hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_a_a]; ring
theorem exists_heightB (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.B ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.B E.hB.balanced
  have hH : τ.IsHeight E.B h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_B hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_B_a]; ring
theorem inStrip_rGap (hτ : τ.IsGood) (k : ℤ) : τ.InStrip E.S (τ.rGap E.S E.a k) :=
  InStripD.inStrip E.hS (srg_inStripD_rGap hτ E.hS E.hA E.tight_A E.hAa E.ha k)
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 211: GNW.TorusSixLevelBase ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma sl_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm
lemma sl_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm
lemma sl_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma sl_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]
lemma sl_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, cover_φ_apply, hG, ← ih]
    exact add_sub_add_right_eq_sub _ _ _
lemma sl_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sl_cover_φ_pow_fst m p).trans hm
    have a2 := (sl_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)
lemma sl_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sl_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)
lemma sl_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm
lemma sl_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel
lemma sl_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sl_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))
lemma sl_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']
lemma sl_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sl_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx
theorem sl_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sl_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sl_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sl_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, sl_cover_face_pow, h1])
          (by rw [sl_cover_φ_pow_fst, sl_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sl_cylReach_cover_φ_pow fun j _ =>
      sl_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, h1]) (by rw [sl_cover_φ_pow_fst, hm])
    rwa [heq] at hr
theorem inStripD_of_inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ}
    (h : τ.InStrip S (τ.sface S p)) : τ.InStripD S p := by
  obtain ⟨q, hq, hqe⟩ := (inStrip_iff hS _).1 h
  exact hq.cylReach (sl_cylReach_of_sface_eq hS hqe)
lemma sface_σ_inC (hS : S.IsSimple) (k : ℤ) :
    τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) = τ.lGap S k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold lGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.cornerFace (S.inC (i + 1)) = M.face (M.α (S.outC i))
      rw [← S.same_face, M.cornerFace_eq]
    · show τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1))) =
        (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.outC i))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.σ (S.inC (i + 1))) = S.cut.face (M.α (S.outC i))
    rw [← VFCurve.cut_σ_outC hS (i + 1)]
    show S.cut.cornerFace (S.outC (i + 1)) = S.cut.face (S.cut.α (S.outC i))
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS (i + 1) i]
lemma sface_α_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold rGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.face (M.α (S.inC (i + 1))) = M.face (M.σ (S.outC i))
      rw [S.face_α_inC, add_sub_cancel_right]
      rfl
    · show (τ.sPos S (k + 1) + T + τ.ω (S.inC (i + 1))) - G (M.α (S.inC (i + 1))) =
        (τ.sPos S k + T) - G (M.σ (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.inC (i + 1)))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.α (S.inC (i + 1))) = S.cut.face (M.σ (S.outC i))
    rw [← VFCurve.cut_cornerFace_inC_eq_face hS i]
    show S.cut.face (S.cut.α (S.inC (i + 1))) = S.cut.cornerFace (S.inC i)
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS (i + 1) i]
lemma inStripD_lGap (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  have step : ∀ k : ℤ, τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
    intro k
    have h1 : τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
        (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) :=
      sl_cylReach_of_sface_eq hS (sface_σ_inC hS k).symm
    have h2 : τ.CylReach S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))
        (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) := by
      apply cylReach_of_sameSV
      refine ⟨rfl, ?_⟩
      rw [← VFCurve.cut_σ_outC hS]
      exact ((Perm.SameCycle.refl _ _).apply_right).symm
    exact (h1.trans h2).tail (Or.inr rfl)
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.cylReach (step i)
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact ih.cylReach (cylReach_symm this)
lemma inStripD_outC (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (S.outC (sIdx n k), τ.sPos S k) := by
  have := (inStripD_lGap (τ := τ) hS k).α
  rwa [τ.cover.α_α] at this
namespace SixData
variable (E : SixData τ)
lemma N_two : (2 : ℤ) ≤ (E.n : ℤ) + 1 := by have := E.hn; omega
lemma inStripD_inC (hτ : τ.IsGood) (k : ℤ) :
    τ.InStripD E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) := by
  have h1 : τ.InStripD E.S (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) :=
    inStripD_of_inStrip E.hS (E.inStrip_rGap hτ k)
  refine h1.cylReach (cylReach_of_sameSV ⟨rfl, ?_⟩)
  rw [← VFCurve.cut_σ_inC E.hS]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm
public noncomputable abbrev ht : τ.SFace E.S → ℤ := τ.hR E.S E.a
lemma ht_lip (hτ : τ.IsGood) {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X)
    (h : (τ.stripGraph E.S).Adj X Y) : |E.ht X - E.ht Y| ≤ 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hf := fL_lip E.hS hψs hψL hX h
  have hg := gR_lip E.hS (E.inStrip_rGap hτ) hψs hψR hX h
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hf hg)
lemma ht_lGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.lGap E.S k) = k := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  obtain ⟨h1, h2⟩ := fL_lt_gR_lGap E.hS (E.inStrip_rGap hτ) hψs hψL hψR k
  show min _ _ = k
  rw [h1]
  exact min_eq_left (by omega)
lemma ht_rGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.rGap E.S E.a k) = k + 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  obtain ⟨χ, hχ, hχL, hχR⟩ := E.exists_heightB hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hχs := hχ.sLip (S := E.S) E.hB
  have hNe : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) * E.e := by
    have := E.he; have := E.N_two; push_cast; nlinarith
  obtain ⟨h1, h2⟩ := gR_lt_fL_rGap E.hS (E.inStrip_rGap hτ) hψs hψR hχs hχL
    (fun k => by rw [hχR k]; omega) k
  show min _ _ = k + 1
  rw [h1]
  exact min_eq_right (by omega)
lemma ht_sshift (hτ : τ.IsGood) {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    E.ht (τ.sshift E.S (τ.curveCls E.S) X) = E.ht X + ((E.n : ℤ) + 1) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  show min _ _ = min _ _ + _
  rw [fL_shift E.hS hψs hψL hX, gR_shift E.hS (E.inStrip_rGap hτ) hψs hψR E.ha hX,
    min_add_add_right]
lemma ht_shift_dart (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) = E.ht (τ.sface E.S p) + j * ((E.n : ℤ) + 1) := by
  have key : ∀ j : ℤ, E.ht (τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S)) =
      E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) + ((E.n : ℤ) + 1) := by
    intro j
    have hin : τ.InStrip E.S (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) :=
      (hp.shift E.hS j).inStrip E.hS
    have e : τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S) =
        τ.sshift E.S (τ.curveCls E.S) (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) := by
      rw [show p.2 + (j + 1) • τ.curveCls E.S = p.2 + j • τ.curveCls E.S + τ.curveCls E.S by
        rw [add_smul, one_smul, add_assoc]]
      rfl
    rw [e, E.ht_sshift hτ hin]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih]; ring
  | pred i ih =>
    have := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [this] at ih
    linarith
lemma ht_near (hτ : τ.IsGood) {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hpq : SameSV E.S p q)
    {X Y : τ.SFace E.S} (hX : τ.SAt E.S X p) (hY : τ.SAt E.S Y q) : |E.ht X - E.ht Y| ≤ 1 := by
  by_cases hXY : X = Y
  · rw [hXY, sub_self, abs_zero]; exact zero_le_one
  · have hXin : τ.InStrip E.S X := by
      rcases hX with rfl | rfl
      · exact hp.inStrip E.hS
      · exact hp.α.inStrip E.hS
    exact E.ht_lip hτ hXin ⟨hXY, p, q, hpq, hX, hY⟩
public noncomputable def Lay (r : ℤ) : Finset D := by
  classical
  exact Finset.univ.filter fun d => ∃ z : ℤ × ℤ, τ.InStripD E.S (d, z) ∧
    E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
    ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r
lemma ht_shift_dart_α (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (τ.cover.α (p.1, p.2 + j • τ.curveCls E.S))) =
      E.ht (τ.sface E.S (τ.cover.α p)) + j * ((E.n : ℤ) + 1) := by
  have e : τ.cover.α (p.1, p.2 + j • τ.curveCls E.S) =
      ((τ.cover.α p).1, (τ.cover.α p).2 + j • τ.curveCls E.S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    exact add_right_comm _ _ _
  rw [e]
  exact E.ht_shift_dart hτ hp.α j
lemma eq_shift_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z z' : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (hp' : τ.InStripD E.S (d, z')) :
    ∃ k : ℤ, z' = z + k • τ.curveCls E.S :=
  InStripD.eq_shift hτ hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hp hp' rfl
lemma mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    d ∈ E.Lay r ↔ E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r := by
  classical
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z', hp', h1, h2⟩
    obtain ⟨k, rfl⟩ := E.eq_shift_dart hτ hZ hp hp'
    have a1 := E.ht_shift_dart hτ hp k
    have a2 := E.ht_shift_dart_α hτ hp k
    simp only at a1 a2
    rw [a1, a2] at h1
    rw [a2] at h2
    refine ⟨by linarith, ?_⟩
    have h3 : ((E.n : ℤ) + 1) ∣ k * ((E.n : ℤ) + 1) := dvd_mul_left _ _
    have := dvd_sub h2 h3
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) + k * ((E.n : ℤ) + 1) - r -
      k * ((E.n : ℤ) + 1) = E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
  · rintro ⟨h1, h2⟩
    exact ⟨z, hp, h1, h2⟩
lemma α_mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.α d ∈ E.Lay r ↔ E.ht (τ.sface E.S (d, z)) = E.ht (τ.sface E.S (τ.cover.α (d, z))) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (d, z)) - r := by
  have hq : τ.InStripD E.S (M.α d, z + τ.ω d) := hp.α
  rw [E.mem_Lay_iff hτ hZ hq r]
  have e1 : τ.cover.α (M.α d, z + τ.ω d) = (d, z) := τ.cover.α_α (d, z)
  rw [e1]
  rfl
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 212: GNW.TorusSixLevelFlow ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma six_ediv_step {N : ℤ} (hN : 0 < N) (x y : ℤ) (hxy : x = y + 1) :
    x / N - y / N = if N ∣ x then 1 else 0 := by
  subst hxy
  have h1 := Int.emod_add_mul_ediv y N
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize y % N = s at h1 h2 h3
  generalize y / N = q at h1 h2 h3 ⊢
  subst h1
  by_cases hs : s + 1 = N
  · have e : (s + N * q + 1) / N = q + 1 ∧ (s + N * q + 1) % N = 0 :=
      (Int.ediv_emod_unique hN).2 ⟨by linear_combination -hs, le_refl _, hN⟩
    rw [if_pos (Int.dvd_iff_emod_eq_zero.2 e.2), e.1]
    ring
  · have e : (s + N * q + 1) / N = q ∧ (s + N * q + 1) % N = s + 1 :=
      (Int.ediv_emod_unique hN).2 ⟨by ring, by omega, by omega⟩
    rw [if_neg (by rw [Int.dvd_iff_emod_eq_zero, e.2]; omega), e.1]
    ring
lemma six_flow_arith {N : ℤ} (hN : 0 < N) {A B r : ℤ} (h : |B - A| ≤ 1) :
    ((if A = B + 1 ∧ N ∣ A - r then 1 else 0) - (if B = A + 1 ∧ N ∣ B - r then 1 else 0) : ℤ) =
      (A - r) / N - (B - r) / N := by
  rw [abs_le] at h
  rcases (by omega : A = B ∨ A = B + 1 ∨ B = A + 1) with e | e | e
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, e]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = if N ∣ A - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, six_ediv_step hN (A - r) (B - r) (by omega)]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = if N ∣ B - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    rw [i1, i2, ← six_ediv_step hN (B - r) (A - r) (by omega)]
    ring
lemma six_sIdx_eq_iff (n : ℕ) (x y : ℤ) : sIdx n x = sIdx n y ↔ ((n : ℤ) + 1) ∣ x - y := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
lemma six_sIdx_natCast (n : ℕ) (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  have h1 := sIdx_val n ((i : ℕ) : ℤ)
  have h2 : ((i : ℕ) : ℤ) % ((n : ℤ) + 1) = ((i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
  rw [h2] at h1
  exact_mod_cast h1
namespace SixData
variable (E : SixData τ)
public abbrev sv (k : ℤ) : M.Vertex := E.S.vertex (sIdx E.n k)
lemma sv_eq_iff (x y : ℤ) : E.sv x = E.sv y ↔ ((E.n : ℤ) + 1) ∣ x - y := by
  rw [← six_sIdx_eq_iff]
  exact E.hS.1.eq_iff
lemma sv_ne (r : ℤ) : E.sv r ≠ E.sv (r - 1) := by
  rw [Ne, sv_eq_iff, show r - (r - 1) = 1 by ring]
  intro h
  have := Int.le_of_dvd one_pos h
  have := E.N_two
  omega
lemma Lay_congr {r r' : ℤ} (h : ((E.n : ℤ) + 1) ∣ r - r') : E.Lay r = E.Lay r' := by
  classical
  ext d
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h1
    have := dvd_add h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r + (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' by ring] at this
  · intro h1
    have := dvd_sub h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' - (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
lemma sector_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k) → E.ht X = k - 1 ∨ E.ht X = k := by
  have h0 := inStripD_outC (τ := τ) E.hS k
  have hsv : SameSV E.S (E.S.outC (sIdx E.n k), τ.sPos E.S k) (d, τ.sPos E.S k) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_outC_iff E.hS _ d).2 hd).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have h1 := E.ht_near hτ hp hsv.symm hX (Or.inr rfl : τ.SAt E.S (τ.lGap E.S k) _)
  have hq : SameSV E.S (d, τ.sPos E.S k) (M.σ (E.S.inC (sIdx E.n k)), τ.sPos E.S k) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_outC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have e := sface_σ_inC (τ := τ) E.hS (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hq hX (Or.inl e.symm)
  rw [E.ht_lGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega
lemma R_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k + E.a) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k + E.a) → E.ht X = k ∨ E.ht X = k + 1 := by
  have h0 := E.inStripD_inC hτ k
  have hsv : SameSV E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) (d, τ.sPos E.S k + E.a) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_inC_iff E.hS _ d).2 ⟨hv, hd⟩).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k + E.a) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have hq : SameSV E.S (d, τ.sPos E.S k + E.a) (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_inC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have h1 := E.ht_near hτ hp hq hX (Or.inl rfl : τ.SAt E.S (τ.rGap E.S E.a k) _)
  have e := sface_α_inC (τ := τ) E.hS E.a (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hsv.symm hX (Or.inr e.symm)
  rw [E.ht_rGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega
lemma lift_of_mem {d : D} {r : ℤ} (hd : d ∈ E.Lay r) : ∃ z, τ.InStripD E.S (d, z) := by
  classical
  unfold Lay at hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨z, hz, -⟩ := hd
  exact ⟨z, hz⟩
lemma lift_of_mem_or {d : D} {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ z, τ.InStripD E.S (d, z) := by
  rcases hd with hd | hd
  · exact E.lift_of_mem hd
  · obtain ⟨z, hz⟩ := E.lift_of_mem hd
    have := hz.α
    simp only [cover_α_apply, CMap.α_α'] at this
    exact ⟨_, this⟩
lemma lay_pair (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ t, ((E.n : ℤ) + 1) ∣ t - r ∧
      ((E.ht (τ.sface E.S (τ.cover.α (d, z))) = t ∧ E.ht (τ.sface E.S (d, z)) = t - 1) ∨
        (E.ht (τ.sface E.S (τ.cover.α (d, z))) = t - 1 ∧ E.ht (τ.sface E.S (d, z)) = t)) := by
  rcases hd with hd | hd
  · obtain ⟨h1, h2⟩ := (E.mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inl ⟨rfl, by omega⟩⟩
  · obtain ⟨h1, h2⟩ := (E.α_mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inr ⟨by omega, rfl⟩⟩
theorem lay_level (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D}
    (h : E.S.cut.vert d = E.S.cut.vert d') {r r' : ℤ}
    (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') :
    ((E.n : ℤ) + 1) ∣ r - r' := by
  obtain ⟨z, hp⟩ := E.lift_of_mem_or hd
  have hsv : SameSV E.S (d, z) (d', z) := ⟨rfl, (CMap.vert_eq_iff _ _ _).1 h⟩
  have hp' : τ.InStripD E.S (d', z) := hp.cylReach (cylReach_of_sameSV hsv)
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp hd
  obtain ⟨t', ht1', ht2'⟩ := E.lay_pair hτ hZ hp' hd'
  have a1 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a2 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  have a3 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a4 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  rw [abs_le] at a1 a2 a3 a4
  have htt : t = t' := by omega
  subst htt
  have := dvd_sub ht1' ht1
  rwa [show t - r' - (t - r) = r - r' by ring] at this
theorem lay_sector (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - k := by
  obtain ⟨hp, hX⟩ := E.sector_lift hτ hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k := by omega
  subst htk
  exact dvd_sub_comm.1 ht1
theorem lay_R (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - (k + 1) := by
  obtain ⟨hp, hX⟩ := E.R_lift hτ hv hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k + 1 := by omega
  subst htk
  exact dvd_sub_comm.1 ht1
theorem α_not_mem_Lay (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {r r' : ℤ}
    (hd : d ∈ E.Lay r) : M.α d ∉ E.Lay r' := by
  intro h'
  obtain ⟨z, hp⟩ := E.lift_of_mem hd
  have h1 := ((E.mem_Lay_iff hτ hZ hp r).1 hd).1
  have h2 := ((E.α_mem_Lay_iff hτ hZ hp r').1 h').1
  omega
lemma flow_Lay_eq (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.flow (E.Lay r) d = (E.ht (τ.sface E.S (τ.cover.α (d, z))) - r) / ((E.n : ℤ) + 1) -
      (E.ht (τ.sface E.S (d, z)) - r) / ((E.n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have hn := E.ht_near hτ hp ⟨rfl, Perm.SameCycle.refl _ _⟩
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
  unfold CMap.flow
  simp only [E.mem_Lay_iff hτ hZ hp r, E.α_mem_Lay_iff hτ hZ hp r]
  exact six_flow_arith hN hn
lemma vert_cut_σ (d : D) : M.vert (E.S.cut.σ d) = M.vert d :=
  VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_σ d)
lemma sface_cover_α (d : D) (z : ℤ × ℤ) :
    τ.sface E.S (τ.cover.α (d, z)) = (τ.cover.face (M.σ d, z), E.S.cut.face (E.S.cut.σ d)) := by
  refine Prod.ext ?_ ?_
  · show τ.cover.face (τ.cover.α (d, z)) = τ.cover.face (M.σ d, z)
    rw [← τ.cover.face_φ (τ.cover.α (d, z)), CMap.φ_apply, τ.cover.α_α']
    rfl
  · show E.S.cut.face (M.α d) = E.S.cut.face (E.S.cut.σ d)
    rw [← E.S.cut.face_φ (M.α d), CMap.φ_apply, VFCurve.cut_α, M.α_α']
lemma sum_tele (v : M.Vertex) (z : D → ℤ × ℤ)
    (hzσ : ∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) (G : τ.SFace E.S → ℤ) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (d, z d))) =
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (E.S.cut.σ d, z d))) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  symm
  refine Finset.sum_equiv E.S.cut.σ (fun d => ?_) (fun d hd => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E.vert_cut_σ]
  · rw [hzσ d (Finset.mem_filter.1 hd).2]
theorem flow_Lay_sum (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (r : ℤ) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
      (if v = E.sv r then 1 else 0) - (if v = E.sv (r - 1) then 1 else 0) := by
  classical
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have tele : ∀ z : D → ℤ × ℤ, (∀ d, M.vert d = v → τ.InStripD E.S (d, z d)) →
      (∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) →
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
          ((E.ht (τ.sface E.S (τ.cover.α (d, z d))) - r) / ((E.n : ℤ) + 1) -
            (E.ht (τ.sface E.S (E.S.cut.σ d, z d)) - r) / ((E.n : ℤ) + 1)) := by
    intro z hz hzσ
    rw [Finset.sum_congr rfl (fun d hd =>
      E.flow_Lay_eq hτ hZ (hz d (Finset.mem_filter.1 hd).2) r)]
    exact E.sum_tele v z hzσ (fun X => (E.ht X - r) / ((E.n : ℤ) + 1))
  have hzero : ∀ c (w : ℤ × ℤ), E.S.cut.σ c = M.σ c →
      τ.sface E.S (τ.cover.α (c, w)) = τ.sface E.S (E.S.cut.σ c, w) := by
    intro c w h
    rw [E.sface_cover_α]
    show _ = (τ.cover.face (E.S.cut.σ c, w), E.S.cut.face (E.S.cut.σ c))
    rw [h]
  by_cases hv : ∃ i, v = E.S.vertex i
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, sIdx E.n k = i := ⟨_, six_sIdx_natCast E.n i⟩
    set i := sIdx E.n k with hi
    let z : D → ℤ × ℤ := fun d => if d ∈ E.S.sector i then τ.sPos E.S k else τ.sPos E.S k + E.a
    have hz : ∀ d, M.vert d = E.S.vertex i → τ.InStripD E.S (d, z d) := by
      intro d hd
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, if_pos hs]
        exact (E.sector_lift hτ hs).1
      · simp only [z, if_neg hs]
        exact (E.R_lift hτ hd hs).1
    have hzσ : ∀ d, M.vert d = E.S.vertex i → z (E.S.cut.σ d) = z d := by
      intro d _
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, if_pos hs, if_pos (VFCurve.cut_σ_mem_sector E.hS hs)]
      · have hs' : E.S.cut.σ d ∉ E.S.sector i := by
          intro h
          apply hs
          rw [← VFCurve.cut_vert_eq_outC_iff E.hS] at h ⊢
          rw [← h, E.S.cut.vert_σ]
        simp only [z, if_neg hs, if_neg hs']
    have hσc : ∀ c, M.vert c = E.S.vertex i → c ≠ E.S.outC i → c ≠ E.S.inC i →
        E.S.cut.σ c = M.σ c := by
      intro c hc h1 h2
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => ?_, fun h => ?_⟩)
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_inC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h2 h
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_outC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h1 h
    rw [tele z hz hzσ, Finset.sum_eq_add (E.S.outC i) (E.S.inC i) (E.S.ne i).symm ?_ ?_ ?_]
    · have zo : z (E.S.outC i) = τ.sPos E.S k := if_pos (VFCurve.outC_mem_sector i)
      have zi : z (E.S.inC i) = τ.sPos E.S k + E.a := if_neg (VFCurve.inC_not_mem_sector i)
      rw [zo, zi, VFCurve.cut_σ_outC E.hS, VFCurve.cut_σ_inC E.hS]
      have e1 : τ.sface E.S (τ.cover.α (E.S.outC i, τ.sPos E.S k)) = τ.lGap E.S k := rfl
      have e2 : τ.sface E.S (M.σ (E.S.inC i), τ.sPos E.S k) = τ.lGap E.S (k - 1) := by
        have := sface_σ_inC (τ := τ) E.hS (k - 1)
        rwa [sub_add_cancel] at this
      have e3 : τ.sface E.S (τ.cover.α (E.S.inC i, τ.sPos E.S k + E.a)) =
          τ.rGap E.S E.a (k - 1) := by
        have := sface_α_inC (τ := τ) E.hS E.a (k - 1)
        rwa [sub_add_cancel] at this
      have e4 : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S k + E.a) = τ.rGap E.S E.a k := rfl
      rw [e1, e2, e3, e4, E.ht_lGap hτ, E.ht_lGap hτ, E.ht_rGap hτ, E.ht_rGap hτ, sub_add_cancel]
      have c1 : (k - r) / ((E.n : ℤ) + 1) - (k - 1 - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv r then 1 else 0 := by
        rw [six_ediv_step hN (k - r) (k - 1 - r) (by ring)]
        exact if_congr (E.sv_eq_iff k r).symm rfl rfl
      have c2 : (k + 1 - r) / ((E.n : ℤ) + 1) - (k - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv (r - 1) then 1 else 0 := by
        rw [six_ediv_step hN (k + 1 - r) (k - r) (by ring)]
        refine if_congr ?_ rfl rfl
        rw [E.sv_eq_iff, show k - (r - 1) = k + 1 - r by ring]
      rw [← c1, ← c2]
      ring
    · intro c hc hne
      have hcv := (Finset.mem_filter.1 hc).2
      rw [hzero c (z c) (hσc c hcv hne.1 hne.2), sub_self]
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_outC E.S i⟩)).elim
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_inC E.S i⟩)).elim
  · push_neg at hv
    rw [if_neg (hv _), if_neg (hv _), sub_self]
    have hσc : ∀ c, M.vert c = v → E.S.cut.σ c = M.σ c := by
      intro c hc
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => hv j ?_, fun h => hv j ?_⟩)
      · rw [← hc, h]; rfl
      · rw [← hc, h]; exact VFCurve.vert_outC E.S j
    by_cases hex : ∃ d0 z0, M.vert d0 = v ∧ τ.InStripD E.S (d0, z0)
    · obtain ⟨d0, z0, hd0, hp0⟩ := hex
      have hz : ∀ d, M.vert d = v → τ.InStripD E.S (d, z0) := by
        intro d hd
        have hc : E.S.cut.vert d0 = E.S.cut.vert d :=
          (VFCurve.cut_vert_eq_iff_of_not (fun i h => hv i (hd0.symm.trans h)) d).2
            (hd0.trans hd.symm)
        exact hp0.cylReach (cylReach_of_sameSV ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hc⟩)
      rw [tele (fun _ => z0) hz (fun _ _ => rfl)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hzero d z0 (hσc d (Finset.mem_filter.1 hd).2), sub_self]
    · push_neg at hex
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdv := (Finset.mem_filter.1 hd).2
      have h1 : d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem h
        exact hex d z hdv hz
      have h2 : M.α d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem_or (Or.inr h)
        exact hex d z hdv hz
      simp [CMap.flow, h1, h2]
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 213: GNW.TorusSixLevelPath ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public structure IsDPath (L : Finset D) (x y : M.Vertex) (m : ℕ) (e : ℕ → D) : Prop where
  pos : 0 < m
  mem : ∀ t < m, e t ∈ L
  start : M.vert (e 0) = x
  chain : ∀ t, t + 1 < m → M.head (e t) = M.vert (e (t + 1))
  stop : M.head (e (m - 1)) = y
  inj : ∀ s < m, ∀ t < m, M.vert (e s) = M.vert (e t) → s = t
  ne_y : ∀ t < m, M.vert (e t) ≠ y
variable {M}
private lemma dpath_trunc {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
    (h : M.IsDPath L x y m e) {s : ℕ} (hs0 : 0 < s) (hs : s < m) :
    M.IsDPath L x (M.vert (e s)) s e where
  pos := hs0
  mem t ht := h.mem t (ht.trans hs)
  start := h.start
  chain t ht := h.chain t (ht.trans hs)
  stop := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simpa using h.chain s' hs
  inj a ha b hb hab := h.inj a (ha.trans hs) b (hb.trans hs) hab
  ne_y t ht heq := by
    have := h.inj t (ht.trans hs) s hs heq
    omega
private lemma dpath_snoc {L : Finset D} {x : M.Vertex} {m : ℕ} {e : ℕ → D} {d : D}
    (h : M.IsDPath L x (M.vert d) m e) (hd : d ∈ L) (hwv : M.head d ≠ M.vert d)
    (hw : ∀ t < m, M.vert (e t) ≠ M.head d) :
    M.IsDPath L x (M.head d) (m + 1) (fun t => if t < m then e t else d) where
  pos := Nat.succ_pos m
  mem t ht := by
    show (if t < m then e t else d) ∈ L
    split_ifs with h1
    · exact h.mem t h1
    · exact hd
  start := by
    show M.vert (if 0 < m then e 0 else d) = x
    rw [if_pos h.pos]; exact h.start
  chain t ht := by
    show M.head (if t < m then e t else d) = M.vert (if t + 1 < m then e (t + 1) else d)
    have htm : t < m := by omega
    rw [if_pos htm]
    by_cases h1 : t + 1 < m
    · rw [if_pos h1]; exact h.chain t h1
    · rw [if_neg h1]
      have h2 := h.stop
      rwa [show m - 1 = t by omega] at h2
  stop := by
    show M.head (if m + 1 - 1 < m then e (m + 1 - 1) else d) = M.head d
    rw [if_neg (by omega)]
  inj a ha b hb hab := by
    change M.vert (if a < m then e a else d) = M.vert (if b < m then e b else d) at hab
    by_cases h1 : a < m <;> by_cases h2 : b < m
    · rw [if_pos h1, if_pos h2] at hab; exact h.inj a h1 b h2 hab
    · rw [if_pos h1, if_neg h2] at hab; exact absurd hab (h.ne_y a h1)
    · rw [if_neg h1, if_pos h2] at hab; exact absurd hab.symm (h.ne_y b h2)
    · omega
  ne_y t ht := by
    show M.vert (if t < m then e t else d) ≠ M.head d
    split_ifs with h1
    · exact hw t h1
    · exact fun h' => hwv h'.symm
private lemma dpath_of_reach {L : Finset D} {x w : M.Vertex} (hw : M.FReach L x w) :
    w = x ∨ ∃ m e, M.IsDPath L x w m e := by
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hwx : M.head d = x
    · exact Or.inl hwx
    right
    rcases ih with hvx | ⟨m, e, hp⟩
    · exact ⟨1, fun _ => d,
        { pos := Nat.one_pos
          mem := fun _ _ => hd
          start := hvx
          chain := fun t ht => absurd ht (by omega)
          stop := rfl
          inj := fun s hs t ht _ => by omega
          ne_y := fun t _ heq => hwx (heq.symm.trans hvx) }⟩
    · by_cases hwv : M.head d = M.vert d
      · exact ⟨m, e, by rw [hwv]; exact hp⟩
      by_cases hex : ∃ s < m, M.vert (e s) = M.head d
      · obtain ⟨s, hs, hse⟩ := hex
        have hs0 : 0 < s := by
          rcases Nat.eq_zero_or_pos s with rfl | h0
          · exact absurd (hse.symm.trans hp.start) hwx
          · exact h0
        exact ⟨s, e, by rw [← hse]; exact dpath_trunc hp hs0 hs⟩
      · push_neg at hex
        exact ⟨m + 1, _, dpath_snoc hp hd hwv hex⟩
theorem exists_dpath {L : Finset D} {x y : M.Vertex} (hxy : x ≠ y)
    (hflow : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d =
      (if v = x then 1 else 0) - (if v = y then 1 else 0)) :
    ∃ m e, M.IsDPath L x y m e := by
  classical
  have hreach : M.FReach L x y := by
    by_contra hy
    have hxP : M.FReach L x x := Relation.ReflTransGen.refl
    have key : ∀ v, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        (if v = x then 1 else 0) := by
      intro v
      rw [hflow v]
      by_cases hvx : v = x
      · subst hvx; simp [hxP, hxy]
      · by_cases hvy : v = y
        · subst hvy; simp [hy, hvx]
        · simp [hvx, hvy]
    have hS : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) = 1 := by
      rw [Finset.sum_congr rfl (fun v _ => key v)]; simp
    have hS' : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) := by
      rw [← Finset.sum_fiberwise Finset.univ M.vert
        (fun d => if M.FReach L x (M.vert d) then M.flow L d else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_pos hv]
      · symm; refine Finset.sum_eq_zero fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_neg hv]
    have hle : ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) ≤ 0 := by
      have e1 : ∀ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) =
          (if d ∈ L ∧ M.FReach L x (M.vert d) then (1 : ℤ) else 0) -
          (if M.α d ∈ L ∧ M.FReach L x (M.head (M.α d)) then 1 else 0) := by
        intro d
        have hh : M.head (M.α d) = M.vert d := by simp [CMap.head]
        rw [hh]
        by_cases h1 : d ∈ L <;> by_cases h2 : M.α d ∈ L <;>
          by_cases h3 : M.FReach L x (M.vert d) <;> simp [CMap.flow, h1, h2, h3]
      rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_sub_distrib,
        Equiv.sum_comp M.α (fun d => if d ∈ L ∧ M.FReach L x (M.head d) then (1 : ℤ) else 0),
        sub_nonpos]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases h1 : d ∈ L ∧ M.FReach L x (M.vert d)
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2.tail ⟨d, h1.1, rfl, rfl⟩⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    rw [hS'] at hS
    linarith
  rcases dpath_of_reach hreach with h | h
  · exact absurd h.symm hxy
  · exact h
namespace IsDPath
variable {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
lemma head_eq (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) :
    M.head (e t) = if t + 1 < m then M.vert (e (t + 1)) else y := by
  split_ifs with h1
  · exact h.chain t h1
  · have : t = m - 1 := by omega
    rw [this]; exact h.stop
lemma e_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m) (hst : e s = e t) :
    s = t :=
  h.inj s hs t ht (by rw [hst])
lemma head_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m)
    (hst : M.head (e s) = M.head (e t)) : s = t := by
  rw [h.head_eq hs, h.head_eq ht] at hst
  by_cases h1 : s + 1 < m <;> by_cases h2 : t + 1 < m
  · rw [if_pos h1, if_pos h2] at hst
    have := h.inj _ h1 _ h2 hst
    omega
  · rw [if_pos h1, if_neg h2] at hst; exact absurd hst (h.ne_y _ h1)
  · rw [if_neg h1, if_pos h2] at hst; exact absurd hst.symm (h.ne_y _ h2)
  · omega
lemma head_ne_x (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) ≠ x := by
  intro hx
  rw [h.head_eq ht] at hx
  split_ifs at hx with h1
  · have := h.inj _ h1 0 h.pos (hx.trans h.start.symm)
    omega
  · exact h.ne_y 0 h.pos (h.start.trans hx.symm)
lemma vert_eq_x_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.vert (e t) = x ↔ t = 0 := by
  constructor
  · intro hx; exact h.inj t ht 0 h.pos (hx.trans h.start.symm)
  · rintro rfl; exact h.start
lemma head_eq_y_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) = y ↔ t + 1 = m := by
  rw [h.head_eq ht]
  split_ifs with h1
  · exact ⟨fun hy => absurd hy (h.ne_y _ h1), fun h2 => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
end IsDPath
end GNW.CMap
end

-- === MOD 214: GNW.TorusSixLevelQ ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma sl_eq_of_dvd {a b N : ℤ} (h : N ∣ a - b) (ha0 : 0 ≤ a) (ha : a < N) (hb0 : 0 ≤ b)
    (hb : b < N) : a = b := by
  obtain ⟨c, hc⟩ := h
  have h1 : c < 1 := by
    by_contra h'
    push_neg at h'
    nlinarith
  have h2 : -1 < c := by
    by_contra h'
    push_neg at h'
    nlinarith
  have : c = 0 := by omega
  subst this
  linarith
lemma sl_not_dvd_one {N : ℤ} (hN : 2 ≤ N) : ¬ N ∣ 1 := fun h => by
  have := Int.le_of_dvd one_pos h
  omega
lemma sl_sIdx_eq_iff {n : ℕ} {k l : ℤ} : sIdx n k = sIdx n l ↔ ((n : ℤ) + 1) ∣ k - l := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val]
  constructor
  · intro h
    exact (Int.ModEq.dvd (show l ≡ k [ZMOD ((n : ℤ) + 1)] from h.symm))
  · intro h
    exact (Int.modEq_iff_dvd.2 h).symm
lemma sl_sIdx_fin {n : ℕ} (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)
namespace SixData
variable (E : SixData τ)
public def idx (k : ℤ) : ℕ := (k % ((E.n : ℤ) + 1)).toNat
lemma idx_cast (k : ℤ) : ((E.idx k : ℕ) : ℤ) = k % ((E.n : ℤ) + 1) := by
  unfold idx
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
lemma idx_lt (k : ℤ) : E.idx k < E.n + 1 := by
  have h1 := E.idx_cast k
  have h2 : k % ((E.n : ℤ) + 1) < (E.n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
  omega
lemma dvd_sub_idx (k : ℤ) : ((E.n : ℤ) + 1) ∣ k - (E.idx k : ℤ) := by
  rw [E.idx_cast]
  have := Int.emod_add_mul_ediv k ((E.n : ℤ) + 1)
  exact ⟨k / ((E.n : ℤ) + 1), by linarith⟩
lemma idx_of_lt {i : ℕ} (hi : i < E.n + 1) : E.idx (i : ℤ) = i := by
  have h1 := E.idx_cast (i : ℤ)
  have h2 : (i : ℤ) % ((E.n : ℤ) + 1) = i := Int.emod_eq_of_lt (by omega) (by omega)
  omega
lemma idx_congr {k l : ℤ} (h : ((E.n : ℤ) + 1) ∣ k - l) : E.idx k = E.idx l := by
  have h1 := E.idx_cast k
  have h2 := E.idx_cast l
  have h3 : k % ((E.n : ℤ) + 1) = l % ((E.n : ℤ) + 1) := (Int.modEq_iff_dvd.2 h).symm
  omega
lemma eq_of_dvd_lt {i j : ℕ} (hi : i < E.n + 1) (hj : j < E.n + 1)
    (h : ((E.n : ℤ) + 1) ∣ (i : ℤ) - j) : i = j := by
  have := sl_eq_of_dvd h (by omega) (by omega) (by omega) (by omega)
  omega
lemma sv_eq_iff_dvd {k l : ℤ} : E.sv k = E.sv l ↔ ((E.n : ℤ) + 1) ∣ k - l := by
  constructor
  · intro h
    exact sl_sIdx_eq_iff.1 (E.hS.1 h)
  · intro h
    show E.S.vertex _ = E.S.vertex _
    rw [sl_sIdx_eq_iff.2 h]
lemma q_vertex_eq_sv (i : Fin (E.n + 1)) : E.S.vertex i = E.sv ((i : ℕ) : ℤ) := by
  show E.S.vertex i = E.S.vertex (sIdx E.n _)
  rw [sl_sIdx_fin]
section Path
variable {E} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {m : ℤ → ℕ} {e : ℤ → ℕ → D}
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he
lemma path_vert_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.vert (e r t) = E.sv k) :
    t = 0 ∧ ((E.n : ℤ) + 1) ∣ r - k := by
  have hmem := (he r).mem t ht
  by_cases hsec : e r t ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inl hmem)
    refine ⟨((he r).vert_eq_x_iff ht).1 (hk.trans ((E.sv_eq_iff_dvd).2 ?_)), hd⟩
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk hsec (Or.inl hmem)
    exfalso
    apply (he r).ne_y t ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    have : k - (r - 1) = -(r - (k + 1)) := by ring
    rw [this]; exact (dvd_neg).2 hd
lemma path_head_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.head (e r t) = E.sv k) :
    t + 1 = m r ∧ ((E.n : ℤ) + 1) ∣ r - 1 - k := by
  have hmem : M.α (M.α (e r t)) ∈ E.Lay r := by rw [M.α_α']; exact (he r).mem t ht
  have hk' : M.vert (M.α (e r t)) = E.sv k := hk
  by_cases hsec : M.α (e r t) ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
    exfalso
    apply (he r).head_ne_x ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk' hsec (Or.inr hmem)
    have hy : M.head (e r t) = E.sv (r - 1) := by
      rw [hk]
      apply (E.sv_eq_iff_dvd).2
      have : k - (r - 1) = -(r - (k + 1)) := by ring
      rw [this]; exact (dvd_neg).2 hd
    refine ⟨((he r).head_eq_y_iff ht).1 hy, ?_⟩
    have : r - 1 - k = r - (k + 1) := by ring
    rw [this]; exact hd
lemma path_zero_sector (r : ℤ) : e r 0 ∈ E.S.sector (sIdx E.n r) := by
  by_contra hsec
  have hd := E.lay_R hτ hZ (he r).start hsec (Or.inl ((he r).mem 0 (he r).pos))
  apply sl_not_dvd_one E.N_two
  have : r - (r + 1) = -1 := by ring
  rw [this] at hd
  exact (dvd_neg).1 hd
lemma path_last_not_sector (r : ℤ) :
    M.α (e r (m r - 1)) ∉ E.S.sector (sIdx E.n (r - 1)) := by
  intro hsec
  have hmem : M.α (M.α (e r (m r - 1))) ∈ E.Lay r := by
    rw [M.α_α']; exact (he r).mem _ (by have := (he r).pos; omega)
  have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
  apply sl_not_dvd_one E.N_two
  have : r - (r - 1) = 1 := by ring
  rwa [this] at hd
end Path
lemma level_nonS (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D} (hv : M.vert d = M.vert d')
    (hnS : ∀ k : ℤ, M.vert d ≠ E.sv k) {r r' : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r)
    (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') : ((E.n : ℤ) + 1) ∣ r - r' := by
  refine E.lay_level hτ hZ ?_ hd hd'
  refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun i => ?_) d').2 hv
  rw [E.q_vertex_eq_sv]
  exact hnS _
variable (m : ℤ → ℕ) (e : ℤ → ℕ → D)
public def Qset : Finset D := (Finset.range (E.n + 1)).biUnion fun i => (Finset.range (m i)).image (e i)
variable {E m e}
lemma mem_Qset {d : D} : d ∈ E.Qset m e ↔ ∃ i < E.n + 1, ∃ t < m i, e i t = d := by
  unfold Qset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
section Q
variable (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he
lemma isFamily_Q : M.IsFamily (E.Qset m e) := by
  refine DigraphAux.isFamily_of ?_ ?_ ?_ ?_
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.vert (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_vert_S hτ hZ he ht hk
        have h2 := path_vert_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - k - ((i' : ℤ) - k) = i - i' by ring] at this
      · push_neg at hS
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ hv hS (Or.inl ((he i).mem t ht))
          (Or.inl ((he i').mem t' ht')))
    subst hii
    rw [(he i).inj t ht t' ht' hv]
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.head (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_head_S hτ hZ he ht hk
        have h2 := path_head_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - 1 - k - ((i' : ℤ) - 1 - k) = i - i' by ring] at this
      · push_neg at hS
        have hm1 : M.α (M.α (e i t)) ∈ E.Lay i := by rw [M.α_α']; exact (he i).mem t ht
        have hm2 : M.α (M.α (e i' t')) ∈ E.Lay i' := by rw [M.α_α']; exact (he i').mem t' ht'
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ (d := M.α (e i t)) (d' := M.α (e i' t'))
          hv hS (Or.inr hm1) (Or.inr hm2))
    subst hii
    rw [(he i).head_inj ht ht' hv]
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have hj := E.idx_lt ((i : ℤ) + 1)
        have hmj := (he (E.idx ((i : ℤ) + 1))).pos
        refine ⟨e (E.idx ((i : ℤ) + 1)) (m (E.idx ((i : ℤ) + 1)) - 1),
          mem_Qset.2 ⟨_, hj, _, by omega, rfl⟩, ?_⟩
        rw [(he _).stop, (he i).start]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) + 1)
        rw [show ((E.idx ((i : ℤ) + 1) : ℕ) : ℤ) - 1 - (i : ℤ) =
          -(((i : ℤ) + 1) - (E.idx ((i : ℤ) + 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
      · refine ⟨e i (t - 1), mem_Qset.2 ⟨i, hi, t - 1, by omega, rfl⟩, ?_⟩
        have := (he i).chain (t - 1) (by omega)
        rw [this, Nat.sub_add_cancel htp]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      by_cases hlast : t + 1 < m i
      · exact ⟨e i (t + 1), mem_Qset.2 ⟨i, hi, t + 1, hlast, rfl⟩, ((he i).chain t hlast).symm⟩
      · have hj := E.idx_lt ((i : ℤ) - 1)
        refine ⟨e (E.idx ((i : ℤ) - 1)) 0, mem_Qset.2 ⟨_, hj, 0, (he _).pos, rfl⟩, ?_⟩
        rw [(he _).start, show t = m i - 1 by omega, (he i).stop]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) - 1)
        rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
          -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
  · intro d hd hαd
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', h'⟩ := mem_Qset.1 hαd
    have hm : M.α (e i t) ∈ E.Lay i' := h' ▸ (he i').mem t' ht'
    exact E.α_not_mem_Lay hτ hZ ((he i).mem t ht) hm
lemma famNext_Q_succ {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t + 1 < m i) :
    M.famNext (E.Qset m e) (e i t) = e i (t + 1) :=
  (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩)
    (mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩) ((he i).chain t ht).symm
lemma famNext_Q_last {i : ℕ} (hi : i < E.n + 1) :
    M.famNext (E.Qset m e) (e i (m i - 1)) = e (E.idx ((i : ℤ) - 1)) 0 := by
  have hmi := (he i).pos
  refine (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, m i - 1, by omega, rfl⟩)
    (mem_Qset.2 ⟨_, E.idx_lt _, 0, (he _).pos, rfl⟩) ?_
  rw [(he _).start, (he i).stop]
  apply E.sv_eq_iff_dvd.2
  have := E.dvd_sub_idx ((i : ℤ) - 1)
  rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
    -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
  exact (dvd_neg).2 this
lemma famNext_Q_iter {i : ℕ} (hi : i < E.n + 1) {t : ℕ} :
    ∀ s : ℕ, t + s < m i → (M.famNext (E.Qset m e))^[s] (e i t) = e i (t + s) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega), famNext_Q_succ hτ hZ he hi (by omega)]
    rfl
lemma reach_Q_last {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t < m i) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i t) = e (E.idx ((i : ℤ) - 1)) 0 := by
  refine ⟨(m i - 1 - t) + 1, ?_⟩
  rw [Function.iterate_succ_apply', famNext_Q_iter hτ hZ he hi _ (by omega),
    show t + (m i - 1 - t) = m i - 1 by omega, famNext_Q_last hτ hZ he hi]
lemma reach_Q_start {i : ℕ} (hi : i < E.n + 1) :
    ∀ s : ℕ, ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i 0) = e (E.idx ((i : ℤ) - s)) 0 := by
  intro s
  induction s with
  | zero => exact ⟨0, by simp [E.idx_of_lt hi]⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := reach_Q_last hτ hZ he (E.idx_lt ((i : ℤ) - s)) (t := 0) (he _).pos
    have heq : E.idx (((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1) = E.idx ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      apply E.idx_congr
      have := E.dvd_sub_idx ((i : ℤ) - s)
      rw [show ((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1 - ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        -(((i : ℤ) - s) - (E.idx ((i : ℤ) - s) : ℤ)) by push_cast; ring]
      exact (dvd_neg).2 this
    refine ⟨k' + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hk', heq]
lemma reach_Q {d d' : D} (hd : d ∈ E.Qset m e) (hd' : d' ∈ E.Qset m e) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] d = d' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
  obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
  obtain ⟨k1, hk1⟩ := reach_Q_last hτ hZ he hi ht
  set j := E.idx ((i : ℤ) - 1) with hj
  have hjl := E.idx_lt ((i : ℤ) - 1)
  set s := E.idx ((j : ℤ) - i') with hs
  obtain ⟨k2, hk2⟩ := reach_Q_start hτ hZ he hjl s
  have hjs : E.idx ((j : ℤ) - s) = i' := by
    rw [← E.idx_of_lt hi']
    apply E.idx_congr
    have := E.dvd_sub_idx ((j : ℤ) - i')
    rw [show (j : ℤ) - (s : ℤ) - (i' : ℤ) = ((j : ℤ) - i') - (E.idx ((j : ℤ) - i') : ℤ) by
      rw [hs]; ring]
    exact this
  rw [hjs] at hk2
  refine ⟨t' + k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2,
    famNext_Q_iter hτ hZ he hi' t' (by omega), zero_add]
theorem famCycles_Q : M.famCycles (E.Qset m e) = {E.Qset m e} := by
  have hne : (E.Qset m e).Nonempty := ⟨e 0 0, mem_Qset.2 ⟨0, by omega, 0, (he 0).pos, rfl⟩⟩
  have hcyc : ∀ d ∈ E.Qset m e, M.famCycle (E.Qset m e) d = E.Qset m e := by
    intro d hd
    ext d'
    rw [IsFamily.mem_famCycle]
    exact ⟨fun h => h.1, fun h => ⟨h, reach_Q hτ hZ he hd h⟩⟩
  unfold famCycles
  rw [Finset.image_congr (g := fun _ => E.Qset m e) (fun d hd => hcyc d hd)]
  exact Finset.image_const hne _
lemma Q_sector_unique {i : ℕ} (hi : i < E.n + 1) {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n i)) (hdQ : d ∈ E.Qset m e) : d = e i 0 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_Qset.1 hdQ
  have hv : M.vert (e j t) = E.sv i := VFCurve.mem_sector_vert hd
  obtain ⟨rfl, hdv⟩ := path_vert_S hτ hZ he ht hv
  have : j = i := E.eq_of_dvd_lt hj hi hdv
  rw [this]
lemma Q_sector_noα {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    M.α d ∉ E.Qset m e := by
  intro hdQ
  obtain ⟨j, hj, t, ht, h'⟩ := mem_Qset.1 hdQ
  have hv : M.head (e j t) = E.sv k := by
    rw [h']; show M.vert (M.α (M.α d)) = _; rw [M.α_α']; exact VFCurve.mem_sector_vert hd
  have h1 := (path_head_S hτ hZ he ht hv).2
  have hm : M.α d ∈ E.Lay j := h' ▸ (he j).mem t ht
  have h2 := E.lay_sector hτ hZ hd (Or.inr hm)
  apply sl_not_dvd_one E.N_two
  have := dvd_sub h2 h1
  rwa [show (j : ℤ) - k - ((j : ℤ) - 1 - k) = 1 by ring] at this
theorem posCross_Q : PosCross E.S (E.Qset m e) := by
  intro i
  have hi : (i : ℕ) < E.n + 1 := i.isLt
  have hsi : sIdx E.n ((i : ℕ) : ℤ) = i := sl_sIdx_fin i
  have h0 : e ((i : ℕ) : ℤ) 0 ∈ E.S.sector i := by
    have := path_zero_sector hτ hZ he ((i : ℕ) : ℤ)
    rwa [hsi] at this
  have h0Q : e ((i : ℕ) : ℤ) 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he _).pos, rfl⟩
  rw [Finset.sum_eq_single (e ((i : ℕ) : ℤ) 0)]
  · have hα : M.α (e ((i : ℕ) : ℤ) 0) ∉ E.Qset m e :=
      Q_sector_noα hτ hZ he (k := ((i : ℕ) : ℤ)) (by rw [hsi]; exact h0)
    simp [CMap.flow, h0Q, hα]
  · intro d hd hne
    have hd' : d ∈ E.S.sector (sIdx E.n ((i : ℕ) : ℤ)) := by rw [hsi]; exact hd
    have h1 : d ∉ E.Qset m e := fun h => hne (Q_sector_unique hτ hZ he hi hd' h)
    have h2 : M.α d ∉ E.Qset m e := Q_sector_noα hτ hZ he hd'
    simp [CMap.flow, h1, h2]
  · intro h; exact absurd h0 h
end Q
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 215: GNW.TorusSixLevelLift ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma IsHeight.face_σ' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ψ (τ.cover.face (M.σ y, z)) = ψ (τ.cover.face (y, z)) + M.flow C y := by
  have := h.rot (M.σ.symm y, z)
  simp only [CMap.cornerFace, cover_σ_apply, Equiv.apply_symm_apply] at this
  exact this
lemma IsHeight.face_α' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ)
    (p : D × ℤ × ℤ) : ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [τ.cover.face_α_eq_face_σ, cover_σ_apply]
  exact h.face_σ' p.1 p.2
lemma IsHeight.face_σ_pow {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ∀ j : ℕ, ψ (τ.cover.face ((M.σ ^ j) y, z)) =
      ψ (τ.cover.face (y, z)) + ∑ l ∈ Finset.range j, M.flow C ((M.σ ^ l) y)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', Perm.mul_apply, h.face_σ', h.face_σ_pow y z j, Finset.sum_range_succ]
    ring
namespace SixData
variable (E : SixData τ)
public noncomputable def lpos (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) : ℤ × ℤ :=
  τ.sPos E.S r + ∑ s ∈ Finset.range t, τ.ω (e r s)
variable {E}
lemma lpos_zero (e : ℤ → ℕ → D) (r : ℤ) : E.lpos e r 0 = τ.sPos E.S r := by
  simp [lpos]
lemma lpos_succ (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    E.lpos e r (t + 1) = E.lpos e r t + τ.ω (e r t) := by
  simp only [lpos, Finset.sum_range_succ, add_assoc]
lemma α_lift (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    τ.cover.α (e r t, E.lpos e r t) = (M.α (e r t), E.lpos e r (t + 1)) := by
  rw [lpos_succ]
  rfl
section Lift
variable {m : ℤ → ℕ} {e : ℤ → ℕ → D} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
  {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight (E.Qset m e) ψ) (hψL : ∀ k, ψ (τ.lGap E.S k).1 = k)
include hτ hZ he hψ hψL
theorem lift_spec {i : ℕ} (hi : i < E.n + 1) : ∀ t < m i,
    τ.InStripD E.S (e i t, E.lpos e i t) ∧
    E.ht (τ.sface E.S (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    E.ht (τ.sface E.S (τ.cover.α (e i t, E.lpos e i t))) = i ∧
    ψ (τ.cover.face (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    ψ (τ.cover.face (τ.cover.α (e i t, E.lpos e i t))) = i := by
  have hQf := isFamily_Q hτ hZ he
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : e i 0 ∈ E.S.sector (sIdx E.n i) := path_zero_sector hτ hZ he i
    have h0Q : e i 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he i).pos, rfl⟩
    rw [lpos_zero]
    obtain ⟨hD, hfaces⟩ := E.sector_lift hτ h0
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD i).1 ((he i).mem 0 (he i).pos)
    have hb := hfaces _ (Or.inl rfl)
    have ha := hfaces _ (Or.inr rfl)
    have hbefore : ψ (τ.cover.face (e i 0, τ.sPos E.S i)) = (i : ℤ) - 1 := by
      have hmem := h0
      unfold VFCurve.sector at hmem
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range] at hj
      rw [← hje, pow_succ, Perm.mul_apply, hψ.face_σ_pow]
      have hsum : ∑ l ∈ Finset.range j, M.flow (E.Qset m e)
          ((M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i)))) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finset.mem_range] at hl
        have e1 : (M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i))) =
            (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) := by
          rw [pow_succ, Perm.mul_apply]
        rw [e1]
        have hsec : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∈ E.S.sector (sIdx E.n i) :=
          VFCurve.pow_mem_sector (by omega) (by omega)
        have hne : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ≠ e i 0 := by
          rw [← hje]
          intro hc
          have := (E.S.sector_injOn (sIdx E.n i)) (by simp; omega) (by simp; omega) hc
          omega
        have hn1 : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∉ E.Qset m e :=
          fun hq => hne (Q_sector_unique hτ hZ he hi hsec hq)
        have hn2 := Q_sector_noα hτ hZ he hsec
        simp [CMap.flow, hn1, hn2]
      rw [hsum, add_zero]
      have e2 := sface_σ_inC (τ := τ) E.hS ((i : ℤ) - 1)
      rw [sub_add_cancel] at e2
      have e3 := congrArg Prod.fst e2
      change τ.cover.face (M.σ (E.S.inC (sIdx E.n i)), τ.sPos E.S i) = (τ.lGap E.S ((i : ℤ) - 1)).1
        at e3
      rw [e3, hψL]
    have hflow : M.flow (E.Qset m e) (e i 0) = 1 := by
      have hn2 : M.α (e i 0) ∉ E.Qset m e := hQf.α_not_mem _ h0Q
      simp [CMap.flow, h0Q, hn2]
    refine ⟨hD, by omega, by omega, hbefore, ?_⟩
    rw [hψ.face_α', hbefore, hflow]
    ring
  | succ t ih =>
    intro ht
    obtain ⟨hD, hb, ha, hψb, hψa⟩ := ih (by omega)
    have hQt : e i t ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩
    have hQt1 : e i (t + 1) ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩
    have hv : M.vert (e i (t + 1)) = M.head (e i t) := ((he i).chain t ht).symm
    have hnS : ∀ k : ℤ, M.vert (e i (t + 1)) ≠ E.sv k := by
      intro k hk
      have := (path_vert_S hτ hZ he ht hk).1
      omega
    have hcut : E.S.cut.vert (M.α (e i t)) = E.S.cut.vert (e i (t + 1)) := by
      refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun j => ?_) _).2 hv.symm
      rw [E.q_vertex_eq_sv]
      intro hc
      exact hnS _ (hv.trans hc)
    rw [α_lift] at ha hψa
    have hDα : τ.InStripD E.S (M.α (e i t), E.lpos e i (t + 1)) := by
      have := hD.α
      rwa [α_lift] at this
    have hSV : SameSV E.S (M.α (e i t), E.lpos e i (t + 1)) (e i (t + 1), E.lpos e i (t + 1)) :=
      ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hcut⟩
    have hD1 : τ.InStripD E.S (e i (t + 1), E.lpos e i (t + 1)) :=
      hDα.cylReach (cylReach_of_sameSV hSV)
    have hαα : τ.sface E.S (τ.cover.α (M.α (e i t), E.lpos e i (t + 1))) =
        τ.sface E.S (e i t, E.lpos e i t) := by
      rw [← α_lift, τ.cover.α_α]
    have hX1 : ∀ Y, τ.SAt E.S Y (e i (t + 1), E.lpos e i (t + 1)) → E.ht Y = (i : ℤ) - 1 ∨ E.ht Y = i := by
      intro Y hY
      have h1 := E.ht_near hτ hDα hSV (Or.inl rfl) hY
      have h2 := E.ht_near hτ hDα hSV (Or.inr rfl) hY
      rw [ha] at h1
      rw [hαα, hb] at h2
      rw [abs_le] at h1 h2
      omega
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD1 i).1 ((he i).mem (t + 1) ht)
    have hb1 := hX1 _ (Or.inl rfl)
    have ha1 := hX1 _ (Or.inr rfl)
    set y₀ := M.α (e i t) with hy₀
    set y₁ := e i (t + 1) with hy₁
    set z := E.lpos e i (t + 1) with hz
    have hy₀Q : y₀ ∉ E.Qset m e := hQf.α_not_mem _ hQt
    have hsc : M.σ.SameCycle y₀ y₁ := (M.vert_eq_iff _ _).1 hv.symm
    have hex : ∃ j : ℕ, (M.σ ^ j) y₀ = y₁ := hsc.exists_nat_pow_eq
    classical
    set j := Nat.find hex with hjdef
    have hj : (M.σ ^ j) y₀ = y₁ := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at hj
      exact hy₀Q (hj ▸ hQt1)
    have hzero : ∀ l < j - 1, M.flow (E.Qset m e) ((M.σ ^ l) (M.σ y₀)) = 0 := by
      intro l hl
      have e1 : (M.σ ^ l) (M.σ y₀) = (M.σ ^ (l + 1)) y₀ := by rw [pow_succ, Perm.mul_apply]
      rw [e1]
      set x := (M.σ ^ (l + 1)) y₀ with hx
      have hx1 : x ≠ y₁ := Nat.find_min hex (by omega)
      have hx0 : x ≠ y₀ := by
        intro hc
        apply Nat.find_min hex (m := j - (l + 1)) (by omega)
        have : (M.σ ^ j) y₀ = (M.σ ^ (j - (l + 1))) ((M.σ ^ (l + 1)) y₀) := by
          rw [← Perm.mul_apply (M.σ ^ (j - (l + 1))) (M.σ ^ (l + 1)) y₀, ← pow_add,
            Nat.sub_add_cancel (by omega)]
        rw [← hx, hc] at this
        rw [← this, hj]
      have hxv : M.vert x = M.vert y₀ := by
        rw [hx]
        exact M.vert_σ_pow (l + 1) y₀
      have hn1 : x ∉ E.Qset m e := fun hq =>
        hx1 (hQf.out_unique hq hQt1 (hxv.trans hv.symm))
      have hn2 : M.α x ∉ E.Qset m e := by
        intro hq
        have : M.α x = e i t := hQf.in_unique hq hQt (by
          show M.vert (M.α (M.α x)) = M.vert (M.α (e i t))
          rw [M.α_α']; exact hxv)
        apply hx0
        rw [hy₀, ← this, M.α_α']
      simp [CMap.flow, hn1, hn2]
    have hψ1 : ψ (τ.cover.face (y₁, z)) = (i : ℤ) - 1 := by
      have e1 : y₁ = (M.σ ^ (j - 1)) (M.σ y₀) := by
        rw [← hj, ← Perm.mul_apply (M.σ ^ (j - 1)) M.σ y₀, ← pow_succ,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      rw [e1, hψ.face_σ_pow, Finset.sum_eq_zero (fun l hl => hzero l (Finset.mem_range.1 hl)),
        add_zero, hψ.face_σ']
      have hfl : M.flow (E.Qset m e) y₀ = -1 := by
        have : M.α y₀ ∈ E.Qset m e := by rw [hy₀, M.α_α']; exact hQt
        simp [CMap.flow, hy₀Q, this]
      rw [hfl, hψa]
      ring
    have hfl1 : M.flow (E.Qset m e) y₁ = 1 := by
      have : M.α y₁ ∉ E.Qset m e := hQf.α_not_mem _ hQt1
      simp [CMap.flow, hQt1, this]
    refine ⟨hD1, by omega, by omega, hψ1, ?_⟩
    rw [hψ.face_α', hψ1, hfl1]
    ring
theorem lift_end {i : ℕ} (hi : i < E.n + 1) :
    E.lpos e i (m i) = τ.sPos E.S ((i : ℤ) - 1) + E.a := by
  have hm := (he i).pos
  obtain ⟨hD, -, ha, -, -⟩ := lift_spec hτ hZ he hψ hψL hi (m i - 1) (by omega)
  rw [α_lift, Nat.sub_add_cancel hm] at ha
  have hDα : τ.InStripD E.S (M.α (e i (m i - 1)), E.lpos e i (m i)) := by
    have := hD.α
    rwa [α_lift, Nat.sub_add_cancel hm] at this
  have hv : M.vert (M.α (e i (m i - 1))) = E.sv ((i : ℤ) - 1) := (he i).stop
  have hns := path_last_not_sector hτ hZ he (i : ℤ)
  obtain ⟨hR, hRf⟩ := E.R_lift hτ hv hns
  obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hR hDα
  have hsh := E.ht_shift_dart hτ hR k
  simp only at hsh
  rw [← hk, ha] at hsh
  have hb := hRf _ (Or.inl rfl)
  have hN := E.N_two
  have hk0 : k = 0 := by
    rcases hb with hb | hb <;> rw [hb] at hsh
    · have h1 : k * ((E.n : ℤ) + 1) = 1 := by linarith
      have : k ≥ 1 ∨ k ≤ 0 := by omega
      rcases this with h | h <;> nlinarith
    · have h1 : k * ((E.n : ℤ) + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · omega
  rw [hk, hk0, zero_smul, add_zero]
theorem cls_Q : τ.cls (E.Qset m e) = ((E.n : ℤ) + 1) • E.a - τ.curveCls E.S := by
  have hdisj : ((Finset.range (E.n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i : ℕ => (Finset.range (m i)).image (e i)) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hdi hdj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hdi
    obtain ⟨t', ht', h'⟩ := Finset.mem_image.1 hdj
    rw [Finset.mem_range] at ht ht'
    have hm1 := (he i).mem t ht
    have hm2 : e i t ∈ E.Lay j := h' ▸ (he j).mem t' ht'
    have := E.lay_level hτ hZ rfl (Or.inl hm1) (Or.inl hm2)
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hij (E.eq_of_dvd_lt hi hj this)
  have hpath : ∀ i ∈ Finset.range (E.n + 1),
      ∑ d ∈ (Finset.range (m i)).image (e i), τ.ω d =
        τ.sPos E.S ((i : ℤ) - 1) + E.a - τ.sPos E.S i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_image (fun s hs t ht hst => (he i).e_inj (Finset.mem_range.1 hs)
      (Finset.mem_range.1 ht) hst)]
    have := lift_end hτ hZ he hψ hψL hi
    unfold lpos at this
    rw [← this]
    abel
  unfold cls Qset
  rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl hpath, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have htel : ∑ i ∈ Finset.range (E.n + 1), (τ.sPos E.S ((i : ℤ) - 1) - τ.sPos E.S i) =
      - τ.curveCls E.S := by
    have := Finset.sum_range_sub' (fun i : ℕ => τ.sPos E.S ((i : ℤ) - 1)) (E.n + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have h2 := τ.sPos_add E.S (-1)
    rw [show (-1 : ℤ) + ((E.n : ℤ) + 1) = E.n by ring] at h2
    rw [h2, show ((0 : ℕ) : ℤ) - 1 = -1 by simp]
    abel
  rw [Finset.sum_const, Finset.card_range, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib, htel]
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  push_cast
  abel
end Lift
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 216: GNW.TorusSixLevel ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma det_smul_right' (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  unfold det
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma det_Na_sub_a {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) a = 1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination h
lemma det_Na_sub_Γ {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) Γ = N := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination N * h
namespace SixData
variable (E : SixData τ)
theorem exists_levelCycle (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus) :
    ∃ (Q : Finset D) (hQ : τ.cover.Face → ℤ),
      M.IsFamily Q ∧ M.famCycles Q = {Q} ∧ PosCross E.S Q ∧ τ.IsHeight Q hQ ∧
      (∀ k, hQ (τ.lGap E.S k).1 = k) ∧ (∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1) ∧
      ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
        τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1 := by
  choose m e he using fun r : ℤ => exists_dpath (E.sv_ne r) (E.flow_Lay_sum hτ hZ r)
  have hQf := isFamily_Q hτ hZ he
  have hpos := posCross_Q hτ hZ he
  obtain ⟨ψ, hψ, hψL⟩ : ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight (E.Qset m e) ψ ∧
      ∀ k, ψ (τ.lGap E.S k).1 = k := by
    obtain ⟨ψ₀, hrot, hshift⟩ := exists_height hτ (E.Qset m e) hQf.balanced
    have hψ₀ : τ.IsHeight (E.Qset m e) ψ₀ := ⟨hrot, hshift⟩
    refine ⟨fun F => ψ₀ F + -ψ₀ (τ.lGap E.S 0).1, hψ₀.add_const _, ?_⟩
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := hψ₀.lGap_succ E.hS hpos i
      simp only at ih ⊢
      rw [this]
      linarith
    | pred i ih =>
      have := hψ₀.lGap_succ E.hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      simp only at ih ⊢
      linarith
  have hcls := cls_Q hτ hZ he hψ hψL
  have hdetA : det (τ.cls (E.Qset m e)) E.a = 1 := by
    rw [hcls]; exact det_Na_sub_a E.ha
  have hdetΓ : det (τ.cls (E.Qset m e)) (τ.curveCls E.S) = (E.n : ℤ) + 1 := by
    rw [hcls]; exact det_Na_sub_Γ E.ha
  refine ⟨E.Qset m e, ψ, hQf, famCycles_Q hτ hZ he, hpos, hψ, hψL, ?_, ?_⟩
  · intro k
    rw [hψ.rGap, hψL, hdetA]
  · intro p hpQ hpin
    obtain ⟨i, hi, t, ht, hpe⟩ := mem_Qset.1 hpQ
    have hpD : τ.InStripD E.S p := inStripD_of_inStrip E.hS hpin
    obtain ⟨hL, h1, h2, h3, h4⟩ := lift_spec hτ hZ he hψ hψL hi t ht
    have hpD' : τ.InStripD E.S (e i t, p.2) := by rw [hpe]; exact hpD
    obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hL hpD'
    have hp : p = (e i t, E.lpos e i t + k • τ.curveCls E.S) := Prod.ext hpe.symm hk
    have hshF : ∀ q : D × ℤ × ℤ, ψ (τ.cover.face (q.1, q.2 + k • τ.curveCls E.S)) =
        ψ (τ.cover.face q) + k * ((E.n : ℤ) + 1) := by
      intro q
      have e1 : τ.cover.face (q.1, q.2 + k • τ.curveCls E.S) =
          τ.shiftFace (k • τ.curveCls E.S) (τ.cover.face q) := by
        rw [shiftFace_face]; rfl
      rw [e1, hψ.shift, det_smul_right', hdetΓ]
    subst hp
    constructor
    · show E.ht _ = ψ (τ.cover.face _)
      rw [E.ht_shift_dart hτ hL k, hshF (e i t, E.lpos e i t), h1, h3]
    · show E.ht _ = ψ (τ.cover.face _)
      have e2 : τ.cover.α (e i t, E.lpos e i t + k • τ.curveCls E.S) =
          ((τ.cover.α (e i t, E.lpos e i t)).1,
            (τ.cover.α (e i t, E.lpos e i t)).2 + k • τ.curveCls E.S) := by
        simp only [cover_α_apply, Prod.mk.injEq, true_and]
        exact add_right_comm _ _ _
      rw [E.ht_shift_dart_α hτ hL k, e2, hshF, h2, h4]
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 217: GNW.TorusSixArcBase ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S) (Q : Finset D)
public def QUp (k : Fin (CA.m + 1)) : Prop :=
  (∃ o ∈ Q, o ∈ CA.sector k) ∧ ∀ e ∈ Q, M.α e ∉ CA.sector k
public def QDown (k : Fin (CA.m + 1)) : Prop :=
  (∀ o ∈ Q, o ∉ CA.sector k) ∧ ∃ e ∈ Q, M.α e ∈ CA.sector k
end CylArc
namespace TorusCoords
variable {τ : M.TorusCoords}
section Vertex
variable (τ S) in
public def AtV (X : τ.SFace S) (u : D × ℤ × ℤ) : Prop := ∃ r, SameSV S u r ∧ τ.SAt S X r
variable (τ S) in
public def scf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (S.cut.σ q.1, q.2)
variable (τ S) in
public def ccf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (τ.cover.α q)
lemma sameSV_refl (p : D × ℤ × ℤ) : SameSV S p p := ⟨rfl, Perm.SameCycle.refl _ _⟩
lemma SameSV.trans {p q r : D × ℤ × ℤ} (h1 : SameSV S p q) (h2 : SameSV S q r) : SameSV S p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
lemma SameSV.cut_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : S.cut.vert p.1 = S.cut.vert q.1 :=
  (S.cut.vert_eq_iff _ _).2 h.2
lemma SameSV.vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq h.cut_vert
lemma sameSV_cut_σ (p : D × ℤ × ℤ) : SameSV S p (S.cut.σ p.1, p.2) :=
  ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩
lemma sameSV_of_cut_vert {p q : D × ℤ × ℤ} (h2 : p.2 = q.2) (h : S.cut.vert p.1 = S.cut.vert q.1) :
    SameSV S p q :=
  ⟨h2, (S.cut.vert_eq_iff _ _).1 h⟩
lemma AtV.congr {X : τ.SFace S} {u v : D × ℤ × ℤ} (h : SameSV S u v) (hX : τ.AtV S X u) :
    τ.AtV S X v := by
  obtain ⟨r, hr, hX⟩ := hX
  exact ⟨r, h.symm.trans hr, hX⟩
lemma atV_sface (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) p := ⟨p, sameSV_refl p, Or.inl rfl⟩
lemma atV_ccf (q : D × ℤ × ℤ) : τ.AtV S (τ.ccf S q) q := ⟨q, sameSV_refl q, Or.inr rfl⟩
lemma atV_scf (q : D × ℤ × ℤ) : τ.AtV S (τ.scf S q) q :=
  ⟨(S.cut.σ q.1, q.2), sameSV_cut_σ q, Or.inl rfl⟩
lemma atV_sface_α (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) (τ.cover.α p) :=
  ⟨τ.cover.α p, sameSV_refl _, Or.inr (by rw [τ.cover.α_α])⟩
lemma scf_snd (q : D × ℤ × ℤ) : (τ.scf S q).2 = S.cut.cornerFace q.1 := rfl
lemma ccf_snd (q : D × ℤ × ℤ) : (τ.ccf S q).2 = S.cut.cornerFace q.1 := by
  show S.cut.face (M.α q.1) = _
  rw [S.cut.cornerFace_eq]
  rfl
lemma ccf_fst (q : D × ℤ × ℤ) : (τ.ccf S q).1 = τ.cover.cornerFace q :=
  (τ.cover.cornerFace_eq q).symm
lemma scf_fst (q : D × ℤ × ℤ) : (τ.scf S q).1 = τ.cover.face (S.cut.σ q.1, q.2) := rfl
lemma scf_eq_ccf {q : D × ℤ × ℤ} (hq : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i) :
    τ.scf S q = τ.ccf S q := by
  refine Prod.ext ?_ ((scf_snd q).trans (ccf_snd q).symm)
  rw [scf_fst, ccf_fst, VFCurve.cut_σ_of_ne hq]
  rfl
lemma AtV.cases {X : τ.SFace S} {u : D × ℤ × ℤ} (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ (X = τ.scf S q ∨ X = τ.ccf S q) := by
  obtain ⟨r, hr, hX | hX⟩ := h
  · refine ⟨(S.cut.σ.symm r.1, r.2), hr.trans ⟨rfl, ⟨-1, by rw [zpow_neg_one]; rfl⟩⟩, Or.inl ?_⟩
    · rw [hX]
      show _ = τ.sface S (S.cut.σ (S.cut.σ.symm r.1), r.2)
      rw [Equiv.apply_symm_apply]
  · exact ⟨r, hr, Or.inr hX⟩
lemma AtV.adj {X Y : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.AtV S X u) (hY : τ.AtV S Y u)
    (hne : X ≠ Y) : (τ.stripGraph S).Adj X Y := by
  obtain ⟨r, hr, hX⟩ := hX
  obtain ⟨r', hr', hY⟩ := hY
  exact ⟨hne, r, r', hr.symm.trans hr', hX, hY⟩
lemma exists_atV_of_adj {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    ∃ u, τ.AtV S X u ∧ τ.AtV S Y u := by
  obtain ⟨-, p, q, hpq, hX, hY⟩ := h
  exact ⟨p, ⟨p, sameSV_refl p, hX⟩, ⟨q, hpq, hY⟩⟩
lemma AtV.inStripD (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.InStrip S X)
    (h : τ.AtV S X u) : τ.InStripD S u := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨r, hr, hX | hX⟩ := h
  · exact (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).cylReach
      (cylReach_of_sameSV hr.symm)
  · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV hr.symm)
lemma AtV.inStrip (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hu : τ.InStripD S u)
    (h : τ.AtV S X u) : τ.InStrip S X := by
  obtain ⟨r, hr, rfl | rfl⟩ := h
  · exact (hu.cylReach (cylReach_of_sameSV hr)).inStrip hS
  · exact (hu.cylReach (cylReach_of_sameSV hr)).α.inStrip hS
lemma AtV.translate {X : τ.SFace S} {u : D × ℤ × ℤ} (w : ℤ × ℤ) (h : τ.AtV S X u) :
    τ.AtV S (τ.sshift S w X) (u.1, u.2 + w) := by
  obtain ⟨r, hr, hX⟩ := h
  refine ⟨(r.1, r.2 + w), ⟨by rw [hr.1], hr.2⟩, ?_⟩
  rcases hX with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    show _ = τ.sface S (τ.cover.α (TorusCoords.shift w r))
    rw [strip_cover_α_shift]
    rfl
lemma shiftFace_add (w w' : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace w (τ.shiftFace w' F) = τ.shiftFace (w' + w) F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w' + w = p.2 + (w' + w)
  abel
lemma sshift_add (w w' : ℤ × ℤ) (X : τ.SFace S) :
    τ.sshift S w (τ.sshift S w' X) = τ.sshift S (w' + w) X :=
  Prod.ext (shiftFace_add w w' X.1) rfl
lemma sshift_zero (X : τ.SFace S) : τ.sshift S 0 X = X := by
  obtain ⟨p, hp⟩ := τ.cover.face_surjective X.1
  refine Prod.ext ?_ rfl
  show τ.shiftFace 0 X.1 = X.1
  rw [← hp, shiftFace_face]
  congr 1
  exact Prod.ext rfl (add_zero _)
lemma InStrip.sshift_zsmul (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) (t : ℤ) :
    τ.InStrip S (τ.sshift S (t • τ.curveCls S) X) := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  exact (hp.shift hS t).inStrip hS
lemma lGap_add_zsmul (k t : ℤ) :
    τ.lGap S (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.lGap S k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, lGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := lGap_add (τ := τ) (S := S) (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel
lemma rGap_add_zsmul (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S T (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.rGap S T k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, rGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := rGap_add (τ := τ) (S := S) T (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel
end Vertex
namespace SixData
variable (E : SixData τ)
public structure ArcCtx where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  Q : Finset D
  hQ : τ.cover.Face → ℤ
  hQf : M.IsFamily Q
  hQ1 : M.famCycles Q = {Q}
  hQpos : PosCross E.S Q
  hQh : τ.IsHeight Q hQ
  hQL : ∀ k, hQ (τ.lGap E.S k).1 = k
  hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1
  hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
    τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
    τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1
public structure StripArc (C : E.ArcCtx) where
  m : ℕ
  p : ℕ
  hp : p < m
  Z : ℕ → τ.SFace E.S
  V : ℕ → D × ℤ × ℤ
  inStrip : ∀ k ≤ m + 1, τ.InStrip E.S (Z k)
  atL : ∀ k ≤ m, τ.AtV E.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV E.S (Z (k + 1)) (V k)
  up : ∀ k ≤ p, C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 + 1
  down : ∀ k, p < k → k ≤ m → C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 - 1
  start : ∃ j, Z 0 = τ.lGap E.S j
  stop : ∃ j, Z (m + 1) = τ.rGap E.S E.a j
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ E.S.hOut ∧ (Z k).2 ≠ E.S.hIn
  face_inj : ∀ k k', 1 ≤ k → k ≤ m → 1 ≤ k' → k' ≤ m → (Z k).2 = (Z k').2 → k = k'
  vert_inj : ∀ k k', k ≤ m → k' ≤ m → E.S.cut.vert (V k).1 = E.S.cut.vert (V k').1 → k = k'
  inner : ∀ k, 0 < k → k < m → ∀ i, M.vert (V k).1 ≠ E.S.vertex i
  startS : ∀ i, M.vert (V 0).1 = E.S.vertex i → (V 0).1 ∈ E.S.sector i
  stopS : ∀ i, M.vert (V m).1 = E.S.vertex i → (V m).1 ∉ E.S.sector i
variable {E}
namespace ArcCtx
variable (C : E.ArcCtx)
include C
lemma q_lip : τ.SLip E.S C.hQ := C.hQh.sLip C.hQf
lemma hR0 : ∀ k, τ.InStrip E.S (τ.rGap E.S E.a k) := E.inStrip_rGap C.hτ
lemma φ_lip : τ.SLip E.S (fun F => C.hQ F - 1) := fun X Y h => by
  show |C.hQ X.1 - 1 - (C.hQ Y.1 - 1)| ≤ 1
  rw [show C.hQ X.1 - 1 - (C.hQ Y.1 - 1) = C.hQ X.1 - C.hQ Y.1 by ring]
  exact C.q_lip X Y h
lemma φR : ∀ k, (fun F => C.hQ F - 1) (τ.rGap E.S E.a k).1 = k := fun k => by
  show C.hQ (τ.rGap E.S E.a k).1 - 1 = k
  rw [C.hQR]
  ring
lemma f_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.fL E.S X - τ.fL E.S Y| ≤ 1 :=
  fL_lip E.hS C.q_lip C.hQL hX h
lemma g_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 :=
  gR_lip E.hS C.hR0 C.φ_lip C.φR hX h
lemma h_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  have h1 := C.f_lip hX h
  have h2 := C.g_lip hX h
  unfold hR
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)
lemma q_adj {X Y : τ.SFace E.S} (h : (τ.stripGraph E.S).Adj X Y) : |C.hQ X.1 - C.hQ Y.1| ≤ 1 :=
  C.q_lip X Y h
lemma f_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.fL E.S X - τ.fL E.S Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.f_lip hX (hXu.adj hYu h)
lemma g_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.g_lip hX (hXu.adj hYu h)
lemma h_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.h_lip hX (hXu.adj hYu h)
lemma q_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hXu : τ.AtV E.S X u) (hYu : τ.AtV E.S Y u) :
    |C.hQ X.1 - C.hQ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.q_adj (hXu.adj hYu h)
lemma f_lGap (k : ℤ) : τ.fL E.S (τ.lGap E.S k) = k := fL_lGap E.hS C.q_lip C.hQL k
lemma g_rGap (k : ℤ) : τ.gR E.S E.a (τ.rGap E.S E.a k) = k + 1 :=
  gR_rGap E.hS C.hR0 C.φ_lip C.φR k
lemma g_lGap (k : ℤ) : k + 1 ≤ τ.gR E.S E.a (τ.lGap E.S k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA C.hτ
  exact (fL_lt_gR_lGap E.hS C.hR0 (hψ.sLip E.hA) hψL hψR k).2
lemma f_rGap (k : ℤ) : k + 2 ≤ τ.fL E.S (τ.rGap E.S E.a k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightB C.hτ
  refine (gR_lt_fL_rGap E.hS C.hR0 C.φ_lip C.φR (hψ.sLip E.hB) hψL (fun k => ?_) k).2
  rw [hψR]
  have h1 : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) := by have := E.hn; push_cast; omega
  have h2 := E.he
  nlinarith
lemma h_lGap (k : ℤ) : τ.hR E.S E.a (τ.lGap E.S k) = k := by
  unfold hR
  rw [C.f_lGap]
  exact min_eq_left (by linarith [C.g_lGap k])
lemma h_rGap (k : ℤ) : τ.hR E.S E.a (τ.rGap E.S E.a k) = k + 1 := by
  unfold hR
  rw [C.g_rGap]
  exact min_eq_right (by linarith [C.f_rGap k])
lemma q_le_h {X : τ.SFace E.S} (hX : τ.InStrip E.S X) : C.hQ X.1 ≤ τ.hR E.S E.a X :=
  le_hR E.hS C.hR0 C.q_lip C.hQL C.hQR hX
lemma lGap_inj {k k' : ℤ} (h : τ.lGap E.S k = τ.lGap E.S k') : k = k' := by
  have := congrArg (τ.fL E.S) h
  rwa [C.f_lGap, C.f_lGap] at this
lemma rGap_inj {k k' : ℤ} (h : τ.rGap E.S E.a k = τ.rGap E.S E.a k') : k = k' := by
  have := congrArg (τ.gR E.S E.a) h
  rw [C.g_rGap, C.g_rGap] at this
  linarith
lemma lGap_ne_rGap (k k' : ℤ) : τ.lGap E.S k ≠ τ.rGap E.S E.a k' := by
  intro h
  have h1 := C.g_lGap k
  have h2 := C.f_rGap k'
  rw [h, C.g_rGap] at h1
  rw [← h, C.f_lGap] at h2
  linarith
lemma det_Q : det (τ.cls C.Q) (τ.curveCls E.S) = E.n + 1 := by
  have h1 := C.hQh.shift (τ.lGap E.S 0).1 (τ.curveCls E.S)
  have h2 := C.hQL (0 + (E.n + 1))
  rw [lGap_add] at h2
  rw [C.hQL] at h1
  change C.hQ (τ.shiftFace (τ.curveCls E.S) (τ.lGap E.S 0).1) = _ at h2
  rw [h1] at h2
  linarith
lemma q_shift (X : τ.SFace E.S) (t : ℤ) :
    C.hQ (τ.sshift E.S (t • τ.curveCls E.S) X).1 = C.hQ X.1 + t * (E.n + 1) := by
  show C.hQ (τ.shiftFace (t • τ.curveCls E.S) X.1) = _
  rw [C.hQh.shift, ← C.det_Q]
  congr 1
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma f_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.fL E.S X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith
lemma g_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.gR E.S E.a X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith
lemma h_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.hR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.hR E.S E.a X + t * (E.n + 1) := by
  unfold hR
  rw [C.f_shift hX, C.g_shift hX, min_add_add_right]
lemma sface_eq_shift {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (hY : τ.InStrip E.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ E.S.hIn) (hout : X.2 ≠ E.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift E.S (t • τ.curveCls E.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hX hY h hin
    hout
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD E.S u) (hv : τ.InStripD E.S v)
    (h : E.S.cut.vert u.1 = E.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV E.S (u.1, u.2 + t • τ.curveCls E.S) v := by
  have hw : SameSV E.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD E.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls E.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm
end ArcCtx
end SixData
end TorusCoords
end GNW.CMap
end

-- === MOD 218: GNW.TorusSixArcHole ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
section Aux
variable {n : ℕ} {S : M.VFCurve n}
lemma sah_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) {i : Fin (n + 1)}
    {x y : D} (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hi : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ p' : D × ℤ × ℤ, τ.InStripD S p' ∧ p'.1 = x ∧ τ.cover.face p' = τ.cover.face p := by
  obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hex
  exact ⟨(τ.cover.φ ^ m) p, hp.cylReach hr, (sr_cover_φ_pow_fst m p).trans hm,
    sr_cover_face_pow m p⟩
end Aux
namespace ArcCtx
variable (C : E.ArcCtx)
include C
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hq : τ.InStripD E.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface E.S q = τ.sshift E.S (t • τ.curveCls E.S) (τ.sface E.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls E.S) p := Prod.ext h.symm ht
  rw [e]
  rfl
lemma sah_corner (i : Fin (E.n + 1)) (z : ℤ × ℤ) :
    C.hQ (τ.cover.cornerFace (E.S.outC i, z)) = C.hQ (τ.cover.cornerFace (E.S.inC i, z)) + 1 := by
  have hP := potential_pow' (π := M.σ) (G := fun c => C.hQ (τ.cover.cornerFace (c, z)))
    (h := M.flow C.Q) (fun c => C.hQh.rot (c, z)) (E.S.sectorLen i) (E.S.inC i)
  rw [E.S.pow_sectorLen i, ← E.S.sum_sector (M.flow C.Q) i, C.hQpos i] at hP
  exact hP
theorem lGap_of_hOut {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hOut) :
    ∃ k, X = τ.lGap E.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff E.hS hi).1 hc)
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC E.hS i 0, E.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD E.S
      (τ.cover.α (E.S.outC (sIdx E.n ((i : ℕ) : ℤ)), τ.sPos E.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap E.hS (τ.sPos_succ E.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]
theorem rGap_of_hIn {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hIn) :
    ∃ k, X = τ.rGap E.S E.a k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff E.hS hi).1 hc)
  have hcx : E.S.cut.face (M.α (E.S.inC (i + 1))) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC E.hS (i + 1) 0, E.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, hcx]
  have hq : τ.InStripD E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    have := srg_inStripD_rGap C.hτ E.hS E.hA E.tight_A E.hAa E.ha ((i : ℕ) : ℤ)
    rwa [sIdx_fin] at this
  have hqR : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) =
      τ.rGap E.S E.a ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hqi : M.face (M.σ (E.S.outC i)) = E.S.face i := rfl
  have hqc : E.S.cut.face (M.σ (E.S.outC i)) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face E.hS i, VFCurve.cut_cornerFace_inC E.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := sah_anchor E.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff E.hS hqi).1 hqc)
  have hqsf : τ.sface E.S q' = τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    refine Prod.ext hq'f ?_
    show E.S.cut.face q'.1 = E.S.cut.face (M.σ (E.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]
theorem lcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) :
    SameSV E.S r (E.S.outC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧
      τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) := by
  have hsv : SameSV E.S r (E.S.outC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.outC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hout : E.S.cut.cornerFace (E.S.outC i) = E.S.hOut := VFCurve.cut_cornerFace_outC E.hS i 0
  obtain ⟨k, hk⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hout)
  obtain ⟨k', hk'⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hout)
  have e1 : (τ.scf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.outC i), r.2) = τ.cover.face (M.σ (E.S.inC i), r.2)
    rw [VFCurve.cut_σ_outC E.hS]
  have e2 : (τ.ccf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hk, hk', C.hQL k, C.hQL k'] at h1
  exact ⟨k, hk, by rw [hk', h1]⟩
theorem rcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) :
    SameSV E.S r (E.S.inC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
      τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k := by
  have hsv : SameSV E.S r (E.S.inC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff E.hS i r.1).2 ⟨hv, hi⟩)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.inC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hin : E.S.cut.cornerFace (E.S.inC i) = E.S.hIn := VFCurve.cut_cornerFace_inC E.hS i 0
  obtain ⟨ka, hka⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hin)
  obtain ⟨kb, hkb⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hin)
  have e1 : (τ.scf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.inC i), r.2) = τ.cover.face (M.σ (E.S.outC i), r.2)
    rw [VFCurve.cut_σ_inC E.hS]
  have e2 : (τ.ccf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hka, hkb, C.hQR ka, C.hQR kb] at h1
  have hab : ka = kb + 1 := by linarith
  exact ⟨kb, by rw [hka, hab], hkb⟩
theorem lcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧ τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) ∧
    ∀ X, τ.AtV E.S X r → (τ.fL E.S X = k ∨ τ.fL E.S X = k + 1) ∧ k + 1 ≤ τ.gR E.S E.a X ∧
      (C.hQ X.1 = k ∨ C.hQ X.1 = k + 1) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.lcopy hr hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.lGap E.S k) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.lGap E.S (k + 1)) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have f1 := C.f_atV (inStrip_lGap E.hS k) hA hX
  have f2 := C.f_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have g2 := C.g_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.f_lGap k] at f1
  rw [C.f_lGap (k + 1)] at f2
  rw [C.hQL k] at q1
  rw [C.hQL (k + 1)] at q2
  have g0 := C.g_lGap (k + 1)
  rw [abs_le] at f1 f2 g2 q1 q2
  refine ⟨by omega, by omega, by omega⟩
theorem rcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
    τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k ∧
    ∀ X, τ.AtV E.S X r → (τ.gR E.S E.a X = k + 1 ∨ τ.gR E.S E.a X = k + 2) ∧
      k + 2 ≤ τ.fL E.S X ∧ (C.hQ X.1 = k + 1 ∨ C.hQ X.1 = k + 2) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.rcopy hr hv hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.rGap E.S E.a (k + 1)) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.rGap E.S E.a k) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have g1 := C.g_atV (C.hR0 (k + 1)) hA hX
  have g2 := C.g_atV (C.hR0 k) hB hX
  have f1 := C.f_atV (C.hR0 (k + 1)) hA hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.g_rGap (k + 1)] at g1
  rw [C.g_rGap k] at g2
  rw [C.hQR (k + 1)] at q1
  rw [C.hQR k] at q2
  have f0 := C.f_rGap (k + 1)
  rw [abs_le] at g1 g2 f1 q1 q2
  refine ⟨by omega, by omega, by omega⟩
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 290: GNW.TorusMain ===
section
namespace GNW
open SimpleGraph CMap
namespace Lattice
theorem short_of_edge {A a Γ Γ' : ℤ × ℤ} {k a₀ : ℤ} (hk : 0 < k) (ha : Primitive a)
    (hAa : A = k • a) (hδ : 0 < det Γ' Γ) (hq : 0 < -det A Γ') (hkq : -det A Γ' ≤ det A Γ)
    (hr : 2 * k ≤ det A Γ) (ha₀ : 0 ≤ a₀) (h : a₀ * det Γ' Γ ≤ -det A Γ') :
    a₀ ≤ det A Γ - k := by
  subst hAa
  simp only [det_smul_left] at hq hkq hr h ⊢
  set r := det a Γ with hrdef
  set q := -det a Γ' with hqdef
  have hkq' : k * q = -(k * det a Γ') := by rw [hqdef]; ring
  have hq' : 0 < q := by
    have : 0 < k * q := by rw [hkq']; exact hq
    exact pos_of_mul_pos_right this hk.le
  have hqr : q ≤ r := by
    have : k * q ≤ k * r := by rw [hkq']; exact hkq
    exact le_of_mul_le_mul_left this hk
  have hr2 : 2 ≤ r := by
    have : k * 2 ≤ k * r := by linarith
    exact le_of_mul_le_mul_left this hk
  have hh : a₀ * det Γ' Γ ≤ k * q := by rw [hkq']; exact h
  rcases lt_or_eq_of_le (show 1 ≤ det Γ' Γ from hδ) with hδ2 | hδ1
  · have h1 : a₀ * 2 ≤ k * q :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) ha₀) hh
    nlinarith
  · have hqr' : q ≠ r := by
      intro hqr
      have h0 : det a (Γ + Γ') = 0 := by
        rw [det_add_right]; rw [hrdef, hqdef] at hqr; linarith
      have h0' : det (Γ + Γ') a = 0 := by rw [det_comm a (Γ + Γ'), h0, neg_zero]
      obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero ha h0'
      have hΓ' : Γ' = t • a - Γ := by rw [← ht]; abel
      have hdt : det Γ' Γ = t * r := by
        rw [hΓ', det_sub_left, det_smul_left, det_self, sub_zero]
      rw [← hδ1] at hdt
      rcases le_or_gt t 0 with ht0 | ht0 <;> nlinarith
    have hq2 : q ≤ r - 1 := by omega
    have h1 : a₀ ≤ k * q := by
      have := hh; rw [← hδ1, mul_one] at this; exact this
    nlinarith
end Lattice
end GNW
end

-- === MOD 266: GNW.TorusFive ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem five_of_rewiring (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) (joinRows : FiveData ρ τ → G.IsHamiltonian)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    {a b : ℤ × ℤ} (ha : Lattice.Primitive a) (hb : Lattice.Primitive b)
    (hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a) (hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b)
    {k ℓ : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hℓ : (ρ.toCMap.famCycles B).card = ℓ)
    (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    (hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S))
    (hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  let F : FiveData ρ τ :=
    { h4 := h4
      hnp := hnp
      hT := hT
      hτ := hτ
      hZ := hZ
      A := A
      B := B
      hA := hA
      hB := hB
      hAspan := hAspan
      a := a
      b := b
      ha := ha
      hb := hb
      hcA := hcA
      hcB := hcB
      k := k
      ℓ := ℓ
      hk := hk
      hℓ := hℓ
      hk2 := hk2
      hℓ2 := hℓ2
      n := n
      S := S
      hS := hS
      hSA := hSA
      hSB := hSB
      hd := hd
      hmax := hmax
      hedge := hedge
      T := T
      hTΓ := hTΓ
      hσk := hσk
      hβ := hβ
      n' := n'
      S' := S'
      hS' := hS'
      hS'A := hS'A
      hδ := hδ
      hshort := hshort }
  exact joinRows F
end GNW.CMap.TorusCoords
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open GNW CMap CMap.TorusCoords SimpleGraph

/-- 格长度至少为二时折叠一段平行路径。 -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ d)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k),
    G.IsHamiltonian

/-- 单位格边对应的两族圈通过交替路径合并。 -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords}, FiveData ρ τ → G.IsHamiltonian

/-- 两端的每个圈均与横截曲线相交一次的情形。 -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAk : (ρ.toCMap.famCycles A).card = n + 1) (hBk : (ρ.toCMap.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B),
    G.IsHamiltonian

theorem main : H1 → H2 → H3 → OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro merge joinRows peak V _ _ G _ h4 hnp ρ hT τ hτ hZ E
  dsimp only
  intro hcase cut span
  classical
  obtain ⟨A, ⟨hA, -⟩, hAcls, hAk, hAa⟩ := famW_realize hτ E.A_mem E.k_pos E.a_prim E.A_eq
  obtain ⟨B, ⟨hB, -⟩, hBcls, hBk, hBb⟩ := famW_realize hτ E.B_mem E.ℓ_pos E.b_prim E.B_eq
  have hNA : det (τ.cls A) E.Γ = Lattice.sMax (famW τ) E.Γ := by rw [hAcls]; exact E.A_max
  have hNB : det (τ.cls B) E.Γ = Lattice.sMax (famW τ) E.Γ := by rw [hBcls]; exact E.B_max
  have hAmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' → det (τ.cls A') E.Γ ≤ det (τ.cls A) E.Γ := by
    intro A' hA'; rw [hNA]; exact det_cls_le_sMax hτ hA' E.Γ
  have hBA : τ.cls B ≠ τ.cls A := by
    intro h
    have h2 := E.A_sub_B
    rw [← hAcls, ← hBcls, h, sub_self] at h2
    exact E.d_pos.ne' (Lattice.eq_zero_of_smul_eq_zero E.Γ_ne_zero h2.symm)
  obtain ⟨n, S, hS, hSn, hSc⟩ := cut E.Γ_prim hA hB hAmax
    (hNB.trans hNA.symm) hBA (by rw [hNA]; exact E.N_pos)
  obtain ⟨Cx, hCxW, hCxA, hCxdet⟩ := E.Γ'_two
  obtain ⟨C, ⟨hC, -⟩, hCcls⟩ := mem_famW.1 hCxW
  have hNA' : det (τ.cls A) (-E.Γ') = Lattice.sMax (famW τ) (-E.Γ') := by
    rw [hAcls, E.sMax_neg_Γ', det_neg_right]; rfl
  have hAmax' : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (-E.Γ') ≤ det (τ.cls A) (-E.Γ') := by
    intro A' hA'; rw [hNA']; exact det_cls_le_sMax hτ hA' _
  have hCY : det (τ.cls C) (-E.Γ') = det (τ.cls A) (-E.Γ') := by
    rw [hCcls, hAcls, det_neg_right, det_neg_right]
    exact congrArg Neg.neg hCxdet
  have hCA : τ.cls C ≠ τ.cls A := by rw [hCcls, hAcls]; exact hCxA
  have hposA' : 0 < det (τ.cls A) (-E.Γ') := by
    rw [hAcls, det_neg_right]; exact neg_pos.2 E.det_A_Γ'_neg
  obtain ⟨n', S', hS', hS'n, hS'c⟩ := cut (Lattice.primitive_neg.2 E.Γ'_prim)
    hA hC hAmax' hCY hCA hposA'
  have hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0 := by
    rw [hS'c, hSc, det_neg_left]; exact neg_ne_zero.2 E.δ_pos.ne'
  have hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S) := by rw [hSc]; exact hSn
  have hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S') := by rw [hS'c]; exact hS'n
  have hNn : Lattice.sMax (famW τ) E.Γ = (n : ℤ) + 1 := by rw [← hNA, ← hSn]; push_cast; ring
  have hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) := by
    rw [hSc]; exact hNB.trans hNA.symm
  obtain ⟨A2, hA2, hA2span, hA2cls, hA2k, hA2a⟩ := span hA
    E.a_prim.ne_zero hAa S hS hSA S' hS' hS'A hcross
  have hshort : 2 * E.k ≤ Lattice.sMax (famW τ) E.Γ → ∀ a₀ : ℤ, 0 ≤ a₀ →
      a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 → a₀ ≤ n + 1 - E.k := by
    intro hr a₀ ha₀ h
    have habs : |det (τ.curveCls S') (τ.curveCls S)| = Lattice.det E.Γ' E.Γ := by
      rw [hS'c, hSc, det_neg_left, abs_neg]; exact abs_of_pos E.δ_pos
    have hn' : ((n' : ℤ) + 1) = -Lattice.det E.A E.Γ' := by
      have := hS'n; push_cast at this; rw [this, hAcls, det_neg_right]; rfl
    rw [habs, hn'] at h
    have hkq : -Lattice.det E.A E.Γ' ≤ Lattice.det E.A E.Γ := by
      rw [E.A_max]; exact E.neg_det_A_Γ'_le
    have := Lattice.short_of_edge E.k_pos E.a_prim E.A_eq E.δ_pos (neg_pos.2 E.det_A_Γ'_neg) hkq
      (by rw [E.A_max]; exact hr) ha₀ h
    rw [E.A_max, hNn] at this; linarith
  have hkcard : ((ρ.toCMap.famCycles A).card : ℤ) = E.k := hAk
  rcases hcase with h1 | ⟨hr, hd2⟩ | ⟨hkN, hℓN, hN2⟩ | ⟨hd1, hk2, hℓ2, T, hT1, hσ, hβ⟩
  ·
    refine isHamiltonian_of_spanning_cyc h4 ρ hA2 hA2span ?_
    have : ((ρ.toCMap.famCycles A2).card : ℤ) = 1 := by rw [hA2k, hkcard, h1]
    exact_mod_cast this
  ·
    by_cases single : E.k = 1
    · refine isHamiltonian_of_spanning_cyc h4 ρ hA2 hA2span ?_
      have : ((ρ.toCMap.famCycles A2).card : ℤ) = 1 := by rw [hA2k, hkcard, single]
      exact_mod_cast this
    have hk2 : 2 ≤ (ρ.toCMap.famCycles A).card := by have := E.k_pos; omega
    refine merge h4 hnp ρ hT hτ hA hB hAa rfl hk2 S hS hSA hSB (d := E.d) ?_ hd2
      S' hS' hS'A hcross ?_
    · rw [hAcls, hBcls, hSc]; exact E.A_sub_B
    · intro a₀ ha₀ h; rw [hkcard]; exact hshort hr a₀ ha₀ h
  ·
    have hdetA : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1 := by
      intro C hCm
      rw [hAa C hCm, hSc]
      have h1 : Lattice.det E.A E.Γ = E.k * Lattice.det E.a E.Γ := by
        rw [E.A_eq, Lattice.det_smul_left]
      rw [E.A_max, hkN] at h1
      have hN0 : Lattice.sMax (famW τ) E.Γ ≠ 0 := E.N_pos.ne'
      have : Lattice.det E.a E.Γ = 1 := by
        have := mul_left_cancel₀ hN0 (h1.symm.trans (mul_one _).symm)
        exact this
      exact this
    have hdetB : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1 := by
      intro C hCm
      rw [hBb C hCm, hSc]
      have h1 : Lattice.det E.B E.Γ = E.ℓ * Lattice.det E.b E.Γ := by
        rw [E.B_eq, Lattice.det_smul_left]
      rw [E.B_max, hℓN] at h1
      have hN0 : Lattice.sMax (famW τ) E.Γ ≠ 0 := E.N_pos.ne'
      exact mul_left_cancel₀ hN0 (h1.symm.trans (mul_one _).symm)
    refine peak h4 hnp ρ hT hτ hZ S hS ?_ hA hB ?_ ?_ hdetA hdetB hBA.symm
    · have : (2 : ℤ) ≤ n + 1 := by rw [← hNn]; exact hN2
      omega
    · have : ((ρ.toCMap.famCycles A).card : ℤ) = (n : ℤ) + 1 := by rw [hkcard, hkN, hNn]
      exact_mod_cast this
    · have : ((ρ.toCMap.famCycles B).card : ℤ) = (n : ℤ) + 1 := by rw [hBk, hℓN, hNn]
      exact_mod_cast this
  ·
    have hA2c : τ.cls A2 = τ.cls A := hA2cls
    have hr : 2 * E.k ≤ Lattice.sMax (famW τ) E.Γ := by
      have := (E.d_one_bound hd1 hk2 hℓ2).1
      nlinarith
    have hk2' : 2 ≤ (ρ.toCMap.famCycles A2).card := by
      have : ((ρ.toCMap.famCycles A2).card : ℤ) = E.k := by rw [hA2k, hkcard]
      omega
    have hℓ2' : 2 ≤ (ρ.toCMap.famCycles B).card := by
      have : ((ρ.toCMap.famCycles B).card : ℤ) = E.ℓ := hBk
      omega
    have hk2c : ((ρ.toCMap.famCycles A2).card : ℤ) = E.k := by rw [hA2k, hkcard]
    refine five_of_rewiring h4 hnp ρ hT hτ hZ joinRows hA2 hB hA2span E.a_prim E.b_prim hA2a hBb rfl rfl hk2'
      hℓ2' S hS (by rw [hA2c]; exact hSA) (by rw [hA2c]; exact hSB) ?_ ?_ ?_ (T := T) ?_ ?_ ?_
      S' hS' (by rw [hA2c]; exact hS'A) hcross ?_
    · rw [hA2c, hAcls, hBcls, hSc, E.A_sub_B, hd1, one_smul]
    · intro A' hA'; rw [hA2c]; rw [hSc]; exact hAmax A' hA'
    · intro A' hA' hdet
      rw [hA2c, hSc] at hdet
      rw [hA2c]
      have hmem := cls_mem_famW_of_eq_sMax hτ hA' E.N_pos (hdet.trans hNA)
      obtain ⟨t, ht0, htd, ht⟩ := E.seg _ hmem (hdet.trans hNA)
      rw [hd1] at htd
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · left; rw [ht, zero_smul, sub_zero, hAcls]
      · right; rw [ht, one_smul, hBcls]
        have := E.A_sub_B; rw [hd1, one_smul] at this
        rw [← this]; abel
    · rw [hSc]; exact hT1
    · rw [hk2c, hA2c, hAcls]; exact hσ
    · rw [hk2c, hA2c, hAcls]
      have : ((ρ.toCMap.famCycles B).card : ℤ) = E.ℓ := hBk
      rw [this]; rw [← hNn]; exact hβ
    · intro a₀ ha₀ h; rw [hk2c]; exact hshort hr a₀ ha₀ h

end OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
