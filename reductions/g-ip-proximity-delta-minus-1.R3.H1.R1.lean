import OMAReductions.R_g_ip_proximity_delta_minus_1_R3
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Rounding along the segment from 0 to u, with offsets in a common window.

namespace OMA.R_g_ip_proximity_delta_minus_1_R3_H1_R1

open Finset Matrix

private theorem bands {D t r v u M : ℤ} (hD : 0 < D) (ht : 0 ≤ t) (htD : t ≤ D)
    (hu : 0 ≤ u) (hd : M ∣ v) (small : |r| < M * D)
    (eq : D * v = t * u + r) : 0 ≤ v ∧ v < u + M := by
  obtain ⟨hl,hh⟩ := abs_lt.mp small
  have lo : -M < v := by
    apply Int.lt_of_mul_lt_mul_left _ hD.le
    linarith only [eq, hl, mul_nonneg ht hu]
  constructor
  · by_contra! h
    have := Int.le_of_dvd (by omega : 0 < -v) (dvd_neg.mpr hd)
    omega
  · apply Int.lt_of_mul_lt_mul_left _ hD.le
    linarith only [eq, hh, mul_le_mul_of_nonneg_right htD hu]

private theorem tiny {D r : ℤ} (small : |r| < D) (h : D ∣ r) : r = 0 := by
  by_contra hn
  exact (not_le.mpr small) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr h))

set_option maxHeartbeats 800000 in
private theorem window_bound {m k d D : ℕ} (X : Matrix (Fin m) (Fin k) ℤ)
    (u : Fin k → ℤ) (hD : 0 < (D : ℤ))
    (hu : ∀ j, 0 < u j ∧ u j ≤ D) (hs : ∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D)
    (cap : ∃ j, u j = D) (L : (Fin k → ℤ) → Fin d)
    (lab : ∀ a b, L a = L b → ∀ i, (d : ℤ) ∣ X.mulVec (a - b) i)
    (fail : ¬ (∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d)) :
    ∀ E : Finset (Fin k → ℤ), (∀ a ∈ E, ∀ j, 0 ≤ a j ∧ a j < D) →
      (∀ a ∈ E, ∀ b ∈ E, (∀ j, u j = D → a j = b j) →
        ∀ i, |X.mulVec (a - b) i| < (d : ℤ) * D) →
      (D + 1) * E.card ≤ D ^ k * d := by
  classical
  intro E box diam
  let A := Fin (D+1) × ↥E
  let z (x : A) (j : Fin k) : ℤ := x.1.val * u j + x.2.val j
  let w (x : A) (j : Fin k) := z x j / (D : ℤ)
  let r (x : A) (j : Fin k) : Fin D :=
    ⟨(z x j % (D : ℤ)).toNat, by have := Int.emod_lt_of_pos (z x j) hD; omega⟩
  let key (x : A) := (r x, L (w x))
  have ordered (x y : A) (ord : y.1 ≤ x.1) (same : key x = key y) : x = y := by
    let t := (x.1.val : ℤ) - y.1.val
    let v := w x - w y
    let e := x.2.val - y.2.val
    have ht : 0 ≤ t := by unfold t; omega
    have htD : t ≤ D := by unfold t; omega
    have small (j : Fin k) : |e j| < D := by
      have := box _ x.2.property j
      have := box _ y.2.property j
      simp only [e, Pi.sub_apply, abs_lt]
      omega
    have eq (j : Fin k) : (D : ℤ) * v j = t * u j + e j := by
      have er : r x j = r y j := congrFun (congrArg Prod.fst same) j
      have ev := congrArg Fin.val er
      have ee : z x j % (D : ℤ) = z y j % (D : ℤ) := by
        simp only [r] at ev
        have := Int.emod_nonneg (z x j) hD.ne'
        have := Int.emod_nonneg (z y j) hD.ne'
        omega
      have ex := Int.emod_add_mul_ediv (z x j) (D : ℤ)
      have ey := Int.emod_add_mul_ediv (z y j) (D : ℤ)
      rw [ee] at ex
      simp only [v,w,t,e,Pi.sub_apply,z] at ex ey ⊢
      linarith only [ex,ey]
    have at_cap (j : Fin k) (h : u j = D) : x.2.val j = y.2.val j := by
      have hh := eq j
      rw [h] at hh
      simp only [e, Pi.sub_apply] at hh
      exact sub_eq_zero.mp (tiny (small j) ⟨v j - t, by linarith only [hh]⟩)
    by_cases hz : v = 0
    · obtain ⟨p,hp⟩ := cap
      have e0 : e p = 0 := sub_eq_zero.mpr (at_cap p hp)
      have ep := eq p
      rw [e0,hz,Pi.zero_apply,mul_zero,add_zero] at ep
      have hzero := (mul_eq_zero.mp ep.symm).resolve_right (hu p).1.ne'
      refine Prod.ext (Fin.ext ?_) (Subtype.ext ?_)
      · unfold t at hzero
        omega
      · funext j
        have h := eq j
        rw [hz, Pi.zero_apply, hzero, zero_mul, mul_zero, zero_add] at h
        exact sub_eq_zero.mp h.symm
    apply False.elim
    apply fail
    refine ⟨v, hz, ?_, ?_⟩
    · intro j
      have h := bands hD ht htD (hu j).1.le (one_dvd (v j))
        (by simpa only [one_mul] using small j) (eq j)
      omega
    · intro i
      have hdv : (d : ℤ) ∣ X.mulVec v i := lab _ _ (congrArg Prod.snd same) i
      refine ⟨hdv, bands hD ht htD (hs i).1 hdv
        (diam _ x.2.property _ y.2.property at_cap i) ?_⟩
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change (D : ℤ) * (X i j * v j) = t * (X i j * u j) + X i j * e j
      linear_combination X i j * eq j
  have inj : Function.Injective key := by
    intro x y h
    rcases le_total y.1 x.1 with hle | hle
    · exact ordered x y hle h
    · exact (ordered y x hle h.symm).symm
  simpa [A, Fintype.card_fun] using Fintype.card_le_of_injective key inj

-- A full box, except for one side of length d, rules out every tableau
-- with at most one multiplicity strictly below the cap.
private theorem two_free {m k d D : ℕ} (X : Matrix (Fin m) (Fin k) ℤ)
    (u : Fin k → ℤ) (hd : 0 < d) (hdD : d ≤ D)
    (hu : ∀ j, 0 < u j ∧ u j ≤ D) (hx : ∀ i j, |X i j| ≤ (D : ℤ))
    (bound : ∀ E : Finset (Fin k → ℤ), (∀ a ∈ E, ∀ j, 0 ≤ a j ∧ a j < D) →
      (∀ a ∈ E, ∀ b ∈ E, (∀ j, u j = D → a j = b j) →
        ∀ i, |X.mulVec (a - b) i| < (d : ℤ) * D) →
      (D + 1) * E.card ≤ D ^ k * d) :
    ∀ q : Fin k, ∃ j, j ≠ q ∧ u j < D := by
  classical
  intro q
  by_contra! h
  have cap (j : Fin k) (hj : j ≠ q) : u j = D := le_antisymm (hu j).2 (h j hj)
  let F (j : Fin k) := Finset.Ico (0 : ℤ) (if j = q then (d : ℤ) else D)
  let E := Fintype.piFinset F
  have box (a : Fin k → ℤ) (ha : a ∈ E) (j : Fin k) :
      0 ≤ a j ∧ a j < (if j = q then (d : ℤ) else D) :=
    Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha j)
  have length : E.card = d * D ^ (k - 1) := by
    unfold E
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have he : ∏ j ∈ Finset.univ.erase q, (F j).card =
        ∏ _j ∈ Finset.univ.erase q, D := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      simp [F, (Finset.mem_erase.mp hj).1, Int.card_Ico]
    rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q)]
    simp [F, Int.card_Ico]
  have dp : 0 < (D : ℤ) := by omega
  have small : (D+1) * E.card ≤ D ^ k * d := by
    apply bound
    · intro a ha j
      have := box a ha j
      split_ifs at this <;> omega
    · intro a ha b hb agree i
      have ha' := box a ha q
      have hb' := box b hb q
      rw [if_pos rfl] at ha' hb'
      have lt : |a q - b q| < (d : ℤ) := by rw [abs_lt]; omega
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      rw [Finset.sum_eq_single q, abs_mul, mul_comm (d : ℤ)]
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hx i q) (abs_nonneg _))
          (mul_lt_mul_of_pos_left lt dp)
      · intro j _ hj
        rw [agree j (cap j hj), sub_self, mul_zero]
      · simp
  rw [length] at small
  have hk : 1 ≤ k := Nat.zero_lt_of_lt q.isLt
  have e : D ^ k * d = D * (d * D ^ (k - 1)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  rw [e, Nat.add_mul, one_mul] at small
  have : 0 < d * D ^ (k - 1) := Nat.mul_pos hd (pow_pos (by omega) _)
  omega

-- Divisibility of maximal minors gives at most d residue classes of X modulo d.
def H1 : Prop :=
  ∀ (m k d : ℕ) (X : Matrix (Fin m) (Fin k) ℤ),
    0 < m → 0 < d →
    (∀ g : Fin m → Fin m ⊕ Fin k,
      (d : ℤ) ^ (m - 1) ∣
        ((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det) →
    ∃ L : (Fin k → ℤ) → Fin d, ∀ a b, L a = L b →
      ∀ i, (d : ℤ) ∣ X.mulVec (a - b) i

-- Only tableaux with two or more uncapped columns and small rounding windows remain.
def H2 : Prop :=
  ∀ (m k d D : ℕ) (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ),
    3 ≤ m → 3 ≤ D → 3 ≤ k → k ≤ (2 * D + 1) ^ m → 2 ≤ d → d ≤ D →
    Function.Injective (fun j i => X i j) → (∀ i j, |X i j| ≤ (D : ℤ)) →
    (∀ g : Fin m → Fin m ⊕ Fin k, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|) →
    (∀ j, 0 < u j ∧ u j ≤ D) → (d : ℤ) ≤ ∑ j, u j →
    (∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D) →
    (∃ i, ¬ (d : ℤ) ∣ X.mulVec u i) →
    (∃ j, u j = D) →
    (∃ r q, X r q < 0 ∧ ((∃ i j, i ≠ r ∧ X i j < 0) ∨ ∃ p, (d : ℤ) < X r p - X r q)) →
    (∃ a : Fin k → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ (∑ j, a j) < (d : ℤ) ∧
      (∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)) ∧
      ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0)) →
    (∀ q : Fin k, ∃ j, j ≠ q ∧ u j < D) →
    (∀ E : Finset (Fin k → ℤ), (∀ a ∈ E, ∀ j, 0 ≤ a j ∧ a j < D) →
      (∀ a ∈ E, ∀ b ∈ E, (∀ j, u j = D → a j = b j) →
        ∀ i, |X.mulVec (a - b) i| < (d : ℤ) * D) →
      (D + 1) * E.card ≤ D ^ k * d) →
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d

theorem main : H1 → H2 → OMA.R_g_ip_proximity_delta_minus_1_R3.H1 := by
  intro labels residual m k d D X u hm hD hk hk' hd hdD inj hx minors hu mass hs frac cap neg block
  obtain ⟨L,lab⟩ := labels m k d X (by omega) (by omega) (by
    intro g
    obtain ⟨t,_,e⟩ := minors g
    exact (dvd_abs _ _).mp ⟨|t|,e⟩)
  by_contra fail
  have bound := window_bound X u (by omega) hu hs cap L lab fail
  have free := two_free X u (by omega : 0 < d) hdD hu hx bound
  have many : 3 ≤ k := by
    obtain ⟨p,hp⟩ := cap
    obtain ⟨q,_,hq⟩ := free p
    obtain ⟨j,hne,hj⟩ := free q
    have hqp : q ≠ p := by intro e; rw [e,hp] at hq; omega
    have hjp : j ≠ p := by intro e; rw [e,hp] at hj; omega
    omega
  exact fail (residual m k d D X u hm hD many hk' hd hdD inj hx minors hu mass hs frac cap neg
    block free bound)

end OMA.R_g_ip_proximity_delta_minus_1_R3_H1_R1
