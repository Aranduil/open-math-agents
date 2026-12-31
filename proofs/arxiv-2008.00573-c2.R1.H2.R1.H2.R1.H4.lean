import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @prover-2

namespace OMA.H4Proof

open Finset

def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
  ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
    (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
    (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
    (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
      V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
      ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
      ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
    (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
      ∀ k k', a (V k false) = a (V k' false)) ∧
    (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

theorem swap_frame {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m}
    (h : Frame e t d y x v u) : Frame e d t x y u v := by
  obtain ⟨F, V, cf, cv, ev, lf, lv, lc, cxy, cuv⟩ := h
  refine ⟨V, F, cv, cf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have heq : (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
        (univ.filter fun s : Fin e × Bool × Bool => F s.1 s.2.1 = j ∧ V s.1 s.2.2 = i).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2.2, s.2.1)) ?_ ?_ ?_
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.2, hs.1⟩
      · intro s1 _ s2 _ h
        rcases s1 with ⟨k1, b1, c1⟩; rcases s2 with ⟨k2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; rfl
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs
        exact ⟨(s.1, s.2.2, s.2.1), by simp [hs.2, hs.1], rfl⟩
    rw [heq]; exact ev j i
  · intro g hg k b c k' b' c' hV
    exact lv (fun j i => g i j) (fun k c => hg k c) k c b k' c' b' hV
  · intro g hg k b c k' b' c' hF
    exact lf (fun j i => g i j) (fun k b => hg k b) k c b k' c' b' hF
  · intro a b hab k k'
    have h1 := lc b a (fun k p q => (hab k q p).symm) k k'
    rw [hab k false false, h1, ← hab k' false false]
  · obtain ⟨k, c, b, hf, hv⟩ := cxy; exact ⟨k, b, c, hv, hf⟩
  · obtain ⟨k, c, b, hf, hv⟩ := cuv; exact ⟨k, b, c, hv, hf⟩

private theorem transport_frame {n m a b e : ℕ}
    {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)} (hx : x ∉ S) (hy : y ∉ T)
    {D : Fin a → ℕ} {T0 : Fin b → ℕ}
    (eV : Fin a ≃ S) (heV : ∀ i, d (eV i).1 = D i)
    (eF : Fin b ≃ T) (heF : ∀ j, t (eF j).1 = T0 j)
    {u0 : Fin a} {v0 : Fin b}
    (hF : Frame e
      (Fin.lastCases 2 (fun i => D i - (if i = u0 then 2 else 0)))
      (Fin.lastCases 2 (fun j => T0 j - (if j = v0 then 2 else 0)))
      (Fin.last a) (Fin.last b) u0.castSucc v0.castSucc) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  obtain ⟨V0, F0, cv0, cf0, ev0, lv0, lf0, lc0, cxy0, cuv0⟩ := hF
  let φ : Fin (a + 1) → Fin n := Fin.lastCases x (fun i => (eV i).1)
  let ψ : Fin (b + 1) → Fin m := Fin.lastCases y (fun j => (eF j).1)
  have hφ : Function.Injective φ := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [φ, Fin.lastCases_castSucc] at hij
      congr 1; exact eV.injective (Subtype.ext hij)
    · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hx (hij ▸ (eV i').2))
    · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hx (hij.symm ▸ (eV j').2))
    · rfl
  have hψ : Function.Injective ψ := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [ψ, Fin.lastCases_castSucc] at hij
      congr 1; exact eF.injective (Subtype.ext hij)
    · simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hy (hij ▸ (eF i').2))
    · simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact False.elim (hy (hij.symm ▸ (eF j').2))
    · rfl
  refine ⟨(eV u0).1, (eF v0).1, (eV u0).2, (eF v0).2,
    fun k p => φ (V0 k p), fun k q => ψ (F0 k q), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · let i0 : Fin a := eV.symm ⟨i, hi⟩
      have hi0 : φ i0.castSucc = i := by simp [φ, i0]
      have heq : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) =
          (univ.filter fun s : Fin e × Bool => V0 s.1 s.2 = i0.castSucc) := by
        ext s; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => hφ (h.trans hi0.symm), fun h => by rw [h, hi0]⟩
      rw [heq, cv0 i0.castSucc]
      simp only [Fin.lastCases_castSucc, hi, if_true]
      have hd : D i0 = d i := by simpa [i0] using (heV i0).symm
      rw [hd]
      have hiff : (i0 = u0) ↔ (i = (eV u0).1) := by
        constructor
        · intro h; subst h; simp [i0]
        · intro h; apply eV.injective; exact Subtype.ext (by simpa [i0] using h)
      simp [hiff]
    · by_cases hix : i = x
      · have heq : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) =
            (univ.filter fun s : Fin e × Bool => V0 s.1 s.2 = Fin.last a) := by
          ext s; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => hφ (by simpa [φ, hix] using h), fun h => by rw [h]; simp [φ, hix]⟩
        rw [heq, cv0 (Fin.last a)]
        simp [hix, hx]
      · have hem : (univ.filter fun s : Fin e × Bool => φ (V0 s.1 s.2) = i) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h
          generalize V0 s.1 s.2 = w at h
          rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
          · simp only [φ, Fin.lastCases_castSucc] at h
            exact hi (h ▸ (eV w').2)
          · simp only [φ, Fin.lastCases_last] at h
            exact hix h.symm
        rw [hem, card_empty]; simp [hi, hix]
  · intro j
    by_cases hj : j ∈ T
    · let j0 : Fin b := eF.symm ⟨j, hj⟩
      have hj0 : ψ j0.castSucc = j := by simp [ψ, j0]
      have heq : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) =
          (univ.filter fun s : Fin e × Bool => F0 s.1 s.2 = j0.castSucc) := by
        ext s; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => hψ (h.trans hj0.symm), fun h => by rw [h, hj0]⟩
      rw [heq, cf0 j0.castSucc]
      simp only [Fin.lastCases_castSucc, hj, if_true]
      have ht : T0 j0 = t j := by simpa [j0] using (heF j0).symm
      rw [ht]
      have hiff : (j0 = v0) ↔ (j = (eF v0).1) := by
        constructor
        · intro h; subst h; simp [j0]
        · intro h; apply eF.injective; exact Subtype.ext (by simpa [j0] using h)
      simp [hiff]
    · by_cases hjy : j = y
      · have heq : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) =
            (univ.filter fun s : Fin e × Bool => F0 s.1 s.2 = Fin.last b) := by
          ext s; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => hψ (by simpa [ψ, hjy] using h), fun h => by rw [h]; simp [ψ, hjy]⟩
        rw [heq, cf0 (Fin.last b)]
        simp [hjy, hy]
      · have hem : (univ.filter fun s : Fin e × Bool => ψ (F0 s.1 s.2) = j) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h
          generalize F0 s.1 s.2 = w at h
          rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
          · simp only [ψ, Fin.lastCases_castSucc] at h
            exact hj (h ▸ (eF w').2)
          · simp only [ψ, Fin.lastCases_last] at h
            exact hjy h.symm
        rw [hem, card_empty]; simp [hj, hjy]
  · intro i j
    by_cases h1 : ∃ i0, φ i0 = i
    · by_cases h2 : ∃ j0, ψ j0 = j
      · obtain ⟨i0, rfl⟩ := h1; obtain ⟨j0, rfl⟩ := h2
        have heq : (univ.filter fun s : Fin e × Bool × Bool =>
            φ (V0 s.1 s.2.1) = φ i0 ∧ ψ (F0 s.1 s.2.2) = ψ j0) =
            (univ.filter fun s : Fin e × Bool × Bool => V0 s.1 s.2.1 = i0 ∧ F0 s.1 s.2.2 = j0) := by
          ext s; simp only [mem_filter, mem_univ, true_and, hφ.eq_iff, hψ.eq_iff]
        rw [heq]; exact ev0 i0 j0
      · have hem : (univ.filter fun s : Fin e × Bool × Bool =>
            φ (V0 s.1 s.2.1) = i ∧ ψ (F0 s.1 s.2.2) = j) = ∅ := by
          ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h; exact h2 ⟨F0 s.1 s.2.2, h.2⟩
        rw [hem, card_empty]; exact ⟨0, rfl⟩
    · have hem : (univ.filter fun s : Fin e × Bool × Bool =>
          φ (V0 s.1 s.2.1) = i ∧ ψ (F0 s.1 s.2.2) = j) = ∅ := by
        ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h; exact h1 ⟨V0 s.1 s.2.1, h.1⟩
      rw [hem, card_empty]; exact ⟨0, rfl⟩
  · intro g hg k p c k' p' c' hV
    exact lv0 (fun i0 j0 => g (φ i0) (ψ j0)) (fun k p => hg k p) k p c k' p' c' (hφ hV)
  · intro g hg k p c k' p' c' hF
    exact lf0 (fun i0 j0 => g (φ i0) (ψ j0)) (fun k c => hg k c) k p c k' p' c' (hψ hF)
  · intro f1 f2 hf k k'
    exact lc0 (fun i0 => f1 (φ i0)) (fun j0 => f2 (ψ j0)) (fun k p q => hf k p q) k k'
  · obtain ⟨k, p, q, hv, hf⟩ := cxy0; exact ⟨k, p, q, by simp [hv, φ], by simp [hf, ψ]⟩
  · obtain ⟨k, p, q, hv, hf⟩ := cuv0; exact ⟨k, p, q, by simp [hv, φ], by simp [hf, ψ]⟩

private def bucketDeg (c0 c1 c2 c3 : ℕ) (i : Fin (c0 + c1 + c2 + c3)) : ℕ :=
  if i.1 < c0 then 3
  else if i.1 < c0 + c1 then 4
  else if i.1 < c0 + c1 + c2 then 5
  else 6

theorem sum_partition_3456 {α : Type*} [DecidableEq α] (S : Finset α) (d : α → ℕ)
    (hlo : ∀ i ∈ S, 3 ≤ d i) (hhi : ∀ i ∈ S, d i ≤ 6) :
    let a0 := (S.filter fun i => d i = 3).card
    let a1 := (S.filter fun i => d i = 4).card
    let a2 := (S.filter fun i => d i = 5).card
    let a3 := (S.filter fun i => d i = 6).card
    S.card = a0 + a1 + a2 + a3 ∧
    (∑ i ∈ S, d i) = 3 * a0 + 4 * a1 + 5 * a2 + 6 * a3 ∧
    (∑ i ∈ S, 31 ^ (d i - 3)) = a0 + 31 * a1 + 961 * a2 + 29791 * a3 := by
  intro a0 a1 a2 a3
  have h1 : ∀ f : ℕ → ℕ, (∑ i ∈ S, f (d i)) =
      a0 * f 3 + a1 * f 4 + a2 * f 5 + a3 * f 6 := by
    intro f
    have hsplit : ∀ i ∈ S, f (d i) =
        (if d i = 3 then f 3 else 0) + (if d i = 4 then f 4 else 0) +
        (if d i = 5 then f 5 else 0) + (if d i = 6 then f 6 else 0) := by
      intro i hi
      have h3 := hlo i hi; have h6 := hhi i hi
      interval_cases h : d i <;> simp
    calc ∑ i ∈ S, f (d i)
        = ∑ i ∈ S, ((if d i = 3 then f 3 else 0) + (if d i = 4 then f 4 else 0) +
            (if d i = 5 then f 5 else 0) + (if d i = 6 then f 6 else 0)) := sum_congr rfl hsplit
      _ = (∑ i ∈ S, if d i = 3 then f 3 else 0) + (∑ i ∈ S, if d i = 4 then f 4 else 0) +
          (∑ i ∈ S, if d i = 5 then f 5 else 0) + (∑ i ∈ S, if d i = 6 then f 6 else 0) := by
            simp only [sum_add_distrib]
      _ = a0 * f 3 + a1 * f 4 + a2 * f 5 + a3 * f 6 := by
            simp only [sum_ite, sum_const_zero, add_zero, sum_const, a0, a1, a2, a3]
            simp only [nsmul_eq_mul, Nat.cast_id]
  refine ⟨?_, ?_, ?_⟩
  · have := h1 (fun _ => 1); simpa [sum_const] using this
  · have := h1 (fun k => k); omega
  · have := h1 (fun k => 31 ^ (k - 3))
    norm_num at this
    omega

theorem le_six_of_sig {α : Type*} [DecidableEq α] {S : Finset α} {d : α → ℕ}
    {P : ℕ} (hp : (∑ i ∈ S, 31 ^ (d i - 3)) = P) (hP : P < 31 ^ 4) :
    ∀ i ∈ S, d i ≤ 6 := by
  intro i hi
  by_contra h
  push Not at h
  have h1 : 31 ^ 4 ≤ 31 ^ (d i - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 31 ^ (d i - 3) ≤ ∑ j ∈ S, 31 ^ (d j - 3) :=
    single_le_sum (f := fun j => 31 ^ (d j - 3)) (fun _ _ => Nat.zero_le _) hi
  omega

theorem decode_unique {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 e0 e1 e2 e3 : ℕ}
    (hc0 : c0 < 31) (hc1 : c1 < 31) (hc2 : c2 < 31)
    (he0 : e0 < 31) (he1 : e1 < 31) (he2 : e2 < 31) (he3 : e3 ≤ 2)
    (hD0 : 3 * c0 + 4 * c1 + 5 * c2 = 2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)))
    (hE0 : 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 = 2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)))
    (hD : 3 * a0 + 4 * a1 + 5 * a2 + 6 * a3 = 2 * (a0 + a1 + a2 + a3 + (b0 + b1 + b2 + b3)))
    (hE : 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 = 2 * (a0 + a1 + a2 + a3 + (b0 + b1 + b2 + b3)))
    (hp : a0 + 31 * a1 + 961 * a2 + 29791 * a3 = c0 + 31 * c1 + 961 * c2)
    (hq : b0 + 31 * b1 + 961 * b2 + 29791 * b3 = e0 + 31 * e1 + 961 * e2 + 29791 * e3) :
    a0 = c0 ∧ a1 = c1 ∧ a2 = c2 ∧ a3 = 0 ∧
    b0 = e0 ∧ b1 = e1 ∧ b2 = e2 ∧ b3 = e3 := by
  have bnd2 : ∀ x y : ℕ, x < 31 → y < 31 → x + 31 * y < 961 := fun x y hx hy => by
    have : 31 * y ≤ 31 * 30 := Nat.mul_le_mul_left 31 (Nat.le_of_lt_succ hy)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hx this) (by decide)
  have bnd3 : ∀ x y z : ℕ, x < 31 → y < 31 → z < 31 → x + 31 * y + 961 * z < 29791 := fun x y z hx hy hz => by
    have h1 := bnd2 x y hx hy
    have h2 : 961 * z ≤ 961 * 30 := Nat.mul_le_mul_left 961 (Nat.le_of_lt_succ hz)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) (by decide)
  have step_le : ∀ {K x y R : ℕ}, R < K → K * x ≤ R + K * y → x ≤ y := by
    intro K x y R hR hle
    have hlt : K * x < K * (y + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.lt_of_le_of_lt hle (by rw [Nat.add_comm R]; exact Nat.add_lt_add_left hR (K * y))
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
  have ha3 : a3 = 0 := by
    have h1 : 29791 * a3 ≤ c0 + 31 * c1 + 961 * c2 + 29791 * 0 := by
      rw [Nat.mul_zero, Nat.add_zero, ← hp]; exact Nat.le_add_left _ _
    exact Nat.eq_zero_of_le_zero (step_le (bnd3 c0 c1 c2 hc0 hc1 hc2) h1)
  subst ha3
  rw [Nat.mul_zero, Nat.add_zero] at hp
  rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at hD
  rw [Nat.add_zero] at hE
  have ha2 : a2 ≤ c2 := step_le (bnd2 c0 c1 hc0 hc1) (by rw [← hp]; exact Nat.le_add_left _ _)
  obtain ⟨t2, ht2⟩ : ∃ t2, a2 + t2 = c2 := ⟨c2 - a2, Nat.add_sub_of_le ha2⟩
  have hp1 : a0 + 31 * a1 = c0 + 31 * (c1 + 31 * t2) := by
    rw [← ht2] at hp
    refine Nat.add_right_cancel (m := 961 * a2) ?_
    calc a0 + 31 * a1 + 961 * a2 = c0 + 31 * c1 + 961 * (a2 + t2) := hp
      _ = (c0 + 31 * (c1 + 31 * t2)) + 961 * a2 := by
        rw [Nat.mul_add 961 a2 t2, Nat.mul_add 31 c1 (31 * t2), ← Nat.mul_assoc]
        simp only [show 31 * 31 = 961 by decide]; ac_rfl
  have ha1 : a1 ≤ c1 + 31 * t2 := step_le hc0 (by rw [← hp1]; exact Nat.le_add_left _ _)
  obtain ⟨t1, ht1⟩ : ∃ t1, a1 + t1 = c1 + 31 * t2 := ⟨c1 + 31 * t2 - a1, Nat.add_sub_of_le ha1⟩
  have ha0 : a0 = c0 + 31 * t1 := by
    rw [← ht1] at hp1
    refine Nat.add_right_cancel (m := 31 * a1) ?_
    calc a0 + 31 * a1 = c0 + 31 * (a1 + t1) := hp1
      _ = (c0 + 31 * t1) + 31 * a1 := by rw [Nat.mul_add]; ac_rfl
  have hb3 : b3 ≤ e3 := step_le (bnd3 e0 e1 e2 he0 he1 he2) (by rw [← hq]; exact Nat.le_add_left _ _)
  obtain ⟨u3, hu3⟩ : ∃ u3, b3 + u3 = e3 := ⟨e3 - b3, Nat.add_sub_of_le hb3⟩
  have hq1 : b0 + 31 * b1 + 961 * b2 = e0 + 31 * e1 + 961 * (e2 + 31 * u3) := by
    rw [← hu3] at hq
    refine Nat.add_right_cancel (m := 29791 * b3) ?_
    calc b0 + 31 * b1 + 961 * b2 + 29791 * b3 = e0 + 31 * e1 + 961 * e2 + 29791 * (b3 + u3) := hq
      _ = (e0 + 31 * e1 + 961 * (e2 + 31 * u3)) + 29791 * b3 := by
        rw [Nat.mul_add 29791 b3 u3, Nat.mul_add 961 e2 (31 * u3), ← Nat.mul_assoc]
        simp only [show 961 * 31 = 29791 by decide]; ac_rfl
  have hb2 : b2 ≤ e2 + 31 * u3 := step_le (bnd2 e0 e1 he0 he1) (by rw [← hq1]; exact Nat.le_add_left _ _)
  obtain ⟨u2, hu2⟩ : ∃ u2, b2 + u2 = e2 + 31 * u3 := ⟨e2 + 31 * u3 - b2, Nat.add_sub_of_le hb2⟩
  have hq2 : b0 + 31 * b1 = e0 + 31 * (e1 + 31 * u2) := by
    rw [← hu2] at hq1
    refine Nat.add_right_cancel (m := 961 * b2) ?_
    calc b0 + 31 * b1 + 961 * b2 = e0 + 31 * e1 + 961 * (b2 + u2) := hq1
      _ = (e0 + 31 * (e1 + 31 * u2)) + 961 * b2 := by
        rw [Nat.mul_add 961 b2 u2, Nat.mul_add 31 e1 (31 * u2), ← Nat.mul_assoc]
        simp only [show 31 * 31 = 961 by decide]; ac_rfl
  have hb1 : b1 ≤ e1 + 31 * u2 := step_le he0 (by rw [← hq2]; exact Nat.le_add_left _ _)
  obtain ⟨u1, hu1⟩ : ∃ u1, b1 + u1 = e1 + 31 * u2 := ⟨e1 + 31 * u2 - b1, Nat.add_sub_of_le hb1⟩
  have hb0 : b0 = e0 + 31 * u1 := by
    rw [← hu1] at hq2
    refine Nat.add_right_cancel (m := 31 * b1) ?_
    calc b0 + 31 * b1 = e0 + 31 * (b1 + u1) := hq2
      _ = (e0 + 31 * u1) + 31 * b1 := by rw [Nat.mul_add]; ac_rfl
  have hsA : a0 + a1 + a2 = c0 + c1 + c2 + (30 * t1 + 30 * t2) := by
    refine Nat.add_right_cancel (m := t1 + t2) ?_
    have hlin : (30 * t1 + 30 * t2) + (t1 + t2) = 31 * t1 + 31 * t2 := by
      have : ∀ x : ℕ, 30 * x + x = 31 * x := fun x => by
        rw [← Nat.add_one_mul]
      calc (30 * t1 + 30 * t2) + (t1 + t2) = (30 * t1 + t1) + (30 * t2 + t2) := by ac_rfl
        _ = 31 * t1 + 31 * t2 := by rw [this t1, this t2]
    rw [Nat.add_assoc (c0 + c1 + c2), hlin]
    calc a0 + a1 + a2 + (t1 + t2) = a0 + (a1 + t1) + (a2 + t2) := by ac_rfl
      _ = (c0 + 31 * t1) + (c1 + 31 * t2) + c2 := by rw [ha0, ht1, ht2]
      _ = c0 + c1 + c2 + (31 * t1 + 31 * t2) := by ac_rfl
  have hdA : 3 * a0 + 4 * a1 + 5 * a2 = 3 * c0 + 4 * c1 + 5 * c2 + (89 * t1 + 119 * t2) := by
    refine Nat.add_right_cancel (m := 4 * t1 + 5 * t2) ?_
    have h1 : (89 * t1 + 119 * t2) + (4 * t1 + 5 * t2) = 3 * (31 * t1) + 4 * (31 * t2) := by
      calc (89 * t1 + 119 * t2) + (4 * t1 + 5 * t2)
          = (89 + 4) * t1 + (119 + 5) * t2 := by simp only [Nat.add_mul]; ac_rfl
        _ = 3 * (31 * t1) + 4 * (31 * t2) := by simp only [← Nat.mul_assoc]
    rw [Nat.add_assoc (3 * c0 + 4 * c1 + 5 * c2), h1]
    calc 3 * a0 + 4 * a1 + 5 * a2 + (4 * t1 + 5 * t2)
        = 3 * a0 + 4 * (a1 + t1) + 5 * (a2 + t2) := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      _ = 3 * (c0 + 31 * t1) + 4 * (c1 + 31 * t2) + 5 * c2 := by rw [ha0, ht1, ht2]
      _ = 3 * c0 + 4 * c1 + 5 * c2 + (3 * (31 * t1) + 4 * (31 * t2)) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
  have hsB : b0 + b1 + b2 + b3 = e0 + e1 + e2 + e3 + (30 * u1 + 30 * u2 + 30 * u3) := by
    refine Nat.add_right_cancel (m := u1 + u2 + u3) ?_
    have : ∀ x : ℕ, 30 * x + x = 31 * x := fun x => by rw [← Nat.add_one_mul]
    have hlin : (30 * u1 + 30 * u2 + 30 * u3) + (u1 + u2 + u3) = 31 * u1 + 31 * u2 + 31 * u3 := by
      calc (30 * u1 + 30 * u2 + 30 * u3) + (u1 + u2 + u3)
          = (30 * u1 + u1) + (30 * u2 + u2) + (30 * u3 + u3) := by ac_rfl
        _ = 31 * u1 + 31 * u2 + 31 * u3 := by rw [this u1, this u2, this u3]
    rw [Nat.add_assoc (e0 + e1 + e2 + e3), hlin]
    calc b0 + b1 + b2 + b3 + (u1 + u2 + u3)
        = b0 + (b1 + u1) + (b2 + u2) + (b3 + u3) := by ac_rfl
      _ = (e0 + 31 * u1) + (e1 + 31 * u2) + (e2 + 31 * u3) + e3 := by rw [hb0, hu1, hu2, hu3]
      _ = e0 + e1 + e2 + e3 + (31 * u1 + 31 * u2 + 31 * u3) := by ac_rfl
  have hdB : 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 =
      3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (89 * u1 + 119 * u2 + 149 * u3) := by
    refine Nat.add_right_cancel (m := 4 * u1 + 5 * u2 + 6 * u3) ?_
    have h1 : (89 * u1 + 119 * u2 + 149 * u3) + (4 * u1 + 5 * u2 + 6 * u3) =
        3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3) := by
      calc (89 * u1 + 119 * u2 + 149 * u3) + (4 * u1 + 5 * u2 + 6 * u3)
          = (89 + 4) * u1 + (119 + 5) * u2 + (149 + 6) * u3 := by simp only [Nat.add_mul]; ac_rfl
        _ = 3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3) := by simp only [← Nat.mul_assoc]
    rw [Nat.add_assoc (3 * e0 + 4 * e1 + 5 * e2 + 6 * e3), h1]
    calc 3 * b0 + 4 * b1 + 5 * b2 + 6 * b3 + (4 * u1 + 5 * u2 + 6 * u3)
        = 3 * b0 + 4 * (b1 + u1) + 5 * (b2 + u2) + 6 * (b3 + u3) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ = 3 * (e0 + 31 * u1) + 4 * (e1 + 31 * u2) + 5 * (e2 + 31 * u3) + 6 * e3 := by
          rw [hb0, hu1, hu2, hu3]
      _ = 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (3 * (31 * u1) + 4 * (31 * u2) + 5 * (31 * u3)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
  have hr1 : 29 * t1 + 59 * t2 = 60 * u1 + 60 * u2 + 60 * u3 := by
    rw [hdA, hsA, hsB] at hD
    have heq : 3 * c0 + 4 * c1 + 5 * c2 + (89 * t1 + 119 * t2) =
        2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)) + (60 * t1 + 60 * t2 + (60 * u1 + 60 * u2 + 60 * u3)) := by
      rw [hD]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      ac_rfl
    rw [hD0] at heq
    have hcan := Nat.add_left_cancel heq
    refine Nat.add_right_cancel (m := 60 * t1 + 60 * t2) ?_
    calc (29 * t1 + 59 * t2) + (60 * t1 + 60 * t2)
        = (29 + 60) * t1 + (59 + 60) * t2 := by simp only [Nat.add_mul]; ac_rfl
      _ = 89 * t1 + 119 * t2 := rfl
      _ = 60 * t1 + 60 * t2 + (60 * u1 + 60 * u2 + 60 * u3) := hcan
      _ = (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := Nat.add_comm _ _
  have hr2 : 29 * u1 + 59 * u2 + 89 * u3 = 60 * t1 + 60 * t2 := by
    rw [hdB, hsA, hsB] at hE
    have heq : 3 * e0 + 4 * e1 + 5 * e2 + 6 * e3 + (89 * u1 + 119 * u2 + 149 * u3) =
        2 * (c0 + c1 + c2 + (e0 + e1 + e2 + e3)) + (60 * u1 + 60 * u2 + 60 * u3 + (60 * t1 + 60 * t2)) := by
      rw [hE]
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      ac_rfl
    rw [hE0] at heq
    have hcan := Nat.add_left_cancel heq
    refine Nat.add_right_cancel (m := 60 * u1 + 60 * u2 + 60 * u3) ?_
    calc (29 * u1 + 59 * u2 + 89 * u3) + (60 * u1 + 60 * u2 + 60 * u3)
        = (29 + 60) * u1 + (59 + 60) * u2 + (89 + 60) * u3 := by simp only [Nat.add_mul]; ac_rfl
      _ = 89 * u1 + 119 * u2 + 149 * u3 := rfl
      _ = 60 * u1 + 60 * u2 + 60 * u3 + (60 * t1 + 60 * t2) := hcan
      _ = (60 * t1 + 60 * t2) + (60 * u1 + 60 * u2 + 60 * u3) := Nat.add_comm _ _
  have hsm' : 31 * t1 + 31 * u1 + t2 + u2 = 29 * u3 := by
    have hadd : (29 * t1 + 59 * t2) + (29 * u1 + 59 * u2 + 89 * u3) =
        (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := by rw [hr1, hr2]
    refine Nat.add_left_cancel (n := 29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) ?_
    calc (29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) + (31 * t1 + 31 * u1 + t2 + u2)
        = (29 + 31) * t1 + (59 + 1) * t2 + (29 + 31) * u1 + (59 + 1) * u2 + 60 * u3 := by
          simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = (60 * u1 + 60 * u2 + 60 * u3) + (60 * t1 + 60 * t2) := by
          simp only [show 29 + 31 = 60 from rfl]; ac_rfl
      _ = (29 * t1 + 59 * t2) + (29 * u1 + 59 * u2 + 89 * u3) := hadd.symm
      _ = (29 * t1 + 59 * t2 + 29 * u1 + 59 * u2 + 60 * u3) + 29 * u3 := by
          have : 89 * u3 = 60 * u3 + 29 * u3 := by rw [← Nat.add_mul]
          rw [this]; ac_rfl
  have hu3_le : u3 ≤ 2 := Nat.le_trans (by rw [← hu3]; exact Nat.le_add_left _ _) he3
  have hu3c : u3 = 0 ∨ u3 = 1 ∨ u3 = 2 := by
    cases u3 with
    | zero => exact Or.inl rfl
    | succ k => cases k with
      | zero => exact Or.inr (Or.inl rfl)
      | succ m => cases m with
        | zero => exact Or.inr (Or.inr rfl)
        | succ r => exact False.elim (Nat.not_succ_le_zero r (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hu3_le)))
  have h119_mod : ∀ (t k : ℕ), 119 * t = k → k % 119 ≠ 0 → False := fun t k h hm => by
    have := congrArg (· % 119) h
    rw [Nat.mul_mod_right] at this
    exact hm this.symm
  rcases hu3c with rfl | rfl | rfl
  · simp only [Nat.mul_zero] at hsm'
    have ht1z : t1 = 0 := by cases t1 with | zero => rfl | succ k => simp [Nat.mul_succ] at hsm'
    have hu1z : u1 = 0 := by cases u1 with | zero => rfl | succ k => simp [Nat.mul_succ] at hsm'
    subst ht1z; subst hu1z
    simp only [Nat.mul_zero, Nat.zero_add] at hsm'
    have ht2z : t2 = 0 := Nat.eq_zero_of_add_eq_zero_right hsm'
    have hu2z : u2 = 0 := Nat.eq_zero_of_add_eq_zero_left hsm'
    subst ht2z; subst hu2z
    simp only [Nat.mul_zero, Nat.add_zero] at ht2 ht1 ha0 hu3 hu2 hu1 hb0
    exact ⟨ha0, ht1, ht2, rfl, hb0, hu1, hu2, hu3⟩
  · have ht1z : t1 = 0 := by
      cases t1 with
      | zero => rfl
      | succ k =>
        have : 31 ≤ 31 * (k + 1) + 31 * u1 + t2 + u2 := by
          rw [Nat.mul_succ]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rw [hsm'] at this; exact False.elim ((by decide : ¬ 31 ≤ 29 * 1) this)
    have hu1z : u1 = 0 := by
      cases u1 with
      | zero => rfl
      | succ k =>
        have : 31 ≤ 31 * t1 + 31 * (k + 1) + t2 + u2 := by
          rw [Nat.mul_succ]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rw [hsm'] at this; exact False.elim ((by decide : ¬ 31 ≤ 29 * 1) this)
    subst ht1z; subst hu1z
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one] at hsm' hr1
    refine False.elim (h119_mod t2 1800 ?_ (by decide))
    calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
      _ = (60 * u2 + 60) + 60 * t2 := by rw [hr1]
      _ = 60 * (t2 + u2) + 60 := by rw [Nat.mul_add]; ac_rfl
      _ = 1800 := by rw [hsm']
  · have htu : t1 + u1 ≤ 1 := by
      refine step_le (K := 31) (R := 30) (by decide) ?_
      rw [Nat.mul_add]
      have : 31 * t1 + 31 * u1 ≤ 29 * 2 := by rw [← hsm']; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact Nat.le_trans this (by decide)
    have hcases : (t1 = 0 ∧ u1 = 0) ∨ (t1 = 1 ∧ u1 = 0) ∨ (t1 = 0 ∧ u1 = 1) := by
      have aux : ∀ x y : ℕ, x + y ≤ 1 → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
        intro x y h
        by_cases hx : x = 0
        · subst hx; rw [Nat.zero_add] at h
          by_cases hy : y = 0
          · exact Or.inl ⟨rfl, hy⟩
          · have hy1 : y = 1 := Nat.le_antisymm h (Nat.pos_of_ne_zero hy)
            exact Or.inr (Or.inr ⟨rfl, hy1⟩)
        · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
          have hyz : y = 0 := by
            have : 1 + y ≤ 1 + 0 := Nat.le_trans (Nat.add_le_add_right hx1 y) h
            exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left this)
          subst hyz; rw [Nat.add_zero] at h
          exact Or.inr (Or.inl ⟨Nat.le_antisymm h hx1, rfl⟩)
      exact aux t1 u1 htu
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.mul_zero, Nat.zero_add] at hsm' hr1
      refine False.elim (h119_mod t2 3600 ?_ (by decide))
      calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
        _ = (60 * u2 + 60 * 2) + 60 * t2 := by rw [hr1]
        _ = 60 * (t2 + u2) + 120 := by rw [Nat.mul_add 60 t2 u2, show 60 * 2 = 120 from rfl]; ac_rfl
        _ = 3600 := by rw [hsm']
    · simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hsm' hr1
      have htu2 : t2 + u2 = 27 := Nat.add_left_cancel (n := 31) (by rw [← Nat.add_assoc, hsm'])
      refine False.elim (h119_mod t2 1711 ?_ (by decide))
      refine Nat.add_left_cancel (n := 29) ?_
      calc 29 + 119 * t2 = 29 + (59 * t2 + 60 * t2) := by rw [← Nat.add_mul]
        _ = (29 + 59 * t2) + 60 * t2 := (Nat.add_assoc _ _ _).symm
        _ = (60 * u2 + 60 * 2) + 60 * t2 := by rw [hr1, Nat.zero_add]
        _ = 60 * (t2 + u2) + 120 := by rw [Nat.mul_add 60 t2 u2, show 60 * 2 = 120 from rfl]; ac_rfl
        _ = 29 + 1711 := by rw [htu2]
    · simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] at hsm' hr1
      have htu2 : t2 + u2 = 27 := Nat.add_left_cancel (n := 31) (by rw [← Nat.add_assoc, hsm'])
      refine False.elim (h119_mod t2 1800 ?_ (by decide))
      calc 119 * t2 = 59 * t2 + 60 * t2 := by rw [← Nat.add_mul]
        _ = (60 + 60 * u2 + 120) + 60 * t2 := by rw [hr1, show 60 * 2 = 120 from rfl]
        _ = (60 + 120) + (60 * t2 + 60 * u2) := by ac_rfl
        _ = 180 + 60 * (t2 + u2) := by rw [Nat.mul_add]
        _ = 1800 := by rw [htu2]

private theorem equiv_of_counts {α : Type*} [DecidableEq α] (S : Finset α) (d : α → ℕ)
    {c0 c1 c2 c3 : ℕ}
    (hlo : ∀ i ∈ S, 3 ≤ d i) (hhi : ∀ i ∈ S, d i ≤ 6)
    (h0 : (S.filter fun i => d i = 3).card = c0)
    (h1 : (S.filter fun i => d i = 4).card = c1)
    (h2 : (S.filter fun i => d i = 5).card = c2)
    (h3 : (S.filter fun i => d i = 6).card = c3) :
    ∃ e : Fin (c0 + c1 + c2 + c3) ≃ S, ∀ i, d (e i).1 = bucketDeg c0 c1 c2 c3 i := by
  let s0 := S.filter fun i => d i = 3
  let s1 := S.filter fun i => d i = 4
  let s2 := S.filter fun i => d i = 5
  let s3 := S.filter fun i => d i = 6
  let e0 : Fin c0 ≃ s0 := (s0.equivFin.trans (finCongr h0)).symm
  let e1 : Fin c1 ≃ s1 := (s1.equivFin.trans (finCongr h1)).symm
  let e2 : Fin c2 ≃ s2 := (s2.equivFin.trans (finCongr h2)).symm
  let e3 : Fin c3 ≃ s3 := (s3.equivFin.trans (finCongr h3)).symm
  let f : Fin (c0 + c1 + c2 + c3) → S := fun i =>
    if hi0 : i.1 < c0 then
      ⟨(e0 ⟨i.1, hi0⟩).1, (mem_filter.mp (e0 ⟨i.1, hi0⟩).2).1⟩
    else if hi1 : i.1 < c0 + c1 then
      ⟨(e1 ⟨i.1 - c0, by omega⟩).1, (mem_filter.mp (e1 ⟨i.1 - c0, by omega⟩).2).1⟩
    else if hi2 : i.1 < c0 + c1 + c2 then
      ⟨(e2 ⟨i.1 - (c0 + c1), by omega⟩).1, (mem_filter.mp (e2 ⟨i.1 - (c0 + c1), by omega⟩).2).1⟩
    else
      ⟨(e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).1, (mem_filter.mp (e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).2).1⟩
  have hdeg : ∀ i, d (f i).1 = bucketDeg c0 c1 c2 c3 i := by
    intro i
    simp only [f, bucketDeg]
    split_ifs with hi0 hi1 hi2
    · exact (mem_filter.mp (e0 ⟨i.1, hi0⟩).2).2
    · exact (mem_filter.mp (e1 ⟨i.1 - c0, by omega⟩).2).2
    · exact (mem_filter.mp (e2 ⟨i.1 - (c0 + c1), by omega⟩).2).2
    · exact (mem_filter.mp (e3 ⟨i.1 - (c0 + c1 + c2), by omega⟩).2).2
  have hinj : Function.Injective f := by
    intro i j hij
    have hd : bucketDeg c0 c1 c2 c3 i = bucketDeg c0 c1 c2 c3 j := by
      rw [← hdeg i, ← hdeg j, hij]
    have hval := congrArg Subtype.val hij
    simp only [f] at hval
    simp only [bucketDeg] at hd
    by_cases hi0 : i.1 < c0
    · by_cases hj0 : j.1 < c0
      · simp only [hi0, hj0, dif_pos] at hval
        exact Fin.ext (congrArg (fun z : Fin c0 => z.1) (e0.injective (Subtype.ext hval)))
      · simp only [hi0, hj0, if_true, if_false] at hd; split_ifs at hd <;> omega
    · by_cases hi1 : i.1 < c0 + c1
      · by_cases hj0 : j.1 < c0
        · simp only [hi0, hi1, hj0, if_true, if_false] at hd; omega
        · by_cases hj1 : j.1 < c0 + c1
          · simp only [hi0, hi1, hj0, hj1, dif_pos, dif_neg, not_false_eq_true] at hval
            have := congrArg Fin.val (e1.injective (Subtype.ext hval))
            simp only at this; exact Fin.ext (by omega)
          · simp only [hi0, hi1, hj0, hj1, if_true, if_false] at hd; split_ifs at hd <;> omega
      · by_cases hi2 : i.1 < c0 + c1 + c2
        · by_cases hj0 : j.1 < c0
          · simp only [hi0, hi1, hi2, hj0, if_true, if_false] at hd; omega
          · by_cases hj1 : j.1 < c0 + c1
            · simp only [hi0, hi1, hi2, hj0, hj1, if_true, if_false] at hd; omega
            · by_cases hj2 : j.1 < c0 + c1 + c2
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, dif_pos, dif_neg, not_false_eq_true] at hval
                have := congrArg Fin.val (e2.injective (Subtype.ext hval))
                simp only at this; exact Fin.ext (by omega)
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, if_true, if_false] at hd; omega
        · by_cases hj0 : j.1 < c0
          · simp only [hi0, hi1, hi2, hj0, if_true, if_false] at hd; omega
          · by_cases hj1 : j.1 < c0 + c1
            · simp only [hi0, hi1, hi2, hj0, hj1, if_true, if_false] at hd; omega
            · by_cases hj2 : j.1 < c0 + c1 + c2
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, if_true, if_false] at hd; omega
              · simp only [hi0, hi1, hi2, hj0, hj1, hj2, dif_neg, not_false_eq_true] at hval
                have := congrArg Fin.val (e3.injective (Subtype.ext hval))
                simp only at this; exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin (c0 + c1 + c2 + c3)) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have hp := (sum_partition_3456 S d hlo hhi).1
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), hdeg⟩

-- Tiny O(e) combinatorial map checker: ZERO xor, ZERO shiftLeft, ZERO nested matrix checks!
private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allLt n f && f n

private theorem allLt_spec : ∀ {n : ℕ} {f : ℕ → Bool},
    allLt n f = true → ∀ i, i < n → f i = true
  | 0, _, _, _, hi => by omega
  | n + 1, f, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact allLt_spec h.1 i hlt
    · exact h.2

private def sigmaAt (vOff dTar vert : List ℕ) (h : ℕ) : ℕ :=
  let i := vert.getD h 0
  let o := vOff.getD i 0
  if h + 1 < o + dTar.getD i 0 then h + 1 else o

private def sigmaInvAt (vOff dTar vert : List ℕ) (h : ℕ) : ℕ :=
  let i := vert.getD h 0
  let o := vOff.getD i 0
  if o < h then h - 1 else o + dTar.getD i 0 - 1

private def checkMap (e n m : ℕ)
    (dTar tTar vOff fOff alpha vert face fOrd fDart : List ℕ)
    (edges : List (ℕ × ℕ)) (eIdx eSide vDist vPar : List ℕ)
    (x y u v hxy huv : ℕ) : Bool :=
  let n2 := 2 * e
  decide (0 < n) &&
  allLt n (fun i =>
    let o := vOff.getD i 0
    let d := dTar.getD i 0
    decide (0 < d) &&
    allLt d (fun r => decide (o + r < n2) && decide (vert.getD (o + r) 0 = i))) &&
  allLt m (fun j =>
    let o := fOff.getD j 0
    let t := tTar.getD j 0
    decide (0 < t) &&
    allLt t (fun r =>
      let h := fDart.getD (o + r) 0
      decide (h < n2) && decide (face.getD h 0 = j) && decide (fOrd.getD h 0 = r))) &&
  allLt e (fun k =>
    let p := edges.getD k (0, 0)
    decide (p.1 < n2) && decide (p.2 < n2) &&
    decide (alpha.getD p.1 0 = p.2) && decide (alpha.getD p.2 0 = p.1) &&
    decide (eIdx.getD p.1 0 = k) && decide (eSide.getD p.1 0 = 0) &&
    decide (eIdx.getD p.2 0 = k) && decide (eSide.getD p.2 0 = 1)) &&
  allLt n2 (fun h =>
    let i := vert.getD h 0
    let j := face.getD h 0
    let o := vOff.getD i 0
    let d := dTar.getD i 0
    let a := alpha.getD h 0
    let s := sigmaAt vOff dTar vert h
    let ph := sigmaAt vOff dTar vert a
    let k := eIdx.getD h 0
    let p := edges.getD k (0, 0)
    let sd := eSide.getD h 0
    decide (i < n) && decide (j < m) && decide (a < n2) &&
    decide (alpha.getD a 0 = h) &&
    decide (o ≤ h) && decide (h < o + d) &&
    decide (fOrd.getD h 0 < tTar.getD j 0) &&
    decide (fDart.getD (fOff.getD j 0 + fOrd.getD h 0) 0 = h) &&
    decide (face.getD ph 0 = j) &&
    decide (fOrd.getD ph 0 = if fOrd.getD h 0 + 1 < tTar.getD j 0 then fOrd.getD h 0 + 1 else 0) &&
    decide (k < e) && decide ((if sd = 0 then p.1 else p.2) = h) &&
    decide (sd = 0 ∨ sd = 1) &&
    decide (s < n2) && decide (vert.getD s 0 = i)) &&
  allLt n (fun i =>
    if i = 0 then decide (vDist.getD 0 0 = 0)
    else
      let h := vPar.getD i 0
      decide (h < n2) && decide (vert.getD h 0 = i) &&
        decide (vDist.getD (vert.getD (alpha.getD h 0) 0) 0 < vDist.getD i 0)) &&
  decide (hxy < n2) && decide (vert.getD hxy 0 = x) && decide (face.getD hxy 0 = y) &&
  decide (huv < n2) && decide (vert.getD huv 0 = u) && decide (face.getD huv 0 = v)

private theorem frame_of_map {e n m : ℕ}
    {dTar tTar vOff fOff alpha vert face fOrd fDart : List ℕ}
    {edges : List (ℕ × ℕ)} {eIdx eSide vDist vPar : List ℕ}
    {x y u v hxy huv : ℕ}
    (hx : x < n) (hy : y < m) (hu : u < n) (hv : v < m)
    (hchk : checkMap e n m dTar tTar vOff fOff alpha vert face fOrd fDart
      edges eIdx eSide vDist vPar x y u v hxy huv = true) :
    Frame e (fun i => dTar.getD i.1 0) (fun j => tTar.getD j.1 0)
      ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold checkMap at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hVblk⟩, hFblk⟩, hEdg⟩, hDart⟩, hConn⟩, hxy1⟩, hxy2⟩, hxy3⟩, huv1⟩, huv2⟩, huv3⟩ := hchk
  have hVb := allLt_spec hVblk
  have hFb := allLt_spec hFblk
  have hE := allLt_spec hEdg
  have hD := allLt_spec hDart
  have hC := allLt_spec hConn
  -- Extract pointwise dart facts
  have hd_spec : ∀ h, h < 2 * e →
      vert.getD h 0 < n ∧ face.getD h 0 < m ∧ alpha.getD h 0 < 2 * e ∧
      alpha.getD (alpha.getD h 0) 0 = h ∧
      vOff.getD (vert.getD h 0) 0 ≤ h ∧ h < vOff.getD (vert.getD h 0) 0 + dTar.getD (vert.getD h 0) 0 ∧
      fOrd.getD h 0 < tTar.getD (face.getD h 0) 0 ∧
      fDart.getD (fOff.getD (face.getD h 0) 0 + fOrd.getD h 0) 0 = h ∧
      face.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = face.getD h 0 ∧
      fOrd.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 =
        (if fOrd.getD h 0 + 1 < tTar.getD (face.getD h 0) 0 then fOrd.getD h 0 + 1 else 0) ∧
      eIdx.getD h 0 < e ∧
      (if eSide.getD h 0 = 0 then (edges.getD (eIdx.getD h 0) (0, 0)).1
       else (edges.getD (eIdx.getD h 0) (0, 0)).2) = h ∧
      (eSide.getD h 0 = 0 ∨ eSide.getD h 0 = 1) ∧
      sigmaAt vOff dTar vert h < 2 * e ∧
      vert.getD (sigmaAt vOff dTar vert h) 0 = vert.getD h 0 := by
    intro h hh
    have := hD h hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  have he_spec : ∀ k, k < e →
      (edges.getD k (0, 0)).1 < 2 * e ∧ (edges.getD k (0, 0)).2 < 2 * e ∧
      alpha.getD (edges.getD k (0, 0)).1 0 = (edges.getD k (0, 0)).2 ∧
      alpha.getD (edges.getD k (0, 0)).2 0 = (edges.getD k (0, 0)).1 ∧
      eIdx.getD (edges.getD k (0, 0)).1 0 = k ∧ eSide.getD (edges.getD k (0, 0)).1 0 = 0 ∧
      eIdx.getD (edges.getD k (0, 0)).2 0 = k ∧ eSide.getD (edges.getD k (0, 0)).2 0 = 1 := by
    intro k hk
    have := hE k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have hv_pos : ∀ i, i < n → 0 < dTar.getD i 0 := fun i hi => by
    have := hVb i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hv_elem : ∀ i r, i < n → r < dTar.getD i 0 →
      vOff.getD i 0 + r < 2 * e ∧ vert.getD (vOff.getD i 0 + r) 0 = i := fun i r hi hr => by
    have := hVb i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have := allLt_spec this.2 r hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hf_pos : ∀ j, j < m → 0 < tTar.getD j 0 := fun j hj => by
    have := hFb j hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hf_elem : ∀ j r, j < m → r < tTar.getD j 0 →
      fDart.getD (fOff.getD j 0 + r) 0 < 2 * e ∧
      face.getD (fDart.getD (fOff.getD j 0 + r) 0) 0 = j ∧
      fOrd.getD (fDart.getD (fOff.getD j 0 + r) 0) 0 = r := fun j r hj hr => by
    have := hFb j hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have := allLt_spec this.2 r hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- Define dart maps
  let dartN (k : Fin e) (b : Bool) : ℕ :=
    if b then (edges.getD k.1 (0, 0)).2 else (edges.getD k.1 (0, 0)).1
  have dart_lt : ∀ k b, dartN k b < 2 * e := fun k b => by
    cases b; exact (he_spec k.1 k.2).1; exact (he_spec k.1 k.2).2.1
  let dart (k : Fin e) (b : Bool) : Fin (2 * e) := ⟨dartN k b, dart_lt k b⟩
  let undart (h : Fin (2 * e)) : Fin e × Bool :=
    (⟨eIdx.getD h.1 0, (hd_spec h.1 h.2).2.2.2.2.2.2.2.2.2.2.1⟩, decide (eSide.getD h.1 0 = 1))
  have hdu : ∀ h : Fin (2 * e), dart (undart h).1 (undart h).2 = h := fun h => by
    have sp := hd_spec h.1 h.2
    apply Fin.ext
    dsimp [dart, dartN, undart]
    have hs := sp.2.2.2.2.2.2.2.2.2.2.2.1
    rcases sp.2.2.2.2.2.2.2.2.2.2.2.2.1 with hs0 | hs1
    · rw [hs0, if_pos rfl] at hs; simp only [hs0]; exact hs
    · rw [hs1, if_neg (by decide)] at hs; simp only [hs1]; exact hs
  have hud : ∀ (k : Fin e) (b : Bool), undart (dart k b) = (k, b) := fun k b => by
    have sp := he_spec k.1 k.2
    cases b
    · have h5 : eIdx.getD (edges.getD k.1 (0, 0)).1 0 = k.1 := sp.2.2.2.2.1
      have h6 : eSide.getD (edges.getD k.1 (0, 0)).1 0 = 0 := sp.2.2.2.2.2.1
      exact Prod.ext (Fin.ext h5) (by change decide (eSide.getD (edges.getD k.1 (0, 0)).1 0 = 1) = false; rw [h6]; rfl)
    · have h7 : eIdx.getD (edges.getD k.1 (0, 0)).2 0 = k.1 := sp.2.2.2.2.2.2.1
      have h8 : eSide.getD (edges.getD k.1 (0, 0)).2 0 = 1 := sp.2.2.2.2.2.2.2
      exact Prod.ext (Fin.ext h7) (by change decide (eSide.getD (edges.getD k.1 (0, 0)).2 0 = 1) = true; rw [h8]; rfl)
  have halpha_dart : ∀ (k : Fin e) (b : Bool), alpha.getD (dartN k b) 0 = dartN k (!b) := fun k b => by
    have sp := he_spec k.1 k.2
    cases b
    · exact sp.2.2.1
    · exact sp.2.2.2.1
  have h_eq : ∀ (k : Fin e) (b : Bool), vert.getD (dartN k b) 0 < n := fun k b => (hd_spec _ (dart_lt k b)).1
  let V : Fin e → Bool → Fin n := fun k b => ⟨vert.getD (dartN k b) 0, h_eq k b⟩
  let F : Fin e → Bool → Fin m := fun k c => ⟨face.getD (dartN k c) 0, (hd_spec _ (dart_lt k c)).2.1⟩
  -- Sigma / SigmaInv properties
  have hsig_inv : ∀ h, h < 2 * e → sigmaInvAt vOff dTar vert (sigmaAt vOff dTar vert h) = h := by
    intro h hh
    have sp := hd_spec h hh
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    have hv : vert.getD (sigmaAt vOff dTar vert h) 0 = vert.getD h 0 := sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [sigmaInvAt]
    rw [hv]
    dsimp only [sigmaAt]
    split_ifs <;> omega
  have hsigInv_bd : ∀ h, h < 2 * e →
      sigmaInvAt vOff dTar vert h < 2 * e ∧ vert.getD (sigmaInvAt vOff dTar vert h) 0 = vert.getD h 0 := by
    intro h hh
    have sp := hd_spec h hh
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    have hvi := sp.1
    have hdp := hv_pos _ hvi
    dsimp only [sigmaInvAt]
    split_ifs with hlt
    · have := hv_elem _ (h - 1 - vOff.getD (vert.getD h 0) 0) hvi (by omega)
      have heq : vOff.getD (vert.getD h 0) 0 + (h - 1 - vOff.getD (vert.getD h 0) 0) = h - 1 := by omega
      rw [heq] at this; exact this
    · have := hv_elem _ (dTar.getD (vert.getD h 0) 0 - 1) hvi (by omega)
      have heq : vOff.getD (vert.getD h 0) 0 + (dTar.getD (vert.getD h 0) 0 - 1) =
          vOff.getD (vert.getD h 0) 0 + dTar.getD (vert.getD h 0) 0 - 1 := by omega
      rw [heq] at this; exact this
  have hinv_sig : ∀ h, h < 2 * e → sigmaAt vOff dTar vert (sigmaInvAt vOff dTar vert h) = h := by
    intro h hh
    have sp := hd_spec h hh
    have hv := (hsigInv_bd h hh).2
    have hlo := sp.2.2.2.2.1
    have hhi := sp.2.2.2.2.2.1
    dsimp only [sigmaAt]
    rw [hv]
    dsimp only [sigmaInvAt]
    split_ifs <;> omega
  have hface_sig : ∀ h, h < 2 * e →
      face.getD (sigmaAt vOff dTar vert h) 0 = face.getD (alpha.getD h 0) 0 := by
    intro h hh
    have sp := hd_spec h hh
    have spa := hd_spec (alpha.getD h 0) sp.2.2.1
    have := spa.2.2.2.2.2.2.2.2.1
    rwa [sp.2.2.2.1] at this
  have hface_alpha_sigInv : ∀ h, h < 2 * e →
      face.getD (alpha.getD (sigmaInvAt vOff dTar vert h) 0) 0 = face.getD h 0 := by
    intro h hh
    have hsi := hsigInv_bd h hh
    have h1 := (hd_spec _ hsi.1).2.2.2.1
    have h2 := hinv_sig h hh
    have h3 := (hd_spec (alpha.getD (sigmaInvAt vOff dTar vert h) 0) (hd_spec _ hsi.1).2.2.1).2.2.2.2.2.2.2.2.1
    rw [h1, h2] at h3
    exact h3.symm
  -- Also phi preserves face:
  have hface_phi : ∀ h, h < 2 * e →
      face.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = face.getD h 0 := fun h hh =>
    (hd_spec h hh).2.2.2.2.2.2.2.2.1
  have hord_phi : ∀ h, h < 2 * e →
      fOrd.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 =
        (if fOrd.getD h 0 + 1 < tTar.getD (face.getD h 0) 0 then fOrd.getD h 0 + 1 else 0) := fun h hh =>
    (hd_spec h hh).2.2.2.2.2.2.2.2.2.1
  have hvert_phi : ∀ h, h < 2 * e →
      vert.getD (sigmaAt vOff dTar vert (alpha.getD h 0)) 0 = vert.getD (alpha.getD h 0) 0 := fun h hh =>
    (hd_spec _ (hd_spec h hh).2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- degV: reverse bijection Fin (dTar[i]) -> filtered edges
    intro i
    have hbij : (univ : Finset (Fin (dTar.getD i.1 0))).card =
        (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card := by
      refine Finset.card_bij
        (fun r _ => undart ⟨vOff.getD i.1 0 + r.1, (hv_elem i.1 r.1 i.2 r.2).1⟩) ?_ ?_ ?_
      · intro r _
        simp only [mem_filter, mem_univ, true_and]
        apply Fin.ext
        change vert.getD (dart (undart _).1 (undart _).2).1 0 = i.1
        rw [hdu]; exact (hv_elem i.1 r.1 i.2 r.2).2
      · intro r1 _ r2 _ heq
        have h1 := congrArg (fun p : Fin e × Bool => (dart p.1 p.2).1) heq
        simp only [hdu] at h1
        exact Fin.ext (by omega)
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        have hsv : vert.getD (dartN s.1 s.2) 0 = i.1 := congrArg Fin.val hs
        have sp := hd_spec (dartN s.1 s.2) (dart_lt s.1 s.2)
        have hlo := sp.2.2.2.2.1; have hhi := sp.2.2.2.2.2.1
        rw [hsv] at hlo hhi
        refine ⟨⟨dartN s.1 s.2 - vOff.getD i.1 0, by omega⟩, mem_univ _, ?_⟩
        have hsum : vOff.getD i.1 0 + (dartN s.1 s.2 - vOff.getD i.1 0) = dartN s.1 s.2 := by omega
        have : (⟨vOff.getD i.1 0 + (dartN s.1 s.2 - vOff.getD i.1 0),
            (hv_elem i.1 (dartN s.1 s.2 - vOff.getD i.1 0) i.2 (by omega)).1⟩ : Fin (2 * e)) =
            dart s.1 s.2 := Fin.ext hsum
        rw [this, hud]
    rw [← hbij, card_univ, Fintype.card_fin]
  · -- degF: reverse bijection Fin (tTar[j]) -> filtered edges
    intro j
    have hbij : (univ : Finset (Fin (tTar.getD j.1 0))).card =
        (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card := by
      refine Finset.card_bij
        (fun r _ => undart ⟨fDart.getD (fOff.getD j.1 0 + r.1) 0, (hf_elem j.1 r.1 j.2 r.2).1⟩) ?_ ?_ ?_
      · intro r _
        simp only [mem_filter, mem_univ, true_and]
        apply Fin.ext
        change face.getD (dart (undart _).1 (undart _).2).1 0 = j.1
        rw [hdu]; exact (hf_elem j.1 r.1 j.2 r.2).2.1
      · intro r1 _ r2 _ heq
        have h1 := congrArg (fun p : Fin e × Bool => (dart p.1 p.2).1) heq
        simp only [hdu] at h1
        have o1 := (hf_elem j.1 r1.1 j.2 r1.2).2.2
        have o2 := (hf_elem j.1 r2.1 j.2 r2.2).2.2
        exact Fin.ext (by rw [← o1, ← o2, h1])
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        have hsf : face.getD (dartN s.1 s.2) 0 = j.1 := congrArg Fin.val hs
        have sp := hd_spec (dartN s.1 s.2) (dart_lt s.1 s.2)
        have ho := sp.2.2.2.2.2.2.1; have hfd := sp.2.2.2.2.2.2.2.1
        rw [hsf] at ho hfd
        refine ⟨⟨fOrd.getD (dartN s.1 s.2) 0, ho⟩, mem_univ _, ?_⟩
        have : (⟨fDart.getD (fOff.getD j.1 0 + fOrd.getD (dartN s.1 s.2) 0) 0,
            (hf_elem j.1 _ j.2 ho).1⟩ : Fin (2 * e)) = dart s.1 s.2 := Fin.ext hfd
        rw [this, hud]
    rw [← hbij, card_univ, Fintype.card_fin]
  · -- even_inc: fixed-point-free involution pairing (h, true) with (sigma h, false)!
    intro i j
    let T := univ.filter fun p : Fin (2 * e) × Bool =>
      vert.getD p.1.1 0 = i.1 ∧ (if p.2 then face.getD (alpha.getD p.1.1 0) 0 else face.getD p.1.1 0) = j.1
    have heq_card : (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card = T.card := by
      refine Finset.card_bij (fun s _ => (dart s.1 s.2.1, xor s.2.1 s.2.2)) ?_ ?_ ?_
      · intro s hs
        rcases s with ⟨k, b, c⟩
        simp only [mem_filter, mem_univ, true_and] at hs
        simp only [T, mem_filter, mem_univ, true_and]
        refine ⟨congrArg Fin.val hs.1, ?_⟩
        have hfj : face.getD (dartN k c) 0 = j.1 := congrArg Fin.val hs.2
        cases b <;> cases c
        · exact hfj
        · change face.getD (alpha.getD (dartN k false) 0) 0 = j.1
          rw [halpha_dart k false]; exact hfj
        · change face.getD (alpha.getD (dartN k true) 0) 0 = j.1
          rw [halpha_dart k true]; exact hfj
        · exact hfj
      · intro s1 _ s2 _ h
        rcases s1 with ⟨k1, b1, c1⟩; rcases s2 with ⟨k2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        have h12 : (k1, b1) = (k2, b2) := by rw [← hud k1 b1, ← hud k2 b2, h.1]
        cases h12
        have hx2 := h.2
        have hc : c1 = c2 := by
          cases b1 <;> cases c1 <;> cases c2 <;> first | rfl | exact False.elim (by cases hx2)
        subst hc; rfl
      · intro p hp
        rcases p with ⟨ph, pb⟩
        simp only [T, mem_filter, mem_univ, true_and] at hp
        have hdu_p : dart (undart ph).1 (undart ph).2 = ph := hdu ph
        have hd0 : dartN (undart ph).1 (undart ph).2 = ph.1 := congrArg Fin.val hdu_p
        refine ⟨((undart ph).1, (undart ph).2, xor (undart ph).2 pb), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Fin.ext (by change vert.getD (dartN (undart ph).1 (undart ph).2) 0 = i.1; rw [hd0]; exact hp.1),
            Fin.ext ?_⟩
          change face.getD (dartN (undart ph).1 (xor (undart ph).2 pb)) 0 = j.1
          cases hb : (undart ph).2 <;> cases pb
          · simp only [Bool.xor_false]; rw [hb] at hd0; rw [hd0]; exact hp.2
          · simp only [Bool.xor_true, Bool.not_false]; rw [hb] at hd0
            change face.getD (dartN (undart ph).1 (!false)) 0 = j.1
            rw [← halpha_dart (undart ph).1 false, hd0]; exact hp.2
          · simp only [Bool.xor_false]; rw [hb] at hd0; rw [hd0]; exact hp.2
          · simp only [Bool.xor_true, Bool.not_true]; rw [hb] at hd0
            change face.getD (dartN (undart ph).1 (!true)) 0 = j.1
            rw [← halpha_dart (undart ph).1 true, hd0]; exact hp.2
        · refine Prod.ext hdu_p ?_
          cases (undart ph).2 <;> cases pb <;> rfl
    rw [heq_card]
    let T1 := T.filter fun p => p.2 = true
    let T0 := T.filter fun p => p.2 = false
    have hsplit : T.card = T1.card + T0.card := by
      have : T0 = T.filter fun p => ¬ (p.2 = true) :=
        Finset.filter_congr (fun p _ => by cases p.2 <;> simp)
      rw [this]; exact (Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p.2 = true)).symm
    have hbij : T1.card = T0.card := by
      refine Finset.card_bij
        (fun p _ => (⟨sigmaAt vOff dTar vert p.1.1, (hd_spec p.1.1 p.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, false)) ?_ ?_ ?_
      · intro p hp
        simp only [T1, T, mem_filter, mem_univ, true_and] at hp
        simp only [T0, T, mem_filter, mem_univ, true_and, and_true]
        refine ⟨?_, ?_⟩
        · rw [(hd_spec p.1.1 p.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hp.1.1
        · rw [hface_sig p.1.1 p.1.2]; simpa [hp.2] using hp.1.2
      · intro p1 hp1 p2 hp2 heq
        simp only [T1, mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        have := congrArg (sigmaInvAt vOff dTar vert) heq.1
        rw [hsig_inv p1.1.1 p1.1.2, hsig_inv p2.1.1 p2.1.2] at this
        exact Prod.ext (Fin.ext this) (hp1.2.trans hp2.2.symm)
      · intro q hq
        simp only [T0, T, mem_filter, mem_univ, true_and] at hq
        have hsi := hsigInv_bd q.1.1 q.1.2
        have hq2 := hq.1.2; rw [hq.2, if_neg (by decide)] at hq2
        refine ⟨(⟨sigmaInvAt vOff dTar vert q.1.1, hsi.1⟩, true), ?_, ?_⟩
        · simp only [T1, T, mem_filter, mem_univ, true_and, if_true, and_true]
          exact ⟨hsi.2.trans hq.1.1, (hface_alpha_sigInv q.1.1 q.1.2).trans hq2⟩
        · exact Prod.ext (Fin.ext (hinv_sig q.1.1 q.1.2)) hq.2.symm
    rw [hsplit, hbij]; exact ⟨T0.card, rfl⟩
  · -- lv: vertex rotation single cycle
    intro g hg
    have hv_step : ∀ (i : Fin n) (r : ℕ) (hr : r < dTar.getD i.1 0),
        g i ⟨face.getD (vOff.getD i.1 0 + r) 0, (hd_spec _ (hv_elem i.1 r i.2 hr).1).2.1⟩ =
        g i ⟨face.getD (vOff.getD i.1 0) 0, (hd_spec _ (hv_elem i.1 0 i.2 (hv_pos i.1 i.2)).1).2.1⟩ := by
      intro i r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : r < dTar.getD i.1 0 := by omega
        have he0 := hv_elem i.1 r i.2 hr'
        have hes : sigmaAt vOff dTar vert (vOff.getD i.1 0 + r) = vOff.getD i.1 0 + (r + 1) := by
          dsimp only [sigmaAt]; rw [he0.2]; split_ifs <;> omega
        have hfl : face.getD (vOff.getD i.1 0 + (r + 1)) 0 =
            face.getD (alpha.getD (vOff.getD i.1 0 + r) 0) 0 := by
          rw [← hes]; exact hface_sig _ he0.1
        let hd0 : Fin (2 * e) := ⟨vOff.getD i.1 0 + r, he0.1⟩
        let u0 := undart hd0
        have hdu0 : dartN u0.1 u0.2 = vOff.getD i.1 0 + r := congrArg Fin.val (hdu hd0)
        have hvi0 : V u0.1 u0.2 = i := Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = i.1; rw [hdu0]; exact he0.2)
        have hflip : g i (F u0.1 u0.2) = g i (F u0.1 (!u0.2)) := by
          cases hb : u0.2
          · rw [← hvi0, hb]; exact hg u0.1 false
          · rw [← hvi0, hb]; exact (hg u0.1 true).symm
        have hF1 : F u0.1 u0.2 = ⟨face.getD (vOff.getD i.1 0 + r) 0, (hd_spec _ he0.1).2.1⟩ :=
          Fin.ext (by change face.getD (dartN u0.1 u0.2) 0 = _; rw [hdu0])
        have hF2 : F u0.1 (!u0.2) = ⟨face.getD (vOff.getD i.1 0 + (r + 1)) 0, (hd_spec _ (hv_elem i.1 (r + 1) i.2 hr).1).2.1⟩ :=
          Fin.ext (by change face.getD (dartN u0.1 (!u0.2)) 0 = face.getD (vOff.getD i.1 0 + (r + 1)) 0; rw [← halpha_dart, hdu0]; exact hfl.symm)
        rw [hF1, hF2] at hflip
        exact hflip.symm.trans (ih hr')
    have hv_any : ∀ (k : Fin e) (b c : Bool),
        g (V k b) (F k c) =
        g (V k b) ⟨face.getD (vOff.getD (V k b).1 0) 0, (hd_spec _ (hv_elem (V k b).1 0 (V k b).2 (hv_pos _ (V k b).2)).1).2.1⟩ := by
      intro k b c
      have hcb : g (V k b) (F k c) = g (V k b) (F k b) := by
        cases b <;> cases c
        · rfl
        · exact (hg k false).symm
        · exact hg k true
        · rfl
      rw [hcb]
      have sp := hd_spec (dartN k b) (dart_lt k b)
      have hlo := sp.2.2.2.2.1; have hhi := sp.2.2.2.2.2.1
      have hvv : (V k b).1 = vert.getD (dartN k b) 0 := rfl
      have h := hv_step (V k b) (dartN k b - vOff.getD (V k b).1 0) (by rw [hvv]; omega)
      have heq : (⟨face.getD (vOff.getD (V k b).1 0 + (dartN k b - vOff.getD (V k b).1 0)) 0,
          (hd_spec _ (hv_elem (V k b).1 _ (V k b).2 (by rw [hvv]; omega)).1).2.1⟩ : Fin m) = F k b :=
        Fin.ext (by change face.getD _ 0 = face.getD (dartN k b) 0; congr 2; rw [hvv]; omega)
      rwa [heq] at h
    intro k b c k' b' c' hV
    rw [hv_any k b c, hv_any k' b' c', hV]
  · -- lf: face rotation single cycle
    intro g hg
    have hf_step : ∀ (j : Fin m) (r : ℕ) (hr : r < tTar.getD j.1 0),
        g ⟨vert.getD (fDart.getD (fOff.getD j.1 0 + r) 0) 0, (hd_spec _ (hf_elem j.1 r j.2 hr).1).1⟩ j =
        g ⟨vert.getD (fDart.getD (fOff.getD j.1 0) 0) 0, (hd_spec _ (hf_elem j.1 0 j.2 (hf_pos j.1 j.2)).1).1⟩ j := by
      intro j r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : r < tTar.getD j.1 0 := by omega
        have he0 := hf_elem j.1 r j.2 hr'
        let h0 := fDart.getD (fOff.getD j.1 0 + r) 0
        let h1 := sigmaAt vOff dTar vert (alpha.getD h0 0)
        have hh1_lt : h1 < 2 * e := (hd_spec _ (hd_spec h0 he0.1).2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hh1_f : face.getD h1 0 = j.1 := (hface_phi h0 he0.1).trans he0.2.1
        have hh1_o : fOrd.getD h1 0 = r + 1 := by
          have := hord_phi h0 he0.1
          rw [he0.2.1, he0.2.2, if_pos hr] at this; exact this
        have hh1_eq : h1 = fDart.getD (fOff.getD j.1 0 + (r + 1)) 0 := by
          have := (hd_spec h1 hh1_lt).2.2.2.2.2.2.2.1
          rw [hh1_f, hh1_o] at this; exact this.symm
        have hv1 : vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0 = vert.getD (alpha.getD h0 0) 0 := by
          rw [← hh1_eq]; exact hvert_phi h0 he0.1
        let hd0 : Fin (2 * e) := ⟨h0, he0.1⟩
        let u0 := undart hd0
        have hdu0 : dartN u0.1 u0.2 = h0 := congrArg Fin.val (hdu hd0)
        have hfj0 : F u0.1 u0.2 = j := Fin.ext (by change face.getD (dartN u0.1 u0.2) 0 = j.1; rw [hdu0]; exact he0.2.1)
        have hflip : g (V u0.1 u0.2) j = g (V u0.1 (!u0.2)) j := by
          cases hc : u0.2
          · rw [← hfj0, hc]; exact hg u0.1 false
          · rw [← hfj0, hc]; exact (hg u0.1 true).symm
        have hV1 : V u0.1 u0.2 = ⟨vert.getD h0 0, (hd_spec _ he0.1).1⟩ :=
          Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = _; rw [hdu0])
        have hV2 : V u0.1 (!u0.2) = ⟨vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0, (hd_spec _ (hf_elem j.1 (r + 1) j.2 hr).1).1⟩ :=
          Fin.ext (by change vert.getD (dartN u0.1 (!u0.2)) 0 = vert.getD (fDart.getD (fOff.getD j.1 0 + (r + 1)) 0) 0; rw [← halpha_dart, hdu0]; exact hv1.symm)
        rw [hV1, hV2] at hflip
        exact hflip.symm.trans (ih hr')
    have hf_any : ∀ (k : Fin e) (b c : Bool),
        g (V k b) (F k c) =
        g ⟨vert.getD (fDart.getD (fOff.getD (F k c).1 0) 0) 0, (hd_spec _ (hf_elem (F k c).1 0 (F k c).2 (hf_pos _ (F k c).2)).1).1⟩ (F k c) := by
      intro k b c
      have hbc : g (V k b) (F k c) = g (V k c) (F k c) := by
        cases b <;> cases c
        · rfl
        · exact hg k true
        · exact (hg k false).symm
        · rfl
      rw [hbc]
      have sp := hd_spec (dartN k c) (dart_lt k c)
      have ho := sp.2.2.2.2.2.2.1; have hfd := sp.2.2.2.2.2.2.2.1
      have h := hf_step (F k c) (fOrd.getD (dartN k c) 0) ho
      have heq : (⟨vert.getD (fDart.getD (fOff.getD (F k c).1 0 + fOrd.getD (dartN k c) 0) 0) 0,
          (hd_spec _ (hf_elem (F k c).1 _ (F k c).2 ho).1).1⟩ : Fin n) = V k c :=
        Fin.ext (by change vert.getD _ 0 = vert.getD (dartN k c) 0; congr 2)
      rwa [heq] at h
    intro k b c k' b' c' hF
    rw [hf_any k b c, hf_any k' b' c', hF]
  · -- lc: global vertex connectivity
    intro a b hab k k'
    have hreach : ∀ d : ℕ, ∀ i : Fin n, vDist.getD i.1 0 = d → a i = a ⟨0, hn0⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi
        by_cases h0 : i.1 = 0
        · have : i = ⟨0, hn0⟩ := Fin.ext h0; rw [this]
        · have hs := hC i.1 i.2
          simp only [h0, if_false, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨hh, hvi⟩, hlt⟩ := hs
          let hd0 : Fin (2 * e) := ⟨vPar.getD i.1 0, hh⟩
          let u0 := undart hd0
          have hdu0 : dartN u0.1 u0.2 = vPar.getD i.1 0 := congrArg Fin.val (hdu hd0)
          have hV1 : V u0.1 u0.2 = i := Fin.ext (by change vert.getD (dartN u0.1 u0.2) 0 = i.1; rw [hdu0]; exact hvi)
          have hV2 : (V u0.1 (!u0.2)).1 = vert.getD (alpha.getD (vPar.getD i.1 0) 0) 0 := by
            change vert.getD (dartN u0.1 (!u0.2)) 0 = _; rw [← halpha_dart, hdu0]
          have hstep : a i = a (V u0.1 (!u0.2)) := by
            rw [← hV1, hab u0.1 u0.2 false, ← hab u0.1 (!u0.2) false]
          rw [hstep]
          exact ih _ (by rw [hV2]; rwa [← hi]) (V u0.1 (!u0.2)) rfl
    exact (hreach _ (V k false) rfl).trans (hreach _ (V k' false) rfl).symm
  · refine ⟨(undart ⟨hxy, hxy1⟩).1, (undart ⟨hxy, hxy1⟩).2, (undart ⟨hxy, hxy1⟩).2, ?_, ?_⟩
    · apply Fin.ext; change vert.getD (dart (undart ⟨hxy, hxy1⟩).1 (undart ⟨hxy, hxy1⟩).2).1 0 = x
      rw [hdu]; exact hxy2
    · apply Fin.ext; change face.getD (dart (undart ⟨hxy, hxy1⟩).1 (undart ⟨hxy, hxy1⟩).2).1 0 = y
      rw [hdu]; exact hxy3
  · refine ⟨(undart ⟨huv, huv1⟩).1, (undart ⟨huv, huv1⟩).2, (undart ⟨huv, huv1⟩).2, ?_, ?_⟩
    · apply Fin.ext; change vert.getD (dart (undart ⟨huv, huv1⟩).1 (undart ⟨huv, huv1⟩).2).1 0 = u
      rw [hdu]; exact huv2
    · apply Fin.ext; change face.getD (dart (undart ⟨huv, huv1⟩).1 (undart ⟨huv, huv1⟩).2).1 0 = v
      rw [hdu]; exact huv3


private theorem map_0 :
    checkMap 3 3 2
      [1, 3, 2]
      [4, 2]
      [0, 1, 4]
      [0, 4]
      [3, 4, 5, 0, 1, 2]
      [0, 1, 1, 1, 2, 2]
      [0, 0, 1, 0, 1, 0]
      [0, 1, 0, 3, 1, 2]
      [0, 1, 5, 3, 2, 4]
      [(0, 3), (1, 4), (2, 5)]
      [0, 1, 2, 0, 1, 2]
      [0, 0, 0, 1, 1, 1]
      [0, 1, 2]
      [0, 3, 4]
      2 1 0 0 4 0 = true := by
  decide +kernel

private theorem case_0 :
    Frame 3
      (Fin.lastCases 2 (fun i => bucketDeg 2 0 0 0 i - (if i = (0 : Fin 2) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 0 1 j - (if j = (0 : Fin 1) then 2 else 0)))
      (Fin.last (2 + 0 + 0 + 0))
      (Fin.last (0 + 0 + 0 + 1))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (2 + 0 + 0 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 0 + 1))) := by
  have h := frame_of_map (by omega : 2 < 3) (by omega : 1 < 2)
    (by omega : 0 < 3) (by omega : 0 < 2) map_0
  have hd : (fun i : Fin 3 => ([1, 3, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 0 0 0 i - (if i = (0 : Fin 2) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 2 => ([4, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 0 1 j - (if j = (0 : Fin 1) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_0 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 29791) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 0) (c2 := 0)
    (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 3 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_0


private theorem map_2 :
    checkMap 5 4 3
      [1, 3, 4, 2]
      [3, 5, 2]
      [0, 1, 4, 8]
      [0, 3, 8]
      [6, 8, 9, 4, 3, 7, 0, 5, 1, 2]
      [0, 1, 1, 1, 2, 2, 2, 2, 3, 3]
      [0, 1, 2, 1, 1, 1, 0, 0, 2, 1]
      [0, 0, 0, 2, 4, 3, 2, 1, 1, 1]
      [0, 7, 6, 1, 9, 3, 5, 4, 2, 8]
      [(0, 6), (1, 8), (2, 9), (3, 4), (5, 7)]
      [0, 1, 2, 3, 3, 4, 0, 4, 1, 2]
      [0, 0, 0, 0, 1, 0, 1, 1, 1, 1]
      [0, 2, 1, 3]
      [0, 3, 6, 8]
      3 2 0 0 8 0 = true := by
  decide +kernel

private theorem case_2 :
    Frame 5
      (Fin.lastCases 2 (fun i => bucketDeg 2 1 0 0 i - (if i = (0 : Fin 3) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 2 0 j - (if j = (0 : Fin 2) then 2 else 0)))
      (Fin.last (2 + 1 + 0 + 0))
      (Fin.last (0 + 0 + 2 + 0))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (2 + 1 + 0 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 2 + 0))) := by
  have h := frame_of_map (by omega : 3 < 4) (by omega : 2 < 3)
    (by omega : 0 < 4) (by omega : 0 < 3) map_2
  have hd : (fun i : Fin 4 => ([1, 3, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 1 0 0 i - (if i = (0 : Fin 3) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 3 => ([3, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 2 0 j - (if j = (0 : Fin 2) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_2 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 33)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 1922) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 1) (c2 := 0)
    (e0 := 0) (e1 := 0) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 5 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_2


private theorem map_3 :
    checkMap 8 5 5
      [2, 4, 4, 4, 2]
      [3, 3, 3, 5, 2]
      [0, 2, 6, 10, 14]
      [0, 3, 6, 9, 14]
      [8, 11, 14, 15, 6, 13, 4, 12, 0, 10, 9, 1, 7, 5, 2, 3]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4]
      [2, 0, 3, 4, 3, 1, 1, 3, 0, 2, 1, 2, 0, 3, 4, 3]
      [0, 0, 0, 0, 2, 0, 2, 3, 2, 1, 1, 2, 1, 4, 1, 1]
      [1, 12, 8, 5, 10, 6, 0, 9, 11, 2, 15, 4, 7, 13, 3, 14]
      [(0, 8), (1, 11), (2, 14), (3, 15), (4, 6), (5, 13), (7, 12), (9, 10)]
      [0, 1, 2, 3, 4, 5, 4, 6, 0, 7, 7, 1, 6, 5, 2, 3]
      [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 1, 3]
      [0, 4, 8, 11, 14]
      4 4 0 2 14 0 = true := by
  decide +kernel

private theorem case_3 :
    Frame 8
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 0 0 i - (if i = (0 : Fin 4) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 2 0 2 0 j - (if j = (2 : Fin 4) then 2 else 0)))
      (Fin.last (0 + 4 + 0 + 0))
      (Fin.last (2 + 0 + 2 + 0))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 4 + 0 + 0)))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 0 + 2 + 0))) := by
  have h := frame_of_map (by omega : 4 < 5) (by omega : 4 < 5)
    (by omega : 0 < 5) (by omega : 2 < 5) map_3
  have hd : (fun i : Fin 5 => ([2, 4, 4, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 0 0 i - (if i = (0 : Fin 4) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 5 => ([3, 3, 3, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 2 0 2 0 j - (if j = (2 : Fin 4) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_3 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 124)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 1924) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 0)
    (e0 := 2) (e1 := 0) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 8 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_3


private theorem map_4 :
    checkMap 12 7 7
      [2, 4, 4, 4, 4, 4, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 2, 6, 10, 14, 18, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [14, 7, 21, 12, 16, 9, 15, 1, 18, 5, 22, 23, 3, 20, 0, 6, 4, 19, 8, 17, 13, 2, 10, 11]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6]
      [0, 4, 1, 2, 5, 3, 3, 0, 4, 1, 5, 6, 5, 2, 4, 0, 3, 5, 1, 4, 5, 2, 6, 5]
      [0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 3, 0, 5, 1, 3, 1, 2, 1, 1, 2, 2, 2, 1, 4]
      [0, 15, 7, 2, 18, 9, 3, 13, 21, 5, 6, 16, 1, 8, 19, 14, 4, 17, 20, 10, 23, 12, 11, 22]
      [(0, 14), (1, 7), (2, 21), (3, 12), (4, 16), (5, 9), (6, 15), (8, 18), (10, 22), (11, 23), (13, 20), (17, 19)]
      [0, 1, 2, 3, 4, 5, 6, 1, 7, 5, 8, 9, 3, 10, 0, 6, 4, 11, 7, 11, 10, 2, 8, 9]
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 4]
      [0, 4, 7, 12, 14, 19, 22]
      6 6 0 4 22 1 = true := by
  decide +kernel

private theorem case_4 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 0 6 0 0 i - (if i = (0 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (0 + 6 + 0 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 6 + 0 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 0 < 7) (by omega : 4 < 7) map_4
  have hd : (fun i : Fin 7 => ([2, 4, 4, 4, 4, 4, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 6 0 0 i - (if i = (0 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_4 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 186)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 6) (c2 := 0)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_4


private theorem map_5 :
    checkMap 4 3 3
      [3, 3, 2]
      [1, 5, 2]
      [0, 3, 6]
      [0, 1, 6]
      [6, 7, 3, 2, 5, 4, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2]
      [1, 2, 1, 1, 1, 0, 2, 1]
      [0, 0, 2, 4, 3, 0, 1, 1]
      [5, 0, 7, 2, 4, 3, 1, 6]
      [(0, 6), (1, 7), (2, 3), (4, 5)]
      [0, 1, 2, 2, 3, 3, 0, 1]
      [0, 0, 0, 1, 0, 1, 1, 1]
      [0, 1, 1]
      [0, 3, 6]
      2 2 1 0 6 5 = true := by
  decide +kernel

private theorem case_5 :
    Frame 4
      (Fin.lastCases 2 (fun i => bucketDeg 1 0 1 0 i - (if i = (1 : Fin 2) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 1 0 1 0 j - (if j = (0 : Fin 2) then 2 else 0)))
      (Fin.last (1 + 0 + 1 + 0))
      (Fin.last (1 + 0 + 1 + 0))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 0 + 1 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (1 + 0 + 1 + 0))) := by
  have h := frame_of_map (by omega : 2 < 3) (by omega : 2 < 3)
    (by omega : 1 < 3) (by omega : 0 < 3) map_5
  have hd : (fun i : Fin 3 => ([3, 3, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 0 1 0 i - (if i = (1 : Fin 2) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 3 => ([1, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 1 0 1 0 j - (if j = (0 : Fin 2) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_5 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 962)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 962) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 0) (c2 := 1)
    (e0 := 1) (e1 := 0) (e2 := 1) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 4 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_5


private theorem map_6 :
    checkMap 12 7 7
      [3, 2, 4, 4, 4, 5, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 3, 5, 9, 13, 17, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [22, 23, 17, 11, 6, 20, 4, 10, 16, 13, 7, 3, 19, 9, 18, 21, 8, 2, 14, 12, 5, 15, 0, 1]
      [0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [5, 6, 5, 4, 0, 1, 4, 0, 2, 3, 2, 0, 4, 2, 3, 5, 1, 5, 5, 3, 4, 1, 6, 5]
      [0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 2, 2, 1, 1, 1, 4, 2, 5, 3, 2, 2, 1, 1, 1]
      [4, 7, 11, 5, 21, 16, 8, 13, 10, 9, 14, 19, 3, 12, 20, 6, 0, 23, 2, 18, 15, 17, 1, 22]
      [(0, 22), (1, 23), (2, 17), (3, 11), (4, 6), (5, 20), (7, 10), (8, 16), (9, 13), (12, 19), (14, 18), (15, 21)]
      [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 6, 3, 9, 8, 10, 11, 7, 2, 10, 9, 5, 11, 0, 1]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 2, 2, 2, 1, 1]
      [0, 3, 5, 12, 14, 17, 22]
      6 6 1 4 22 3 = true := by
  decide +kernel

private theorem case_6 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 1 4 1 0 i - (if i = (1 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (1 + 4 + 1 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 4 + 1 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 1 < 7) (by omega : 4 < 7) map_6
  have hd : (fun i : Fin 7 => ([3, 2, 4, 4, 4, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 4 1 0 i - (if i = (1 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_6 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1086)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 4) (c2 := 1)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_6


private theorem map_7 :
    checkMap 11 7 6
      [3, 3, 3, 3, 3, 5, 2]
      [2, 4, 4, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 20]
      [0, 2, 6, 10, 15, 20]
      [20, 21, 18, 6, 15, 11, 3, 13, 12, 16, 14, 5, 8, 7, 10, 4, 9, 19, 2, 17, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [3, 5, 3, 1, 4, 2, 4, 1, 0, 2, 4, 1, 4, 0, 1, 2, 4, 2, 3, 3, 5, 3]
      [0, 0, 2, 0, 0, 0, 4, 1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 4, 3, 1, 1]
      [8, 13, 3, 7, 14, 11, 5, 9, 17, 15, 0, 21, 2, 19, 18, 4, 16, 10, 12, 6, 1, 20]
      [(0, 20), (1, 21), (2, 18), (3, 6), (4, 15), (5, 11), (7, 13), (8, 12), (9, 16), (10, 14), (17, 19)]
      [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 5, 7, 6, 9, 4, 8, 10, 2, 10, 0, 1]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
      [0, 2, 3, 2, 3, 1, 1]
      [0, 4, 6, 9, 14, 18, 20]
      6 5 4 0 20 13 = true := by
  decide +kernel

private theorem case_7 :
    Frame 11
      (Fin.lastCases 2 (fun i => bucketDeg 4 0 2 0 i - (if i = (4 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 3 2 0 j - (if j = (0 : Fin 5) then 2 else 0)))
      (Fin.last (4 + 0 + 2 + 0))
      (Fin.last (0 + 3 + 2 + 0))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 2 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 3 + 2 + 0))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 5 < 6)
    (by omega : 4 < 7) (by omega : 0 < 6) map_7
  have hd : (fun i : Fin 7 => ([3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 4 0 2 0 i - (if i = (4 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 6 => ([2, 4, 4, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 3 2 0 j - (if j = (0 : Fin 5) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_7 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1926)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 2015) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 4) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 3) (e2 := 2) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 11 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_7


private theorem map_8 :
    checkMap 14 9 7
      [3, 3, 3, 3, 3, 3, 3, 5, 2]
      [4, 4, 3, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 26]
      [0, 4, 8, 11, 16, 21, 26]
      [25, 8, 10, 11, 20, 16, 14, 18, 1, 23, 2, 3, 17, 19, 6, 24, 5, 12, 7, 13, 4, 26, 27, 9, 15, 0, 21, 22]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [3, 4, 5, 0, 5, 1, 4, 2, 5, 0, 3, 5, 4, 1, 2, 4, 0, 1, 5, 2, 1, 3, 6, 3, 0, 4, 6, 3]
      [0, 0, 0, 0, 2, 0, 1, 0, 4, 1, 4, 1, 2, 2, 2, 3, 3, 1, 3, 1, 3, 1, 0, 3, 2, 4, 1, 2]
      [3, 9, 24, 16, 5, 17, 13, 20, 7, 19, 14, 0, 21, 27, 23, 10, 1, 6, 12, 15, 25, 2, 11, 4, 18, 8, 22, 26]
      [(0, 25), (1, 8), (2, 10), (3, 11), (4, 20), (5, 16), (6, 14), (7, 18), (9, 23), (12, 17), (13, 19), (15, 24), (21, 26), (22, 27)]
      [0, 1, 2, 3, 4, 5, 6, 7, 1, 8, 2, 3, 9, 10, 6, 11, 5, 9, 7, 10, 4, 12, 13, 8, 11, 0, 12, 13]
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]
      [0, 2, 1, 1, 2, 2, 2, 1, 2]
      [0, 3, 8, 10, 14, 15, 18, 25, 26]
      8 6 6 2 26 19 = true := by
  decide +kernel

private theorem case_8 :
    Frame 14
      (Fin.lastCases 2 (fun i => bucketDeg 6 0 2 0 i - (if i = (6 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 2 4 0 j - (if j = (2 : Fin 6) then 2 else 0)))
      (Fin.last (6 + 0 + 2 + 0))
      (Fin.last (0 + 2 + 4 + 0))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 2 + 0)))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (0 + 2 + 4 + 0))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 6 < 7)
    (by omega : 6 < 9) (by omega : 2 < 7) map_8
  have hd : (fun i : Fin 9 => ([3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 6 0 2 0 i - (if i = (6 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([4, 4, 3, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 2 4 0 j - (if j = (2 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_8 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1928)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 3906) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 6) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 2) (e2 := 4) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 14 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_8


private theorem map_9 :
    checkMap 17 11 8
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]
      [4, 3, 5, 5, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 32]
      [0, 4, 7, 12, 17, 22, 27, 32]
      [10, 25, 21, 19, 26, 6, 5, 9, 30, 7, 0, 17, 32, 33, 27, 20, 29, 11, 23, 3, 15, 2, 24, 18, 22, 1, 4, 14, 31, 16, 8, 28, 12, 13]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10]
      [2, 3, 1, 4, 0, 3, 4, 3, 5, 5, 3, 2, 6, 7, 6, 2, 4, 5, 2, 0, 4, 2, 1, 0, 0, 1, 3, 6, 6, 5, 4, 5, 7, 6]
      [0, 0, 0, 0, 0, 2, 4, 3, 0, 4, 4, 1, 0, 0, 2, 2, 2, 3, 3, 3, 1, 4, 1, 2, 1, 2, 1, 4, 3, 2, 3, 1, 1, 1]
      [4, 24, 23, 19, 2, 22, 25, 0, 11, 15, 18, 21, 1, 26, 5, 7, 10, 3, 20, 16, 30, 6, 8, 31, 29, 17, 9, 12, 33, 14, 28, 27, 13, 32]
      [(0, 10), (1, 25), (2, 21), (3, 19), (4, 26), (5, 6), (7, 9), (8, 30), (11, 17), (12, 32), (13, 33), (14, 27), (15, 20), (16, 29), (18, 23), (22, 24), (28, 31)]
      [0, 1, 2, 3, 4, 5, 5, 6, 7, 6, 0, 8, 9, 10, 11, 12, 13, 8, 14, 3, 12, 2, 15, 14, 15, 1, 4, 11, 16, 13, 7, 16, 9, 10]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
      [0, 2, 2, 1, 4, 2, 2, 1, 1, 3, 5]
      [0, 4, 7, 10, 14, 17, 18, 21, 25, 30, 32]
      10 7 8 1 32 25 = true := by
  decide +kernel

private theorem case_9 :
    Frame 17
      (Fin.lastCases 2 (fun i => bucketDeg 8 0 2 0 i - (if i = (8 : Fin 10) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 1 6 0 j - (if j = (1 : Fin 7) then 2 else 0)))
      (Fin.last (8 + 0 + 2 + 0))
      (Fin.last (0 + 1 + 6 + 0))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 2 + 0)))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (0 + 1 + 6 + 0))) := by
  have h := frame_of_map (by omega : 10 < 11) (by omega : 7 < 8)
    (by omega : 8 < 11) (by omega : 1 < 8) map_9
  have hd : (fun i : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 8 0 2 0 i - (if i = (8 : Fin 10) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 8 => ([4, 3, 5, 5, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 1 6 0 j - (if j = (1 : Fin 7) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_9 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1930)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 5797) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 8) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 1) (e2 := 6) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 17 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_9


private theorem map_10 :
    checkMap 20 13 9
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]
      [3, 5, 5, 5, 5, 5, 5, 5, 2]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 38]
      [0, 3, 8, 13, 18, 23, 28, 33, 38]
      [21, 5, 36, 24, 7, 1, 28, 4, 18, 32, 19, 26, 17, 25, 23, 29, 30, 12, 8, 10, 31, 0, 33, 14, 3, 13, 11, 37, 6, 15, 16, 20, 9, 22, 38, 39, 2, 27, 34, 35]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12]
      [1, 2, 3, 2, 4, 3, 5, 3, 4, 6, 0, 4, 7, 6, 2, 7, 5, 6, 5, 4, 0, 2, 1, 7, 4, 2, 6, 7, 3, 5, 6, 5, 0, 7, 1, 8, 1, 3, 8, 1]
      [0, 0, 0, 1, 0, 4, 0, 3, 1, 0, 0, 3, 0, 3, 3, 1, 2, 2, 4, 2, 1, 4, 1, 4, 4, 2, 4, 2, 2, 1, 1, 3, 2, 3, 2, 0, 4, 1, 1, 3]
      [10, 20, 32, 0, 22, 34, 39, 36, 1, 3, 25, 14, 21, 2, 37, 28, 7, 5, 4, 8, 19, 11, 24, 6, 29, 16, 31, 18, 9, 30, 17, 13, 26, 12, 15, 27, 33, 23, 35, 38]
      [(0, 21), (1, 5), (2, 36), (3, 24), (4, 7), (6, 28), (8, 18), (9, 32), (10, 19), (11, 26), (12, 17), (13, 25), (14, 23), (15, 29), (16, 30), (20, 31), (22, 33), (27, 37), (34, 38), (35, 39)]
      [0, 1, 2, 3, 4, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 10, 6, 8, 15, 0, 16, 12, 3, 11, 9, 17, 5, 13, 14, 15, 7, 16, 18, 19, 2, 17, 18, 19]
      [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]
      [0, 1, 2, 3, 2, 3, 3, 1, 2, 2, 4, 1, 2]
      [0, 5, 7, 11, 14, 17, 18, 21, 24, 27, 30, 36, 38]
      12 8 10 0 38 32 = true := by
  decide +kernel

private theorem case_10 :
    Frame 20
      (Fin.lastCases 2 (fun i => bucketDeg 10 0 2 0 i - (if i = (10 : Fin 12) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 0 0 8 0 j - (if j = (0 : Fin 8) then 2 else 0)))
      (Fin.last (10 + 0 + 2 + 0))
      (Fin.last (0 + 0 + 8 + 0))
      (Fin.castSucc (⟨10, by omega⟩ : Fin (10 + 0 + 2 + 0)))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 8 + 0))) := by
  have h := frame_of_map (by omega : 12 < 13) (by omega : 8 < 9)
    (by omega : 10 < 13) (by omega : 0 < 9) map_10
  have hd : (fun i : Fin 13 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 10 0 2 0 i - (if i = (10 : Fin 12) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 5, 5, 5, 5, 5, 5, 5, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 0 0 8 0 j - (if j = (0 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_10 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1932)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 7688) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 10) (c1 := 0) (c2 := 2)
    (e0 := 0) (e1 := 0) (e2 := 8) (e3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 20 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_10


private theorem map_11 :
    checkMap 12 7 7
      [3, 3, 2, 4, 5, 5, 2]
      [3, 3, 3, 3, 4, 6, 2]
      [0, 3, 6, 8, 12, 17, 22]
      [0, 3, 6, 9, 12, 16, 22]
      [22, 23, 21, 11, 18, 15, 13, 9, 14, 7, 19, 3, 20, 6, 8, 5, 17, 16, 4, 10, 12, 2, 0, 1]
      [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [5, 6, 5, 0, 1, 2, 3, 4, 0, 3, 4, 1, 5, 4, 3, 0, 2, 5, 2, 1, 4, 5, 6, 5]
      [0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 2, 4, 3, 1, 2, 1, 3, 2, 1, 2, 5, 1, 1]
      [3, 8, 15, 4, 19, 11, 5, 16, 18, 6, 14, 9, 7, 10, 20, 13, 0, 23, 2, 17, 12, 21, 1, 22]
      [(0, 22), (1, 23), (2, 21), (3, 11), (4, 18), (5, 15), (6, 13), (7, 9), (8, 14), (10, 19), (12, 20), (16, 17)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 9, 3, 10, 6, 8, 5, 11, 11, 4, 9, 10, 2, 0, 1]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 3, 2, 2, 1, 1]
      [0, 4, 6, 10, 16, 21, 22]
      6 6 2 4 22 7 = true := by
  decide +kernel

private theorem case_11 :
    Frame 12
      (Fin.lastCases 2 (fun i => bucketDeg 2 2 2 0 i - (if i = (2 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)))
      (Fin.last (2 + 2 + 2 + 0))
      (Fin.last (4 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 2 + 2 + 0)))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (4 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 6 < 7)
    (by omega : 2 < 7) (by omega : 4 < 7) map_11
  have hd : (fun i : Fin 7 => ([3, 3, 2, 4, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 2 2 0 i - (if i = (2 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 7 => ([3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 4 0 0 2 j - (if j = (4 : Fin 6) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_11 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 1986)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59586) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 2) (c2 := 2)
    (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 12 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_11


private theorem map_12 :
    checkMap 13 7 8
      [4, 4, 4, 4, 3, 5, 2]
      [3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 8, 12, 16, 19, 24]
      [0, 3, 6, 9, 12, 15, 18, 24]
      [13, 16, 19, 6, 22, 14, 3, 11, 24, 25, 23, 7, 17, 0, 5, 21, 1, 12, 20, 2, 18, 15, 4, 10, 8, 9]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6]
      [0, 1, 5, 6, 2, 3, 0, 6, 6, 7, 6, 2, 4, 1, 0, 3, 5, 1, 4, 6, 5, 4, 3, 2, 7, 6]
      [0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 4, 2, 0, 2, 1, 1, 2, 1, 1, 5, 1, 2, 2, 1, 1, 3]
      [0, 14, 6, 1, 17, 13, 4, 23, 11, 5, 15, 22, 12, 18, 21, 2, 20, 16, 3, 7, 8, 25, 10, 19, 9, 24]
      [(0, 13), (1, 16), (2, 19), (3, 6), (4, 22), (5, 14), (7, 11), (8, 24), (9, 25), (10, 23), (12, 17), (15, 21), (18, 20)]
      [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 6, 10, 0, 5, 11, 1, 10, 12, 2, 12, 11, 4, 9, 7, 8]
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 1, 1, 1, 3]
      [0, 6, 10, 13, 16, 19, 24]
      6 7 4 5 24 16 = true := by
  decide +kernel

private theorem case_12 :
    Frame 13
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 2 0 i - (if i = (4 : Fin 6) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 5 0 1 1 j - (if j = (5 : Fin 7) then 2 else 0)))
      (Fin.last (0 + 4 + 2 + 0))
      (Fin.last (5 + 0 + 1 + 1))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (0 + 4 + 2 + 0)))
      (Fin.castSucc (⟨5, by omega⟩ : Fin (5 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 6 < 7) (by omega : 7 < 8)
    (by omega : 4 < 7) (by omega : 5 < 8) map_12
  have hd : (fun i : Fin 7 => ([4, 4, 4, 4, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 2 0 i - (if i = (4 : Fin 6) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 8 => ([3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 5 0 1 1 j - (if j = (5 : Fin 7) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_12 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2046)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30757) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 2)
    (e0 := 5) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 13 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_12


private theorem map_13 :
    checkMap 15 8 9
      [4, 4, 4, 4, 4, 3, 5, 2]
      [3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 12, 16, 20, 23, 28]
      [0, 3, 6, 9, 12, 15, 18, 22, 28]
      [20, 7, 18, 11, 22, 12, 25, 1, 17, 13, 21, 3, 5, 9, 16, 26, 14, 8, 2, 27, 0, 10, 4, 28, 29, 6, 15, 19, 23, 24]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [0, 1, 7, 2, 1, 6, 3, 7, 2, 4, 6, 0, 3, 6, 4, 5, 5, 4, 2, 7, 1, 0, 6, 7, 8, 7, 3, 5, 8, 7]
      [0, 0, 0, 0, 1, 0, 0, 5, 1, 0, 2, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 1, 3, 2, 0, 4, 1, 1, 1, 3]
      [0, 21, 11, 1, 4, 20, 3, 8, 18, 6, 26, 12, 9, 14, 17, 15, 27, 16, 5, 13, 10, 22, 2, 19, 23, 29, 25, 7, 24, 28]
      [(0, 20), (1, 7), (2, 18), (3, 11), (4, 22), (5, 12), (6, 25), (8, 17), (9, 13), (10, 21), (14, 16), (15, 26), (19, 27), (23, 28), (24, 29)]
      [0, 1, 2, 3, 4, 5, 6, 1, 7, 8, 9, 3, 5, 8, 10, 11, 10, 7, 2, 12, 0, 9, 4, 13, 14, 6, 11, 12, 13, 14]
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1]
      [0, 1, 1, 2, 1, 1, 2, 3]
      [0, 7, 11, 12, 18, 20, 25, 28]
      7 8 5 6 28 22 = true := by
  decide +kernel

private theorem case_13 :
    Frame 15
      (Fin.lastCases 2 (fun i => bucketDeg 0 5 2 0 i - (if i = (5 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)))
      (Fin.last (0 + 5 + 2 + 0))
      (Fin.last (6 + 0 + 0 + 2))
      (Fin.castSucc (⟨5, by omega⟩ : Fin (0 + 5 + 2 + 0)))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 8 < 9)
    (by omega : 5 < 8) (by omega : 6 < 9) map_13
  have hd : (fun i : Fin 8 => ([4, 4, 4, 4, 4, 3, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 5 2 0 i - (if i = (5 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_13 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2077)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59588) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 5) (c2 := 2)
    (e0 := 6) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 15 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_13


private theorem map_14 :
    checkMap 15 8 9
      [3, 2, 4, 4, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 5, 9, 13, 18, 23, 28]
      [0, 3, 6, 9, 12, 15, 18, 22, 28]
      [22, 23, 9, 5, 14, 3, 11, 26, 15, 2, 27, 6, 13, 12, 4, 8, 25, 20, 28, 29, 17, 24, 0, 1, 21, 16, 7, 10, 18, 19]
      [0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [7, 0, 1, 6, 2, 2, 6, 3, 4, 7, 1, 3, 6, 7, 6, 2, 4, 5, 7, 8, 7, 5, 0, 1, 0, 5, 4, 3, 8, 7]
      [0, 0, 0, 0, 0, 2, 1, 0, 0, 5, 1, 2, 2, 4, 3, 1, 1, 0, 1, 0, 3, 1, 2, 2, 1, 2, 2, 1, 1, 2]
      [1, 24, 22, 2, 10, 23, 4, 15, 5, 7, 27, 11, 8, 16, 26, 17, 21, 25, 3, 6, 12, 14, 0, 18, 29, 20, 13, 9, 19, 28]
      [(0, 22), (1, 23), (2, 9), (3, 5), (4, 14), (6, 11), (7, 26), (8, 15), (10, 27), (12, 13), (16, 25), (17, 20), (18, 28), (19, 29), (21, 24)]
      [0, 1, 2, 3, 4, 3, 5, 6, 7, 2, 8, 5, 9, 9, 4, 7, 10, 11, 12, 13, 11, 14, 0, 1, 14, 10, 6, 8, 12, 13]
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 2, 1, 2, 1, 1, 2]
      [0, 4, 7, 9, 17, 22, 23, 28]
      7 8 1 6 28 3 = true := by
  decide +kernel

private theorem case_14 :
    Frame 15
      (Fin.lastCases 2 (fun i => bucketDeg 1 3 3 0 i - (if i = (1 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)))
      (Fin.last (1 + 3 + 3 + 0))
      (Fin.last (6 + 0 + 0 + 2))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (1 + 3 + 3 + 0)))
      (Fin.castSucc (⟨6, by omega⟩ : Fin (6 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 8 < 9)
    (by omega : 1 < 8) (by omega : 6 < 9) map_14
  have hd : (fun i : Fin 8 => ([3, 2, 4, 4, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 3 3 0 i - (if i = (1 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 9 => ([3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 6 0 0 2 j - (if j = (6 : Fin 8) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_14 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 2977)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59588) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 3) (c2 := 3)
    (e0 := 6) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 15 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_14


private theorem map_15 :
    checkMap 16 8 10
      [4, 4, 4, 3, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 8, 12, 15, 20, 25, 30]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 30]
      [30, 31, 9, 18, 16, 29, 14, 21, 19, 2, 24, 26, 28, 22, 6, 25, 4, 20, 3, 8, 17, 7, 13, 27, 10, 15, 11, 23, 12, 5, 0, 1]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7]
      [8, 9, 8, 0, 1, 2, 7, 3, 4, 0, 8, 5, 7, 6, 3, 4, 2, 1, 8, 0, 8, 1, 3, 6, 5, 2, 4, 5, 6, 7, 9, 8]
      [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 3, 0, 1, 0, 2, 1, 2, 1, 5, 1, 4, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1]
      [3, 19, 9, 4, 17, 21, 5, 25, 16, 7, 22, 14, 8, 15, 26, 11, 27, 24, 13, 23, 28, 6, 12, 29, 0, 31, 2, 10, 20, 18, 1, 30]
      [(0, 30), (1, 31), (2, 9), (3, 18), (4, 16), (5, 29), (6, 14), (7, 21), (8, 19), (10, 24), (11, 26), (12, 28), (13, 22), (15, 25), (17, 20), (23, 27)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 9, 10, 11, 12, 6, 13, 4, 14, 3, 8, 14, 7, 12, 15, 9, 13, 10, 15, 11, 5, 0, 1]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 2, 1]
      [0, 4, 9, 13, 18, 24, 26, 30]
      7 9 3 7 30 12 = true := by
  decide +kernel

private theorem case_15 :
    Frame 16
      (Fin.lastCases 2 (fun i => bucketDeg 0 3 4 0 i - (if i = (3 : Fin 7) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 7 0 1 1 j - (if j = (7 : Fin 9) then 2 else 0)))
      (Fin.last (0 + 3 + 4 + 0))
      (Fin.last (7 + 0 + 1 + 1))
      (Fin.castSucc (⟨3, by omega⟩ : Fin (0 + 3 + 4 + 0)))
      (Fin.castSucc (⟨7, by omega⟩ : Fin (7 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 7 < 8) (by omega : 9 < 10)
    (by omega : 3 < 8) (by omega : 7 < 10) map_15
  have hd : (fun i : Fin 8 => ([4, 4, 4, 3, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 3 4 0 i - (if i = (3 : Fin 7) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 10 => ([3, 3, 3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 7 0 1 1 j - (if j = (7 : Fin 9) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_15 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 3937)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30759) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 3) (c2 := 4)
    (e0 := 7) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 16 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_15


private theorem map_16 :
    checkMap 18 9 11
      [4, 4, 4, 4, 3, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 12, 16, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [31, 17, 5, 21, 22, 2, 16, 9, 23, 7, 29, 15, 33, 19, 27, 11, 6, 1, 30, 13, 32, 3, 4, 8, 34, 35, 28, 14, 26, 10, 18, 0, 20, 12, 24, 25]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 3, 4, 3, 2, 8, 9, 4, 8, 5, 5, 6, 9, 9, 8, 2, 1, 9, 6, 0, 3, 4, 7, 10, 7, 9, 9, 5, 8, 1, 0, 6, 10, 7]
      [0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1, 0, 2, 5, 3, 2, 1, 1, 1, 2, 1, 1, 0, 0, 2, 4, 3, 2, 2, 2, 1, 2, 1, 1]
      [0, 32, 21, 1, 18, 31, 2, 6, 17, 3, 22, 5, 4, 23, 9, 11, 12, 29, 13, 20, 33, 24, 35, 26, 7, 10, 30, 16, 8, 19, 14, 28, 27, 15, 25, 34]
      [(0, 31), (1, 17), (2, 5), (3, 21), (4, 22), (6, 16), (7, 9), (8, 23), (10, 29), (11, 15), (12, 33), (13, 19), (14, 27), (18, 30), (20, 32), (24, 34), (25, 35), (26, 28)]
      [0, 1, 2, 3, 4, 2, 5, 6, 7, 6, 8, 9, 10, 11, 12, 9, 5, 1, 13, 11, 14, 3, 4, 7, 15, 16, 17, 12, 17, 8, 13, 0, 14, 10, 15, 16]
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 2, 1, 1, 3, 1, 4]
      [0, 5, 10, 12, 17, 21, 27, 31, 34]
      8 10 4 8 34 16 = true := by
  decide +kernel

private theorem case_16 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 0 4 4 0 i - (if i = (4 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (0 + 4 + 4 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨4, by omega⟩ : Fin (0 + 4 + 4 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 4 < 9) (by omega : 8 < 11) map_16
  have hd : (fun i : Fin 9 => ([4, 4, 4, 4, 3, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 4 4 0 i - (if i = (4 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_16 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 3968)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 4) (c2 := 4)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_16


private theorem map_17 :
    checkMap 18 9 11
      [3, 4, 4, 3, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 7, 11, 14, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [19, 4, 17, 18, 1, 23, 30, 33, 27, 11, 15, 9, 32, 21, 29, 10, 20, 2, 3, 0, 16, 13, 31, 5, 34, 35, 28, 8, 26, 14, 6, 22, 12, 7, 24, 25]
      [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 3, 2, 1, 4, 5, 9, 9, 8, 8, 9, 6, 3, 5, 8, 0, 2, 1, 0, 8, 6, 4, 7, 10, 7, 9, 9, 5, 3, 4, 6, 9, 10, 7]
      [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 3, 4, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 0, 2, 2, 1, 1, 2, 1, 2, 5, 1, 1]
      [0, 20, 17, 1, 5, 19, 2, 18, 4, 3, 14, 30, 6, 31, 23, 7, 29, 15, 13, 22, 32, 24, 35, 26, 10, 16, 21, 11, 8, 28, 27, 9, 12, 33, 25, 34]
      [(0, 19), (1, 4), (2, 17), (3, 18), (5, 23), (6, 30), (7, 33), (8, 27), (9, 11), (10, 15), (12, 32), (13, 21), (14, 29), (16, 20), (22, 31), (24, 34), (25, 35), (26, 28)]
      [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 9, 13, 2, 3, 0, 13, 11, 14, 4, 15, 16, 17, 7, 17, 12, 5, 14, 10, 6, 15, 16]
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 1, 2, 2, 1, 1, 3, 2, 4]
      [0, 4, 10, 13, 17, 19, 27, 31, 34]
      8 10 3 8 34 11 = true := by
  decide +kernel

private theorem case_17 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 1 2 5 0 i - (if i = (3 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (1 + 2 + 5 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨3, by omega⟩ : Fin (1 + 2 + 5 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 3 < 9) (by omega : 8 < 11) map_17
  have hd : (fun i : Fin 9 => ([3, 4, 4, 3, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 1 2 5 0 i - (if i = (3 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_17 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 4868)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 1) (c1 := 2) (c2 := 5)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_17


private theorem map_18 :
    checkMap 18 9 11
      [3, 3, 3, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 6, 9, 14, 19, 24, 29, 34]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 28, 34]
      [17, 24, 30, 8, 19, 26, 15, 20, 3, 34, 35, 14, 33, 21, 11, 6, 25, 0, 29, 4, 7, 13, 32, 27, 1, 16, 5, 23, 31, 18, 2, 28, 22, 12, 9, 10]
      [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [0, 1, 2, 8, 3, 4, 8, 9, 3, 9, 10, 9, 5, 6, 5, 9, 8, 1, 0, 4, 3, 9, 6, 7, 2, 1, 8, 4, 7, 5, 0, 2, 7, 6, 10, 9]
      [0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 4, 0, 0, 2, 5, 2, 2, 1, 2, 1, 1, 1, 0, 2, 1, 3, 1, 1, 1, 2, 1, 2, 2, 1, 3]
      [0, 18, 30, 1, 25, 17, 2, 31, 24, 4, 20, 8, 5, 27, 19, 12, 29, 14, 13, 22, 33, 23, 28, 32, 3, 6, 16, 26, 7, 21, 9, 35, 11, 15, 10, 34]
      [(0, 17), (1, 24), (2, 30), (3, 8), (4, 19), (5, 26), (6, 15), (7, 20), (9, 34), (10, 35), (11, 14), (12, 33), (13, 21), (16, 25), (18, 29), (22, 32), (23, 27), (28, 31)]
      [0, 1, 2, 3, 4, 5, 6, 7, 3, 8, 9, 10, 11, 12, 10, 6, 13, 0, 14, 4, 7, 12, 15, 16, 1, 13, 5, 16, 17, 14, 2, 17, 15, 11, 8, 9]
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 2, 1, 2, 1, 1, 3]
      [0, 5, 6, 11, 17, 23, 24, 30, 34]
      8 10 2 8 34 6 = true := by
  decide +kernel

private theorem case_18 :
    Frame 18
      (Fin.lastCases 2 (fun i => bucketDeg 2 0 6 0 i - (if i = (2 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)))
      (Fin.last (2 + 0 + 6 + 0))
      (Fin.last (8 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (2 + 0 + 6 + 0)))
      (Fin.castSucc (⟨8, by omega⟩ : Fin (8 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 10 < 11)
    (by omega : 2 < 9) (by omega : 8 < 11) map_18
  have hd : (fun i : Fin 9 => ([3, 3, 3, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 2 0 6 0 i - (if i = (2 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 11 => ([3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 8 0 0 2 j - (if j = (8 : Fin 10) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_18 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 5768)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59590) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 2) (c1 := 0) (c2 := 6)
    (e0 := 8) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 18 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_18


private theorem map_19 :
    checkMap 19 9 12
      [2, 4, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 2]
      [0, 2, 6, 11, 16, 21, 26, 31, 36]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 32, 36]
      [23, 35, 24, 34, 9, 29, 11, 18, 30, 4, 33, 6, 32, 21, 27, 19, 36, 37, 7, 15, 26, 13, 31, 0, 2, 28, 20, 14, 25, 5, 8, 22, 12, 10, 3, 1, 16, 17]
      [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8]
      [10, 0, 1, 10, 2, 3, 4, 5, 9, 3, 2, 5, 4, 6, 7, 8, 9, 11, 9, 5, 8, 7, 6, 0, 10, 1, 9, 8, 7, 1, 3, 0, 6, 4, 2, 10, 11, 9]
      [0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 0, 4, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 2, 3, 1, 3]
      [1, 31, 23, 2, 25, 29, 4, 10, 34, 5, 30, 9, 6, 12, 33, 7, 19, 11, 13, 22, 32, 14, 28, 21, 15, 20, 27, 8, 26, 16, 37, 18, 0, 24, 3, 35, 17, 36]
      [(0, 23), (1, 35), (2, 24), (3, 34), (4, 9), (5, 29), (6, 11), (7, 18), (8, 30), (10, 33), (12, 32), (13, 21), (14, 27), (15, 19), (16, 36), (17, 37), (20, 26), (22, 31), (25, 28)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 9, 6, 10, 11, 12, 13, 14, 15, 7, 13, 16, 11, 17, 0, 2, 18, 16, 12, 18, 5, 8, 17, 10, 9, 3, 1, 14, 15]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 2, 3, 1, 2, 1, 4]
      [0, 2, 10, 13, 19, 23, 28, 35, 36]
      8 11 0 10 36 0 = true := by
  decide +kernel

private theorem case_19 :
    Frame 19
      (Fin.lastCases 2 (fun i => bucketDeg 0 2 6 0 i - (if i = (0 : Fin 8) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 9 0 1 1 j - (if j = (10 : Fin 11) then 2 else 0)))
      (Fin.last (0 + 2 + 6 + 0))
      (Fin.last (9 + 0 + 1 + 1))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 2 + 6 + 0)))
      (Fin.castSucc (⟨10, by omega⟩ : Fin (9 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 8 < 9) (by omega : 11 < 12)
    (by omega : 0 < 9) (by omega : 10 < 12) map_19
  have hd : (fun i : Fin 9 => ([2, 4, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 2 6 0 i - (if i = (0 : Fin 8) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 12 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 9 0 1 1 j - (if j = (10 : Fin 11) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_19 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 5828)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30761) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 2) (c2 := 6)
    (e0 := 9) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 19 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_19


private theorem map_20 :
    checkMap 22 10 14
      [4, 3, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 2]
      [0, 4, 7, 12, 17, 22, 27, 32, 37, 42]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 42]
      [25, 21, 32, 10, 31, 39, 12, 14, 37, 26, 3, 36, 6, 38, 7, 35, 27, 24, 41, 29, 33, 1, 42, 43, 17, 0, 9, 16, 34, 19, 40, 4, 2, 20, 28, 15, 11, 8, 13, 5, 30, 18, 22, 23]
      [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9]
      [0, 1, 2, 3, 11, 4, 5, 6, 7, 12, 0, 3, 11, 5, 7, 6, 8, 1, 12, 9, 10, 2, 12, 13, 12, 1, 0, 11, 8, 10, 9, 4, 3, 2, 10, 8, 6, 12, 7, 5, 4, 9, 13, 12]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 0, 1, 4, 0, 0, 2, 1, 0, 3, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 5, 1, 2, 1, 2, 1, 2]
      [0, 26, 10, 1, 17, 25, 2, 33, 21, 3, 11, 32, 5, 40, 31, 6, 13, 39, 7, 15, 36, 8, 38, 14, 16, 28, 35, 19, 30, 41, 20, 34, 29, 4, 27, 12, 9, 22, 43, 24, 18, 37, 23, 42]
      [(0, 25), (1, 21), (2, 32), (3, 10), (4, 31), (5, 39), (6, 12), (7, 14), (8, 37), (9, 26), (11, 36), (13, 38), (15, 35), (16, 27), (17, 24), (18, 41), (19, 29), (20, 33), (22, 42), (23, 43), (28, 34), (30, 40)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 6, 11, 7, 12, 13, 14, 15, 16, 17, 1, 18, 19, 14, 0, 9, 13, 20, 16, 21, 4, 2, 17, 20, 12, 10, 8, 11, 5, 21, 15, 18, 19]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 3, 1, 2, 1, 1, 2, 1, 2, 2]
      [0, 5, 10, 15, 21, 25, 29, 32, 41, 42]
      9 13 1 11 42 4 = true := by
  decide +kernel

private theorem case_20 :
    Frame 22
      (Fin.lastCases 2 (fun i => bucketDeg 0 1 8 0 i - (if i = (1 : Fin 9) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 11 0 1 1 j - (if j = (11 : Fin 13) then 2 else 0)))
      (Fin.last (0 + 1 + 8 + 0))
      (Fin.last (11 + 0 + 1 + 1))
      (Fin.castSucc (⟨1, by omega⟩ : Fin (0 + 1 + 8 + 0)))
      (Fin.castSucc (⟨11, by omega⟩ : Fin (11 + 0 + 1 + 1))) := by
  have h := frame_of_map (by omega : 9 < 10) (by omega : 13 < 14)
    (by omega : 1 < 10) (by omega : 11 < 14) map_20
  have hd : (fun i : Fin 10 => ([4, 3, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 1 8 0 i - (if i = (1 : Fin 9) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 14 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 11 0 1 1 j - (if j = (11 : Fin 13) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_20 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 7719)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 30763) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 1) (c2 := 8)
    (e0 := 11) (e1 := 0) (e2 := 1) (e3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 22 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_20


private theorem map_21 :
    checkMap 24 11 15
      [4, 4, 3, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 4, 8, 11, 16, 21, 26, 31, 36, 41, 46]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 40, 46]
      [22, 19, 13, 29, 27, 34, 43, 24, 42, 16, 25, 32, 38, 2, 18, 45, 9, 41, 14, 1, 21, 20, 0, 28, 7, 10, 35, 4, 23, 3, 40, 39, 11, 44, 5, 26, 46, 47, 12, 31, 30, 17, 8, 6, 33, 15, 36, 37]
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10]
      [0, 1, 2, 13, 3, 4, 5, 12, 12, 6, 7, 8, 9, 13, 2, 10, 7, 6, 10, 2, 1, 7, 1, 0, 3, 12, 11, 4, 3, 0, 13, 11, 9, 8, 5, 4, 13, 14, 13, 9, 11, 10, 6, 12, 5, 8, 14, 13]
      [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 5, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0, 4, 1, 2, 1, 2, 3, 1, 2, 1, 3]
      [0, 23, 29, 1, 20, 22, 2, 14, 19, 4, 28, 24, 5, 35, 27, 6, 44, 34, 9, 17, 42, 10, 21, 16, 11, 33, 45, 12, 39, 32, 15, 41, 18, 26, 31, 40, 7, 25, 8, 43, 3, 30, 36, 47, 38, 13, 37, 46]
      [(0, 22), (1, 19), (2, 13), (3, 29), (4, 27), (5, 34), (6, 43), (7, 24), (8, 42), (9, 16), (10, 25), (11, 32), (12, 38), (14, 18), (15, 45), (17, 41), (20, 21), (23, 28), (26, 35), (30, 40), (31, 39), (33, 44), (36, 46), (37, 47)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 13, 14, 9, 15, 13, 1, 16, 16, 0, 17, 7, 10, 18, 4, 17, 3, 19, 20, 11, 21, 5, 18, 22, 23, 12, 20, 19, 15, 8, 6, 21, 14, 22, 23]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 3]
      [0, 7, 10, 13, 19, 22, 29, 32, 38, 41, 46]
      10 14 2 12 46 8 = true := by
  decide +kernel

private theorem case_21 :
    Frame 24
      (Fin.lastCases 2 (fun i => bucketDeg 0 2 8 0 i - (if i = (2 : Fin 10) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 12 0 0 2 j - (if j = (12 : Fin 14) then 2 else 0)))
      (Fin.last (0 + 2 + 8 + 0))
      (Fin.last (12 + 0 + 0 + 2))
      (Fin.castSucc (⟨2, by omega⟩ : Fin (0 + 2 + 8 + 0)))
      (Fin.castSucc (⟨12, by omega⟩ : Fin (12 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 10 < 11) (by omega : 14 < 15)
    (by omega : 2 < 11) (by omega : 12 < 15) map_21
  have hd : (fun i : Fin 11 => ([4, 4, 3, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 2 8 0 i - (if i = (2 : Fin 10) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 15 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 12 0 0 2 j - (if j = (12 : Fin 14) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_21 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 7750)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59594) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 2) (c2 := 8)
    (e0 := 12) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 24 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_21


private theorem map_22 :
    checkMap 30 13 19
      [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2]
      [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]
      [0, 3, 8, 13, 18, 23, 28, 33, 38, 43, 48, 53, 58]
      [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 52, 58]
      [40, 11, 19, 48, 14, 33, 12, 39, 37, 43, 20, 1, 6, 34, 4, 52, 53, 31, 41, 2, 10, 47, 25, 50, 42, 22, 46, 55, 58, 59, 32, 17, 30, 5, 13, 57, 44, 8, 49, 7, 0, 18, 24, 9, 36, 56, 26, 21, 3, 38, 23, 54, 15, 16, 51, 27, 45, 35, 28, 29]
      [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12]
      [0, 16, 1, 2, 3, 4, 5, 16, 5, 6, 7, 1, 16, 17, 4, 3, 8, 17, 9, 0, 1, 7, 10, 11, 12, 9, 10, 13, 14, 18, 14, 17, 17, 5, 4, 17, 15, 6, 12, 2, 16, 0, 9, 7, 6, 15, 13, 10, 3, 2, 12, 11, 8, 17, 8, 11, 13, 15, 18, 14]
      [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 2, 1, 0, 3, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 5, 4, 2, 1, 1, 0, 2, 1, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1]
      [0, 41, 19, 2, 20, 11, 3, 49, 39, 4, 15, 48, 5, 34, 14, 6, 8, 33, 9, 44, 37, 10, 21, 43, 16, 54, 52, 18, 42, 25, 22, 26, 47, 23, 51, 55, 24, 38, 50, 27, 56, 46, 28, 59, 30, 36, 45, 57, 1, 12, 7, 40, 13, 35, 53, 17, 32, 31, 29, 58]
      [(0, 40), (1, 11), (2, 19), (3, 48), (4, 14), (5, 33), (6, 12), (7, 39), (8, 37), (9, 43), (10, 20), (13, 34), (15, 52), (16, 53), (17, 31), (18, 41), (21, 47), (22, 25), (23, 50), (24, 42), (26, 46), (27, 55), (28, 58), (29, 59), (30, 32), (35, 57), (36, 44), (38, 49), (45, 56), (51, 54)]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 6, 11, 4, 12, 13, 14, 15, 2, 10, 16, 17, 18, 19, 17, 20, 21, 22, 23, 24, 14, 24, 5, 11, 25, 26, 8, 27, 7, 0, 15, 19, 9, 26, 28, 20, 16, 3, 27, 18, 29, 12, 13, 29, 21, 28, 25, 22, 23]
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
      [0, 2, 1, 3, 1, 2, 4, 2, 1, 2, 2, 3, 5]
      [0, 7, 11, 15, 19, 24, 31, 37, 40, 43, 49, 54, 58]
      12 18 0 16 58 1 = true := by
  decide +kernel

private theorem case_22 :
    Frame 30
      (Fin.lastCases 2 (fun i => bucketDeg 0 0 12 0 i - (if i = (0 : Fin 12) then 2 else 0)))
      (Fin.lastCases 2 (fun j => bucketDeg 16 0 0 2 j - (if j = (16 : Fin 18) then 2 else 0)))
      (Fin.last (0 + 0 + 12 + 0))
      (Fin.last (16 + 0 + 0 + 2))
      (Fin.castSucc (⟨0, by omega⟩ : Fin (0 + 0 + 12 + 0)))
      (Fin.castSucc (⟨16, by omega⟩ : Fin (16 + 0 + 0 + 2))) := by
  have h := frame_of_map (by omega : 12 < 13) (by omega : 18 < 19)
    (by omega : 0 < 13) (by omega : 16 < 19) map_22
  have hd : (fun i : Fin 13 => ([3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2]).getD i.1 0) = Fin.lastCases 2 (fun i => bucketDeg 0 0 12 0 i - (if i = (0 : Fin 12) then 2 else 0)) := by
    funext i; fin_cases i <;> rfl
  have ht : (fun j : Fin 19 => ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 6, 2]).getD j.1 0) = Fin.lastCases 2 (fun j => bucketDeg 16 0 0 2 j - (if j = (16 : Fin 18) then 2 else 0)) := by
    funext j; fin_cases j <;> rfl
  rw [hd, ht] at h
  exact h

theorem solve_22 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card)
    (hS : ∀ i ∈ S, 3 ≤ d i) (hT : ∀ j ∈ T, 3 ≤ t j)
    (hsd : ∑ i ∈ S, d i = 2 * (S.card + T.card))
    (hst : ∑ j ∈ T, t j = 2 * (S.card + T.card))
    (hp : ∑ i ∈ S, 31 ^ (d i - 3) = 11532)
    (hq : ∑ j ∈ T, 31 ^ (t j - 3) = 59598) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧
      Frame e
        (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))
        (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))
        x y u v := by
  have hShi := le_six_of_sig hp (by norm_num)
  have hThi := le_six_of_sig hq (by norm_num)
  obtain ⟨hSc, hSd, hSp⟩ := sum_partition_3456 S d hS hShi
  obtain ⟨hTc, hTd, hTq⟩ := sum_partition_3456 T t hT hThi
  rw [hsd, hSc, hTc] at hSd
  rw [hst, hSc, hTc] at hTd
  rw [hp] at hSp
  rw [hq] at hTq
  obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := decode_unique
    (c0 := 0) (c1 := 0) (c2 := 12)
    (e0 := 16) (e1 := 0) (e2 := 0) (e3 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
  obtain ⟨eV, heV⟩ := equiv_of_counts S d hS hShi ea0 ea1 ea2 ea3
  obtain ⟨eF, heF⟩ := equiv_of_counts T t hT hThi eb0 eb1 eb2 eb3
  have heq : e = 30 := by rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
  subst heq
  exact transport_frame hx hy eV heV eF heF case_22


end OMA.H4Proof

theorem OMA.solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H4 := by
  intro n m e d t x y S T hx hy he he2 hS hT ⟨hsd, hst, hmem⟩
  dsimp only at hmem
  set p := ∑ i ∈ S, 31 ^ (d i - 3)
  set q := ∑ j ∈ T, 31 ^ (t j - 3)
  have hpair : ∀ P Q : ℕ, (min p q, max p q) = (P, Q) → (p = P ∧ q = Q) ∨ (p = Q ∧ q = P) := by
    intro P Q h
    have hm1 : min p q = P := congrArg Prod.fst h
    have hm2 : max p q = Q := congrArg Prod.snd h
    by_cases hle : p ≤ q
    · exact Or.inl ⟨by simpa [Nat.min_eq_left hle] using hm1, by simpa [Nat.max_eq_right hle] using hm2⟩
    · have hle' : q ≤ p := by omega
      exact Or.inr ⟨by simpa [Nat.max_eq_left hle'] using hm2, by simpa [Nat.min_eq_right hle'] using hm1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | hmem
  · rcases hpair 2 29791 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_0 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_0 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 31 31 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    all_goals
      have hShi := OMA.H4Proof.le_six_of_sig hp (by norm_num)
      have hThi := OMA.H4Proof.le_six_of_sig hq (by norm_num)
      obtain ⟨hSc, hSd, hSp⟩ := OMA.H4Proof.sum_partition_3456 S d hS hShi
      obtain ⟨hTc, hTd, hTq⟩ := OMA.H4Proof.sum_partition_3456 T t hT hThi
      rw [hsd, hSc, hTc] at hSd
      rw [hst, hSc, hTc] at hTd
      change p = _ at hSp; rw [hp] at hSp
      change q = _ at hTq; rw [hq] at hTq
      obtain ⟨ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3⟩ := OMA.H4Proof.decode_unique
        (c0 := 0) (c1 := 1) (c2 := 0)
        (e0 := 0) (e1 := 1) (e2 := 0) (e3 := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hSd.symm hTd.symm (hSp.symm.trans (by decide)) (hTq.symm.trans (by decide))
      rw [he, hSc, hTc, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3] at he2
      omega
  rcases hmem with h | hmem
  · rcases hpair 33 1922 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_2 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_2 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 124 1924 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_3 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_3 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 186 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_4 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_4 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 962 962 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_5 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_5 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1086 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_6 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_6 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1926 2015 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_7 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_7 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1928 3906 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_8 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_8 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1930 5797 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_9 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_9 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1932 7688 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_10 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_10 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 1986 59586 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_11 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_11 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2046 30757 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_12 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_12 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2077 59588 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_13 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_13 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 2977 59588 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_14 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_14 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 3937 30759 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_15 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_15 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 3968 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_16 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_16 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 4868 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_17 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_17 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 5768 59590 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_18 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_18 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 5828 30761 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_19 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_19 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 7719 30763 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_20 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_20 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hmem with h | hmem
  · rcases hpair 7750 59594 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact OMA.H4Proof.solve_21 hx hy he hS hT hsd hst hp hq
    · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_21 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
        (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
      exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
  rcases hpair 11532 59598 hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact OMA.H4Proof.solve_22 hx hy he hS hT hsd hst hp hq
  · obtain ⟨v, u, hv, hu, hf⟩ := OMA.H4Proof.solve_22 (e := e) hy hx (by rw [he, Nat.add_comm]) hT hS
      (by rw [hst, Nat.add_comm]) (by rw [hsd, Nat.add_comm]) hq hp
    exact ⟨u, v, hu, hv, OMA.H4Proof.swap_frame hf⟩
