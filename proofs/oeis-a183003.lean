import OMAStatements.S_oeis_a183003
import Mathlib

open Finset OMA.S_oeis_a183003

private lemma stepA (k : ℕ) (hk : 1 ≤ k) :
    A072670 (k - 1) = ((k.divisors.filter (fun d => d * d ≤ k)).filter (2 ≤ ·)).card := by
  unfold A072670
  refine card_bij' (fun p _ => p.1 + 1) (fun d _ => (d - 1, k / d - 1)) ?_ ?_ ?_ ?_
  · intro p hp; simp at hp; simp only [mem_filter, Nat.mem_divisors]
    have hk' : k = (p.1 + 1) * (p.2 + 1) := by ring_nf; omega
    exact ⟨⟨⟨⟨p.2 + 1, hk'⟩, by omega⟩, by rw [hk']; gcongr <;> omega⟩, by omega⟩
  · intro d hd; simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨⟨e, he⟩, _⟩, h⟩, h2⟩ := hd
    have hd0 : 0 < d := by omega
    have hde : d ≤ e := Nat.le_of_mul_le_mul_left (he ▸ h) hd0
    rw [he, Nat.mul_div_cancel_left _ hd0]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [mem_filter, mem_product, mem_Icc, Nat.add_sub_cancel]
    have : (d' + 1) * (e' + 1) = d' * e' + d' + e' + 1 := by ring
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> omega
  · intro p hp; simp at hp
    simp [show k = (p.1 + 1) * (p.2 + 1) by ring_nf; omega]
  · intro d hd; simp only [mem_filter, Nat.mem_divisors] at hd; simp; omega

private lemma stepB (k : ℕ) (hk : 1 ≤ k) :
    k.divisors.card + k.divisors.card % 2 - 2
      = 2 * ((k.divisors.filter (fun d => d * d ≤ k)).filter (2 ≤ ·)).card := by
  set s := k.divisors with hs; have h0 : k ≠ 0 := by omega
  have h1 := card_filter_add_card_filter_not (s := s) (fun d => d * d ≤ k)
  have hL : s.filter (fun d => d * d ≤ k) = s.filter (fun d => d * d < k) ∪ s.filter (fun d => d * d = k) := by
    rw [← filter_or]; exact filter_congr fun x _ => by omega
  have h2 := card_union_of_disjoint (disjoint_filter.mpr fun x _ h => by omega : Disjoint (s.filter (fun d => d * d < k)) (s.filter (fun d => d * d = k)))
  rw [← hL] at h2
  have hB : (s.filter (fun d => d * d = k)).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    simp only [mem_filter] at hx hy; exact Nat.mul_self_inj.mp (hx.2.trans hy.2.symm)
  have hG : (s.filter (fun d => ¬ d * d ≤ k)).card = (s.filter (fun d => d * d < k)).card := by
    have hbij : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ d e, d * e = k → 0 < d → 0 < e → P d → Q e) → ∀ d ∈ s.filter P, k / d ∈ s.filter Q := by
      intro P Q _ _ hPQ d hd; simp only [hs, mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, _⟩, h⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      rw [he, Nat.mul_div_cancel_left _ hd0]
      exact ⟨⟨⟨d, by ring⟩, he ▸ h0⟩, hPQ d e he.symm hd0 he0 h⟩
    refine card_bij' (fun d _ => k / d) (fun d _ => k / d)
      (hbij _ _ fun d e he hd0 he0 h => by nlinarith)
      (hbij _ _ fun d e he hd0 he0 h => by nlinarith)
      ?_ ?_
    all_goals (intro d hd; simp only [hs, mem_filter, Nat.mem_divisors] at hd; exact Nat.div_div_self hd.1.1 h0)
  have h3 := card_filter_add_card_filter_not (s := s.filter (fun d => d * d ≤ k)) (2 ≤ ·)
  have hO : ((s.filter (fun d => d * d ≤ k)).filter (¬ 2 ≤ ·)).card = 1 :=
    card_eq_one.mpr ⟨1, by
      ext x; simp only [hs, mem_filter, Nat.mem_divisors, mem_singleton]
      exact ⟨fun ⟨⟨⟨hx, _⟩, _⟩, h⟩ => by have : x ≠ 0 := (by rintro rfl; simp at hx; omega); omega,
        fun h => h ▸ ⟨⟨⟨one_dvd _, h0⟩, by omega⟩, by omega⟩⟩⟩
  omega

private lemma sumeq (n : ℕ) : A183002 n = 2 * ∑ m ∈ range n, A072670 m := by
  induction n with
  | zero => simp [A183002]
  | succ n ih =>
    unfold A183002 at ih ⊢
    rw [sum_Icc_succ_top (by omega), ih, A161840, stepB (n + 1) (by omega), ← stepA (n + 1) (by omega), sum_range_succ]
    simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a183003.main := fun n _ => by simp [a, sumeq]
