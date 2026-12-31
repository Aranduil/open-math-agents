import OMAStatements.S_oeis_a363413
import Mathlib

open OMA.S_oeis_a363413 Finset
open scoped QuadraticAlgebra

private abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0
private def B (R : Type) [CommRing R] (n : ℕ) : Q R := ∏ k ∈ range n, ⟨1, 2 * k⟩

private lemma ftest (p : ℕ) : TypeOne p ↔ p.Prime ∧ p % 4 ≠ 1 ∧ ∀ n ≤ p, (B (ZMod p) n).re ≠ 0 := by
  have val (n : ℕ) : a n = ((B ℤ (n + 1)).re : ℝ) := by
    let f : Q ℤ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨Complex.I, by simp⟩
    have h : f (B ℤ (n + 1)) = ∏ k ∈ range (n + 1), (1 + (k : ℂ) * (2 * Complex.I)) := by
      rw [B, map_prod]; exact prod_congr rfl fun _ _ => by simp [f, QuadraticAlgebra.lift]; ring
    unfold a; rw [show Icc 0 n = range (n + 1) by ext; simp, ← h]; simp [f, QuadraticAlgebra.lift]
  have cb (n : ℕ) : B (ZMod p) n = ⟨((B ℤ n).re : ZMod p), ((B ℤ n).im : ZMod p)⟩ := by
    induction n with | zero => ext <;> simp [B] | succ n ih => simp only [B, prod_range_succ] at ih ⊢; rw [ih]; ext <;> simp
  have aux (n : ℕ) : (B (ZMod p) (n + 1)).re = 0 ↔ ∃ q : ℤ, a n = p * q := by
    rw [cb, val, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact exists_congr fun _ => by norm_cast
  have tiff : TypeOne p ↔ p.Prime ∧ ∀ n, (B (ZMod p) n).re ≠ 0 :=
    and_congr_right fun hp => ⟨fun h n => match n with
      | 0 => by have : Fact p.Prime := ⟨hp⟩; simp [B]
      | n + 1 => mt (aux n).mp (h n), fun h n => mt (aux n).mpr (h (n + 1))⟩
  have br (hp : p.Prime) : (B (ZMod p) p).im = 0 := by
    by_cases h2 : p = 2
    · subst p; decide
    have : Fact p.Prime := ⟨hp⟩
    have ref : star (B (ZMod p) (p + 1)) = B (ZMod p) (p + 1) := by
      unfold B; rw [star_prod, ← prod_range_reflect _ (p + 1)]
      exact prod_congr rfl fun k hk => by simp [Nat.cast_sub (show k ≤ p by simpa using mem_range.mp hk)]
    apply (Ring.eq_self_iff_eq_zero_of_char_ne_two (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])).mp
    have him := congrArg QuadraticAlgebra.im ref; rw [QuadraticAlgebra.im_star] at him
    simpa [B, prod_range_succ] using him
  rw [tiff]
  refine ⟨fun ⟨hp, h⟩ => ⟨hp, fun hs => h p ?_, fun n _ => h n⟩, fun ⟨hp, _, h⟩ => ⟨hp, fun n => ?_⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    let k := (r / 2).val
    have hk : 2 * (k : ZMod p) = r := by simp [k]; field_simp
    have hz : (B (ZMod p) p).norm = 0 := by
      rw [B, map_prod]; refine prod_eq_zero (mem_range.mpr (ZMod.val_lt (r / 2))) ?_
      change 1 * 1 + 0 * 1 * (2 * (k : ZMod p)) - (-1) * (2 * (k : ZMod p)) * (2 * (k : ZMod p)) = 0
      rw [hk]; linear_combination -hr
    simpa [QuadraticAlgebra.norm_def, br hp] using hz
  · have : Fact p.Prime := ⟨hp⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ p
      · exact h n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ n)
      rw [show B (ZMod p) (p + m) = B (ZMod p) p * B (ZMod p) m by simp [B, prod_range_add], QuadraticAlgebra.re_mul, br hp]
      simpa using mul_ne_zero (h p le_rfl) (ih m (by have := hp.pos; omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a363413.main := by
  ext p; change TypeOne p ∧ p ≤ 79 ↔ _; rw [ftest]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : p ≤ 79
  · simp only [h, and_true]; revert p; decide +kernel
  · omega
