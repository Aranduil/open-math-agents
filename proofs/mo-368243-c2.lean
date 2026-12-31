import OMAStatements.S_mo_368243_c2
import Mathlib

namespace MK368
open Polynomial OMA.S_mo_368243_c2

variable {p : ℕ} [hpf : Fact p.Prime]

theorem two_ne (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp h2
  subst this
  exact absurd hp (by decide)

theorem four_ne (hp : Odd p) : (4 : ZMod p) ≠ 0 := by
  have h := two_ne hp
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]
  exact mul_ne_zero h h

theorem bb_nonsq (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) : ¬ IsSquare (bb a) := by
  rintro ⟨s, hs⟩
  have h2 := two_ne hp
  have hroot : IsRoot ((X : (ZMod p)[X]) ^ 2 + C a * X + 1) (-a / 2 + s) := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    have : s * s = a ^ 2 / 4 - 1 := by rw [← hs]; simp only [bb]
    have h4 := four_ne hp
    field_simp
    field_simp at this
    linear_combination this
  have h1 := degree_eq_one_of_irreducible_of_root ha hroot
  have hdeg : ((X : (ZMod p)[X]) ^ 2 + C a * X + 1).degree = 2 := by compute_degree!
  rw [hdeg] at h1
  exact absurd h1 (by decide)

theorem two_add_ne (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) : 2 + a ≠ 0 := by
  intro h
  apply bb_nonsq hp ha
  have : a = -2 := by linear_combination h
  refine ⟨0, ?_⟩
  simp only [bb, this]
  have h4 := four_ne hp
  field_simp
  ring

theorem shift_eq (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) (uv : ZMod p × ZMod p) :
    psi a (shift a uv) = normForm a uv - (2 + a)⁻¹ := by
  have h2 := two_ne hp
  have h3 := two_add_ne hp ha
  have h4 := four_ne hp
  simp only [psi, shift, normForm, bb]
  field_simp
  ring

theorem nonsq_mul {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  have hy0 : y ≠ 0 := fun h => hy (h ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hx0 hy0), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hx, quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  norm_num

theorem nonsq_div {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x / y) := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ IsSquare.zero)
  obtain ⟨r, hr⟩ := nonsq_mul hx hy
  refine ⟨r / y, ?_⟩
  field_simp
  rw [hr]
  ring

theorem half_rep (hp : Odd p) (s : ZMod p) :
    ∃ t : ℕ, t ≤ (p - 1) / 2 ∧ (t : ZMod p) ^ 2 = s ^ 2 := by
  obtain ⟨k, hk⟩ := hp
  have hv := ZMod.val_lt s
  by_cases h : s.val ≤ (p - 1) / 2
  · exact ⟨s.val, h, by rw [ZMod.natCast_zmod_val]⟩
  · refine ⟨p - s.val, by omega, ?_⟩
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

theorem half_inj (hp : Odd p) {s t : ℕ} (hs : s ≤ (p - 1) / 2) (ht : t ≤ (p - 1) / 2)
    (h : (s : ZMod p) ^ 2 = (t : ZMod p) ^ 2) : s = t := by
  obtain ⟨k, hk⟩ := hp
  have h' : ((s : ZMod p) - t) * ((s + t : ℕ) : ZMod p) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · have := (ZMod.natCast_eq_natCast_iff' s t p).mp (sub_eq_zero.mp h1)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · rw [ZMod.natCast_eq_zero_iff] at h1
    rcases Nat.eq_zero_or_pos (s + t) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 h1
      omega

theorem core (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) (w : ZMod p × ZMod p)
    (hw : ¬ IsSquare (normForm a w)) :
    Set.BijOn (psi a) (reps a w : Set _) {t | t ≠ 0} := by
  have hN0 : normForm a w ≠ 0 := fun e => hw (e ▸ IsSquare.zero)
  have v1 : ∀ t : ℕ, psi a (shift a ((t : ZMod p), 0)) = (t : ZMod p) ^ 2 - (2 + a)⁻¹ := by
    intro t; rw [shift_eq hp ha]; simp [normForm]
  have v2 : ∀ t : ℕ, psi a (shift a ((t : ZMod p) * w.1, (t : ZMod p) * w.2)) =
      (t : ZMod p) ^ 2 * normForm a w - (2 + a)⁻¹ := by
    intro t; rw [shift_eq hp ha]; simp only [normForm]; ring
  have mem : ∀ x, x ∈ reps a w ↔ ((∃ t, t ≤ (p - 1) / 2 ∧ shift a ((t : ZMod p), 0) = x) ∨
      (∃ t, 1 ≤ t ∧ t ≤ (p - 1) / 2 ∧
        shift a ((t : ZMod p) * w.1, (t : ZMod p) * w.2) = x)) ∧ psi a x ≠ 0 := by
    intro x
    obtain ⟨k, hk⟩ := hp
    simp only [reps, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1 | ⟨t, ht, rfl⟩, h2⟩
      · obtain ⟨t, ht, rfl⟩ := h1
        exact ⟨Or.inl ⟨t, by omega, rfl⟩, h2⟩
      · exact ⟨Or.inr ⟨t, ht.1, ht.2, rfl⟩, h2⟩
    · rintro ⟨h1 | ⟨t, ht1, ht2, rfl⟩, h2⟩
      · obtain ⟨t, ht, rfl⟩ := h1
        exact ⟨Or.inl ⟨t, by omega, rfl⟩, h2⟩
      · exact ⟨Or.inr ⟨t, ⟨ht1, ht2⟩, rfl⟩, h2⟩
  refine ⟨fun x hx => ((mem x).mp hx).2, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨hx1, _⟩ := (mem x).mp hx
    obtain ⟨hy1, _⟩ := (mem y).mp hy
    rcases hx1 with ⟨s, hs, rfl⟩ | ⟨s, hs1, hs, rfl⟩ <;>
      rcases hy1 with ⟨t, ht, rfl⟩ | ⟨t, ht1, ht, rfl⟩
    · rw [v1, v1] at hxy
      rw [half_inj hp hs ht (by linear_combination hxy)]
    · exfalso
      rw [v1, v2] at hxy
      have ht0 : (t : ZMod p) ≠ 0 := by
        intro e
        rw [ZMod.natCast_eq_zero_iff] at e
        have := Nat.le_of_dvd (by omega) e
        obtain ⟨k, hk⟩ := hp
        omega
      apply hw
      refine ⟨(s : ZMod p) / t, ?_⟩
      field_simp
      linear_combination -hxy
    · exfalso
      rw [v2, v1] at hxy
      have hs0 : (s : ZMod p) ≠ 0 := by
        intro e
        rw [ZMod.natCast_eq_zero_iff] at e
        have := Nat.le_of_dvd (by omega) e
        obtain ⟨k, hk⟩ := hp
        omega
      apply hw
      refine ⟨(t : ZMod p) / s, ?_⟩
      field_simp
      linear_combination hxy
    · rw [v2, v2] at hxy
      have : (s : ZMod p) ^ 2 = (t : ZMod p) ^ 2 := by
        have : ((s : ZMod p) ^ 2 - (t : ZMod p) ^ 2) * normForm a w = 0 := by
          linear_combination hxy
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hN0)
      rw [half_inj hp hs ht this]
  · intro d hd
    have hd : d ≠ 0 := hd
    by_cases hz : IsSquare (d + (2 + a)⁻¹)
    · obtain ⟨s, hs⟩ := hz
      obtain ⟨t, ht, hts⟩ := half_rep hp s
      refine ⟨shift a ((t : ZMod p), 0), (mem _).mpr ⟨Or.inl ⟨t, ht, rfl⟩, ?_⟩, ?_⟩
      · rw [v1, hts, sq, ← hs]; simpa using hd
      · rw [v1, hts, sq, ← hs]; ring
    · obtain ⟨s, hs⟩ := nonsq_div hz hw
      obtain ⟨t, ht, hts⟩ := half_rep hp s
      have hval : (t : ZMod p) ^ 2 * normForm a w = d + (2 + a)⁻¹ := by
        rw [hts, sq, ← hs]; field_simp
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with e | e
        · exfalso; subst e
          apply hz; rw [← hval]; simp
        · exact e
      refine ⟨shift a ((t : ZMod p) * w.1, (t : ZMod p) * w.2),
        (mem _).mpr ⟨Or.inr ⟨t, ht1, ht, rfl⟩, ?_⟩, ?_⟩
      · rw [v2, hval]; simpa using hd
      · rw [v2, hval]; ring

theorem card_eq (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) (w : ZMod p × ZMod p)
    (hw : ¬ IsSquare (normForm a w)) : (reps a w).card = p - 1 := by
  have hb := core hp ha w hw
  have himg : (reps a w).image (psi a) = Finset.univ.erase 0 := by
    ext d
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hb.mapsTo hx
    · intro hd
      obtain ⟨x, hx, e⟩ := hb.surjOn (show d ∈ {t : ZMod p | t ≠ 0} from hd)
      exact ⟨x, hx, e⟩
  rw [← Finset.card_image_of_injOn hb.injOn, himg, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]

theorem t0_spec (hp : Odd p) {a : ZMod p}
    (ha : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) :
    ¬ IsSquare (normForm a (w0 a)) ∧ (p % 4 = 1 → t0 a = 0) := by
  have hb := bb_nonsq hp ha
  have hne : {t : ℕ | ¬ IsSquare ((t : ZMod p) ^ 2 - bb a)}.Nonempty := by
    by_cases h4 : p % 4 = 3
    · have hm1 : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      obtain ⟨β, hβ⟩ := nonsq_mul hm1 hb
      have hβ0 : β ≠ 0 := by
        rintro rfl
        apply hb
        refine ⟨0, ?_⟩
        linear_combination -hβ
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hcon
      have hall : ∀ y : ZMod p, IsSquare (y ^ 2 + 1) := by
        intro y
        have h1 : IsSquare (((y * β).val : ZMod p) ^ 2 - bb a) := by
          by_contra hc; exact hcon _ hc
        rw [ZMod.natCast_zmod_val] at h1
        obtain ⟨r, hr⟩ := h1
        refine ⟨r / β, ?_⟩
        field_simp
        linear_combination hr - hβ
      have hnat : ∀ m : ℕ, IsSquare (m : ZMod p) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          obtain ⟨y, hy⟩ := ih
          have := hall y
          push_cast
          rw [hy, ← sq]
          exact this
      apply hm1
      have := hnat (p - 1)
      rwa [Nat.cast_sub (hpf.out.one_le), ZMod.natCast_self, zero_sub, Nat.cast_one] at this
    · refine ⟨0, ?_⟩
      show ¬ IsSquare (((0 : ℕ) : ZMod p) ^ 2 - bb a)
      have hp1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; exact h4
      intro hsq
      apply hb
      obtain ⟨r, hr⟩ := hp1
      obtain ⟨q, hq⟩ := hsq
      refine ⟨q * r, ?_⟩
      simp at hq
      linear_combination (r * r) * hq - bb a * hr
  have hmem := Nat.sInf_mem hne
  refine ⟨?_, fun h4 => ?_⟩
  · simp only [normForm, w0]
    simpa [t0] using hmem
  · apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    show ¬ IsSquare (((0 : ℕ) : ZMod p) ^ 2 - bb a)
    have hp1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    intro hsq
    apply hb
    obtain ⟨r, hr⟩ := hp1
    obtain ⟨q, hq⟩ := hsq
    refine ⟨q * r, ?_⟩
    simp at hq
    linear_combination (r * r) * hq - bb a * hr

theorem final_thm : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ a : ZMod p,
    Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1) →
    (∀ uv, psi a (shift a uv) = normForm a uv - (2 + a)⁻¹) ∧
    (∀ w, ¬ IsSquare (normForm a w) →
      (reps a w).card = p - 1 ∧ Set.BijOn (psi a) (reps a w : Set _) {t | t ≠ 0}) ∧
    ¬ IsSquare (normForm a (w0 a)) ∧
    (p % 4 = 1 → w0 a = (0, 1)) := by
  intro p _ hp a ha
  refine ⟨shift_eq hp ha, fun w hw => ⟨card_eq hp ha w hw, core hp ha w hw⟩,
    (t0_spec hp ha).1, fun h4 => ?_⟩
  simp only [w0, (t0_spec hp ha).2 h4, Nat.cast_zero]

end MK368

theorem OMA.solution : type_of% @OMA.S_mo_368243_c2.main := MK368.final_thm
