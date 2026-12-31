import OMAStatements.S_mo_179424_c2

open OMA.S_mo_179424_c2

namespace OMA.P_mo_179424_c2

private def shiftParabola (p c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p).image (fun x => (x, (x ^ 2 + c) % p))

private def unionParabolas (p k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).biUnion (shiftParabola p)

private lemma det_eq_zero_of_line {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    {a b c : ℕ × ℕ}
    (ha : A * (a.1 : ℝ) + B * (a.2 : ℝ) + C = 0)
    (hb : A * (b.1 : ℝ) + B * (b.2 : ℝ) + C = 0)
    (hc : A * (c.1 : ℝ) + B * (c.2 : ℝ) + C = 0) :
    (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
      (c.1 : ℤ) * ((a.2 : ℤ) - b.2) = 0 := by
  have hr : (a.1 : ℝ) * ((b.2 : ℝ) - c.2) + (b.1 : ℝ) * ((c.2 : ℝ) - a.2) +
      (c.1 : ℝ) * ((a.2 : ℝ) - b.2) = 0 := by
    rcases hAB with hA | hB
    · have : A * ((a.1 : ℝ) * ((b.2 : ℝ) - c.2) + (b.1 : ℝ) * ((c.2 : ℝ) - a.2) +
          (c.1 : ℝ) * ((a.2 : ℝ) - b.2)) = 0 := by
        linear_combination (b.2 - c.2) * ha + (c.2 - a.2) * hb + (a.2 - b.2) * hc
      exact (mul_eq_zero.mp this).resolve_left hA
    · have : B * ((a.1 : ℝ) * ((b.2 : ℝ) - c.2) + (b.1 : ℝ) * ((c.2 : ℝ) - a.2) +
          (c.1 : ℝ) * ((a.2 : ℝ) - b.2)) = 0 := by
        linear_combination (c.1 - b.1) * ha + (a.1 - c.1) * hb + (b.1 - a.1) * hc
      exact (mul_eq_zero.mp this).resolve_left hB
  exact_mod_cast hr

private lemma shiftParabola_no_three {p c : ℕ} (hp : p.Prime)
    {a b d : ℕ × ℕ} (ha : a ∈ shiftParabola p c) (hb : b ∈ shiftParabola p c)
    (hd : d ∈ shiftParabola p c) (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a) :
    (a.1 : ℤ) * ((b.2 : ℤ) - d.2) + (b.1 : ℤ) * ((d.2 : ℤ) - a.2) +
      (d.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
  have hxy : x ≠ y := fun h => hab (by subst h; rfl)
  have hyz : y ≠ z := fun h => hbd (by subst h; rfl)
  have hzx : z ≠ x := fun h => hda (by subst h; rfl)
  have hxy_z : (x : ZMod p) ≠ (y : ZMod p) := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' x y p).mp h
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx), Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at this
    exact hxy this
  have hyz_z : (y : ZMod p) ≠ (z : ZMod p) := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' y z p).mp h
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy), Nat.mod_eq_of_lt (Finset.mem_range.mp hz)] at this
    exact hyz this
  have hzx_z : (z : ZMod p) ≠ (x : ZMod p) := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' z x p).mp h
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hz), Nat.mod_eq_of_lt (Finset.mem_range.mp hx)] at this
    exact hzx this
  intro hzero
  have hz0 : ((x : ZMod p) * ((y : ZMod p) ^ 2 + c - ((z : ZMod p) ^ 2 + c)) +
      (y : ZMod p) * ((z : ZMod p) ^ 2 + c - ((x : ZMod p) ^ 2 + c)) +
      (z : ZMod p) * ((x : ZMod p) ^ 2 + c - ((y : ZMod p) ^ 2 + c))) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hzero
    push_cast [ZMod.natCast_mod] at this
    exact this
  have hfac : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
    linear_combination hz0
  rcases mul_eq_zero.mp hfac with h1 | h3
  · rcases mul_eq_zero.mp h1 with h1' | h2'
    · exact hxy_z (sub_eq_zero.mp h1')
    · exact hyz_z (sub_eq_zero.mp h2')
  · exact hzx_z (sub_eq_zero.mp h3)

private lemma shiftParabola_card (p c : ℕ) : (shiftParabola p c).card = p := by
  unfold shiftParabola
  rw [Finset.card_image_of_injOn]
  · simp
  · intro x _ y _ h; exact congrArg Prod.fst h

private lemma unionParabolas_card {p k : ℕ} (hkp : k ≤ p) : (unionParabolas p k).card = k * p := by
  unfold unionParabolas
  rw [Finset.card_biUnion]
  · simp [shiftParabola_card]
  · intro c1 hc1 c2 hc2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨x2, _, heq⟩ := Finset.mem_image.mp hz2
    have hx : x2 = x1 := congrArg Prod.fst heq
    subst hx
    have hmod : (x2 ^ 2 + c2) % p = (x2 ^ 2 + c1) % p := congrArg Prod.snd heq
    have hz : ((x2 ^ 2 + c2 : ℕ) : ZMod p) = ((x2 ^ 2 + c1 : ℕ) : ZMod p) := by
      have := (ZMod.natCast_eq_natCast_iff' (x2 ^ 2 + c2) (x2 ^ 2 + c1) p).mpr hmod
      exact this
    push_cast at hz
    have hc_z : (c2 : ZMod p) = (c1 : ZMod p) := add_left_cancel hz
    have hc_mod := (ZMod.natCast_eq_natCast_iff' c2 c1 p).mp hc_z
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hc2) hkp),
        Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hc1) hkp)] at hc_mod
    exact hne hc_mod.symm

private lemma unionParabolas_lineBound {p k M : ℕ} (hp : p.Prime) (h2k : 2 * k ≤ M) :
    LineBound (unionParabolas p k) (M : ℝ) := by
  intro A B C hAB
  have hnat : ((unionParabolas p k).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0)).card ≤ M := by
    have hsub : (unionParabolas p k).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0) =
        (Finset.range k).biUnion (fun c =>
          (shiftParabola p c).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, unionParabolas]
      exact ⟨fun ⟨⟨a, ha, hz⟩, hl⟩ => ⟨a, ha, hz, hl⟩, fun ⟨a, ha, hz, hl⟩ => ⟨⟨a, ha, hz⟩, hl⟩⟩
    rw [hsub]
    calc ((Finset.range k).biUnion (fun c =>
            (shiftParabola p c).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0))).card
        ≤ ∑ c ∈ Finset.range k,
            ((shiftParabola p c).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Finset.range k, 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_contra hgt
          push Not at hgt
          set T := (shiftParabola p c).filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0)
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
          obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
            0 < ((T.erase a).erase b).card)
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
          have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
          have haT := Finset.mem_filter.mp ha
          have hbT := Finset.mem_filter.mp (Finset.mem_erase.mp hb).2
          have hdT := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
          have hdet := det_eq_zero_of_line hAB haT.2 hbT.2 hdT.2
          exact shiftParabola_no_three hp haT.1 hbT.1 hdT.1 hba.symm hdb.symm hda hdet
      _ = 2 * k := by simp [mul_comm]
      _ ≤ M := h2k
  exact_mod_cast hnat

private lemma upper_bound_nat {n M : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n) (hL : LineBound S (M : ℝ)) :
    S.card ≤ (n + 1) * M := by
  have hsub : S ⊆ (Finset.Icc 0 n).biUnion (fun x => S.filter (fun z => z.1 = x)) := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨z.1, (Finset.mem_product.mp (hS hz)).1,
      Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  calc S.card
      ≤ ((Finset.Icc 0 n).biUnion (fun x => S.filter (fun z => z.1 = x))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Finset.Icc 0 n, (S.filter (fun z => z.1 = x)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Finset.Icc 0 n, M := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hline := hL 1 0 (-(x : ℝ)) (Or.inl one_ne_zero)
        have heq : S.filter (fun z => z.1 = x) =
            S.filter (fun z => (1 : ℝ) * (z.1 : ℝ) + 0 * (z.2 : ℝ) + (-(x : ℝ)) = 0) := by
          ext z; simp [add_neg_eq_zero]
        rw [heq]
        exact_mod_cast hline
    _ = (n + 1) * M := by simp

private lemma lower_bound_nat {n M : ℕ} (hn : 2 ≤ n) (_hM2 : 2 ≤ M) (hMn : M ≤ n + 1) :
    ∃ S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n,
      LineBound S (M : ℝ) ∧
      (M / 2) * (n / 2 + 1) ≤ S.card := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  set k := M / 2
  have hkp : k ≤ p := by omega
  refine ⟨unionParabolas p k, ?_, unionParabolas_lineBound hp (by omega), ?_⟩
  · intro z hz
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxp : x < p := Finset.mem_range.mp hx
    have hyp : (x ^ 2 + c) % p < p := Nat.mod_lt _ hp.pos
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · rw [unionParabolas_card hkp]
    exact Nat.mul_le_mul_left k (by omega)

end OMA.P_mo_179424_c2

theorem OMA.solution : type_of% @OMA.S_mo_179424_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε1 n hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra h
      push Not at h
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
      subst hn0
      rw [Nat.cast_zero, Real.zero_rpow hε0.ne'] at hn4
      norm_num at hn4
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by
        have hpos : 0 < n := by exact_mod_cast hn_pos
        omega
      subst hn1
      simp at hn4
    have hpow_le : (n : ℝ) ^ ε ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hε1.le
        _ = (n : ℝ) := Real.rpow_one _
    have hpow_eq : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    constructor
    · set M := Nat.floor ((n : ℝ) ^ ε)
      have hM_le_r : (M : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
      have hM_gt : (n : ℝ) ^ ε - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
      have hM_ge4 : 4 ≤ M := Nat.le_floor hn4
      have hMn : M ≤ n + 1 := by
        have : (M : ℝ) ≤ (n : ℝ) := hM_le_r.trans hpow_le
        have : M ≤ n := by exact_mod_cast this
        omega
      obtain ⟨S, hSsub, hSL, hScard⟩ := OMA.P_mo_179424_c2.lower_bound_nat hn_ge2 (by omega) hMn
      refine ⟨S, hSsub, fun A B C hAB => (hSL A B C hAB).trans hM_le_r, ?_⟩
      have hk_r : (n : ℝ) ^ ε / 4 ≤ ((M / 2 : ℕ) : ℝ) := by
        have h1 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show M ≤ 2 * (M / 2) + 1 by omega)
        linarith
      have hp_r : (n : ℝ) / 2 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n / 2 + 1) by omega)
        linarith
      calc (1 : ℝ) / 8 * (n : ℝ) ^ (1 + ε)
          = ((n : ℝ) ^ ε / 4) * ((n : ℝ) / 2) := by rw [hpow_eq]; ring
        _ ≤ ((M / 2 : ℕ) : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) :=
            mul_le_mul hk_r hp_r (by positivity) (by positivity)
        _ ≤ (S.card : ℝ) := by exact_mod_cast hScard
    · intro S hSsub hSL
      set M := Nat.floor ((n : ℝ) ^ ε)
      have hM_le_r : (M : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
      have hSLM : LineBound S (M : ℝ) := by
        intro A B C hAB
        have hcard_le := hSL A B C hAB
        exact_mod_cast Nat.le_floor hcard_le
      have hnat := OMA.P_mo_179424_c2.upper_bound_nat hSsub hSLM
      have h1 : (S.card : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) ^ ε := by
        calc (S.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hnat
          _ ≤ ((n : ℝ) + 1) * (n : ℝ) ^ ε := by push_cast; exact mul_le_mul_of_nonneg_left hM_le_r (by positivity)
      refine ⟨h1, h1.trans ?_⟩
      rw [hpow_eq]
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      nlinarith
  · intro n M hn hM2 hMn
    exact ⟨OMA.P_mo_179424_c2.lower_bound_nat hn hM2 hMn,
      fun S hSsub hSL => OMA.P_mo_179424_c2.upper_bound_nat hSsub hSL⟩
  · intro p hp
    have heq : points p = OMA.P_mo_179424_c2.shiftParabola p 0 := by
      simp [points, OMA.P_mo_179424_c2.shiftParabola]
    rw [heq]
    refine ⟨OMA.P_mo_179424_c2.shiftParabola_card p 0, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
    · intro a ha b hb c hc hab hbc hca
      exact OMA.P_mo_179424_c2.shiftParabola_no_three hp ha hb hc hab hbc hca
