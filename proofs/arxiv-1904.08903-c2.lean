import OMAStatements.S_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

def sg (s : ℤ) : ℤ := if 0 < s then 1 else -1

def band (D : ℕ) (L H : ℤ → ℤ) : Finset ℤ :=
  (Icc (-(|H 1| + |H (-1)|)) (|H 1| + |H (-1)|)).filter (fun s => (s + D) % 4 = 0 ∧
    ((0 < s ∧ L 1 ≤ s ∧ s ≤ H 1) ∨ (s < 0 ∧ L (-1) ≤ -s ∧ -s ≤ H (-1))))

def Good (D : ℕ) (W : Finset ℤ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → (2 * D : ℤ) < |a + b|

instance (D : ℕ) : DecidablePred (Good D) := fun W => by unfold Good; infer_instance

def cnt (D : ℕ) (L H : ℤ → ℤ) (j : ℕ) : ℕ :=
  (((band D L H).powersetCard j).filter (Good D)).card

def Lp (D : ℕ) (s : ℤ) : ℤ → ℤ := fun f => if f = sg s then |s| + 4 else |s| + 2 * D + 4

structure Hyp (D : ℕ) (L H : ℤ → ℤ) : Prop where
  lpos : (D : ℤ) < L 1
  lneg : (D : ℤ) < L (-1)
  rl1 : (L 1 + D) % 4 = 0
  rl2 : (L (-1) - D) % 4 = 0
  dl : |L 1 - L (-1)| ≤ 2 * D + 4
  dh : |H 1 - H (-1)| ≤ 2 * D + 4

lemma mem_band {D : ℕ} {L H : ℤ → ℤ} {s : ℤ} : s ∈ band D L H ↔ (s + D) % 4 = 0 ∧
    ((0 < s ∧ L 1 ≤ s ∧ s ≤ H 1) ∨ (s < 0 ∧ L (-1) ≤ -s ∧ -s ≤ H (-1))) := by
  unfold band; rw [mem_filter, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩
    have a1 := le_abs_self (H 1); have a2 := le_abs_self (H (-1))
    have a3 := abs_nonneg (H 1); have a4 := abs_nonneg (H (-1))
    rcases h.2 with h | h <;> constructor <;> omega

lemma hyp_Lp {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) {s : ℤ} (hs : s ∈ band D L H) :
    Hyp D (Lp D s) H := by
  rw [mem_band] at hs
  have hL1 := h.lpos; have hL2 := h.lneg; have r1 := h.rl1; have r2 := h.rl2
  rcases hs with ⟨hr, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
  · have e1 : sg s = 1 := by simp [sg, h0]
    have ea : |s| = s := abs_of_pos h0
    refine ⟨?_, ?_, ?_, ?_, ?_, h.dh⟩ <;> simp only [Lp, e1, ea] <;> norm_num <;>
      first | omega | (rw [abs_le]; constructor <;> omega) | skip
  · have e1 : sg s = -1 := by simp [sg]; omega
    have ea : |s| = -s := abs_of_neg h0
    refine ⟨?_, ?_, ?_, ?_, ?_, h.dh⟩ <;> simp only [Lp, e1, ea] <;> norm_num <;>
      first | omega | (rw [abs_le]; constructor <;> omega) | skip

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

lemma band_abs {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) {s : ℤ} (hs : s ∈ band D L H) :
    (D : ℤ) < |s| := by
  have := h.lpos; have := h.lneg
  rw [mem_band] at hs
  rcases hs with ⟨-, ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩⟩
  · rw [abs_of_pos h0]; omega
  · rw [abs_of_neg h0]; omega

/-- Membership in the band after a first letter s1. -/
lemma mem_band_Lp {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) {s1 s : ℤ} (h1 : s1 ∈ band D L H) :
    s ∈ band D (Lp D s1) H ↔ s ∈ band D L H ∧ |s1| < |s| ∧ (2 * D : ℤ) < |s + s1| := by
  have hL1 := h.lpos; have hL2 := h.lneg; have r1 := h.rl1; have r2 := h.rl2
  have hdl := abs_le.1 h.dl
  rw [mem_band] at h1
  simp only [mem_band, Lp, sg]
  rcases h1 with ⟨q1, ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩⟩
  · simp only [a0, if_true, abs_of_pos a0]
    norm_num
    constructor
    · rintro ⟨q, ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩⟩
      · refine ⟨⟨q, Or.inl ⟨b0, by omega, b2⟩⟩, ?_, ?_⟩
        · rw [abs_of_pos b0]; omega
        · rw [abs_of_pos (by omega)]; omega
      · refine ⟨⟨q, Or.inr ⟨b0, by omega, b2⟩⟩, ?_, ?_⟩
        · rw [abs_of_neg b0]; omega
        · rw [lt_abs]; right; omega
    · rintro ⟨⟨q, ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩⟩, c1, c2⟩
      · rw [abs_of_pos b0] at c1
        exact ⟨q, Or.inl ⟨b0, by omega, b2⟩⟩
      · rw [abs_of_neg b0] at c1
        have : s + s1 < -(2 * D) := by
          rcases lt_abs.1 c2 with c | c
          · omega
          · omega
        exact ⟨q, Or.inr ⟨b0, by omega, b2⟩⟩
  · have a0' : ¬ (0 < s1) := by omega
    simp only [a0', if_false, abs_of_neg a0]
    norm_num
    constructor
    · rintro ⟨q, ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩⟩
      · refine ⟨⟨q, Or.inl ⟨b0, by omega, b2⟩⟩, ?_, ?_⟩
        · rw [abs_of_pos b0]; omega
        · rw [lt_abs]; left; omega
      · refine ⟨⟨q, Or.inr ⟨b0, by omega, b2⟩⟩, ?_, ?_⟩
        · rw [abs_of_neg b0]; omega
        · rw [abs_of_neg (by omega)]; omega
    · rintro ⟨⟨q, ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩⟩, c1, c2⟩
      · rw [abs_of_pos b0] at c1
        have : 2 * D < s + s1 := by
          rcases lt_abs.1 c2 with c | c
          · omega
          · omega
        exact ⟨q, Or.inl ⟨b0, by omega, b2⟩⟩
      · rw [abs_of_neg b0] at c1
        exact ⟨q, Or.inr ⟨b0, by omega, b2⟩⟩

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

lemma hockey (m : ℕ) : ∀ (N : ℕ) (a : ℤ), a ≤ N →
    ∑ k ∈ range N, ((a - k).toNat).choose (m + 1) = ((a + 1).toNat).choose (m + 2) := by
  intro N
  induction N with
  | zero =>
    intro a ha
    simp only [range_zero, sum_empty]
    rw [Nat.choose_eq_zero_of_lt]; omega
  | succ N ih =>
    intro a ha
    rw [sum_range_succ']
    have e : ∀ k ∈ range N, ((a - ((k + 1 : ℕ) : ℤ)).toNat).choose (m + 1) =
        (((a - 1) - (k : ℤ)).toNat).choose (m + 1) := by
      intro k _; congr 2; push_cast; ring
    rw [sum_congr rfl e, ih (a - 1) (by push_cast at ha; omega)]
    simp only [CharP.cast_eq_zero, sub_zero, sub_add_cancel]
    rcases lt_or_ge a 0 with h | h
    · have h1 : a.toNat = 0 := by omega
      have h2 : (a + 1).toNat = 0 ∨ (a + 1).toNat = 1 := by omega
      rw [h1]; rcases h2 with h2 | h2 <;> rw [h2] <;>
        simp [Nat.choose_eq_zero_of_lt]
    · have h1 : (a + 1).toNat = a.toNat + 1 := by omega
      rw [h1, Nat.choose_succ_succ', add_comm]

lemma pascal_sum (j : ℕ) (a : ℕ → ℕ) :
    ∑ c ∈ range (j + 1), j.choose c * (a c + a (c + 1)) =
      ∑ c ∈ range (j + 2), (j + 1).choose c * a c := by
  rw [sum_range_succ' _ (j + 1)]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right]
  have : ∑ c ∈ range (j + 1), j.choose (c + 1) * a (c + 1) + 1 * a 0 =
      ∑ c ∈ range (j + 1), j.choose c * a c := by
    have := sum_range_succ' (fun c => j.choose c * a c) (j + 1)
    simp only [Nat.choose_zero_right] at this
    rw [← this, sum_range_succ, Nat.choose_succ_self]; ring
  rw [add_assoc, this, ← sum_add_distrib]
  exact sum_congr rfl (fun c _ => by ring)

end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

def S (D : ℕ) (L H : ℤ → ℤ) (j : ℕ) : Finset (Finset ℤ) :=
  ((band D L H).powersetCard j).filter (Good D)

lemma mem_S {D : ℕ} {L H : ℤ → ℤ} {j : ℕ} {W : Finset ℤ} :
    W ∈ S D L H j ↔ W ⊆ band D L H ∧ W.card = j ∧ Good D W := by
  unfold S; rw [mem_filter, mem_powersetCard, and_assoc]

lemma S_succ {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) (j : ℕ) :
    S D L H (j + 1) = (band D L H).biUnion (fun s => (S D (Lp D s) H j).image (insert s)) := by
  ext W
  rw [mem_biUnion]
  constructor
  · intro hW
    rw [mem_S] at hW
    obtain ⟨hsub, hcard, hgood⟩ := hW
    have hne : W.Nonempty := by rw [← card_pos]; omega
    obtain ⟨s, hs, hmin⟩ := exists_min_image W (fun x => |x|) hne
    have hsb := hsub hs
    refine ⟨s, hsb, ?_⟩
    rw [mem_image]
    refine ⟨W.erase s, ?_, insert_erase hs⟩
    rw [mem_S]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_erase] at hx
      rw [mem_band_Lp h hsb]
      have g := hgood x hx.2 s hs hx.1
      refine ⟨hsub hx.2, ?_, g⟩
      have := hmin x hx.2
      rcases lt_or_eq_of_le this with e | e
      · exact e
      · exfalso
        have hD : (0 : ℤ) ≤ 2 * D := by positivity
        rcases abs_eq_abs.1 e with e' | e'
        · exact hx.1 e'.symm
        · rw [show x + s = 0 by linarith, abs_zero] at g; linarith
    · rw [card_erase_of_mem hs]; omega
    · intro a ha b hb hab
      exact hgood a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
  · rintro ⟨s, hs, hW⟩
    rw [mem_image] at hW
    obtain ⟨W', hW', rfl⟩ := hW
    rw [mem_S] at hW' ⊢
    obtain ⟨hsub, hcard, hgood⟩ := hW'
    have key : ∀ x ∈ W', x ∈ band D L H ∧ |s| < |x| ∧ (2 * D : ℤ) < |x + s| :=
      fun x hx => (mem_band_Lp h hs).1 (hsub hx)
    have hns : s ∉ W' := fun hm => lt_irrefl _ (key s hm).2.1
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · exact hs
      · exact (key x hx).1
    · rw [card_insert_of_notMem hns, hcard]
    · intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · rw [add_comm]; exact (key b hb).2.2
      · exact (key a ha).2.2
      · exact hgood a ha b hb hab

lemma cnt_succ {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) (j : ℕ) :
    cnt D L H (j + 1) = ∑ s ∈ band D L H, cnt D (Lp D s) H j := by
  have e : cnt D L H (j + 1) = (S D L H (j + 1)).card := rfl
  rw [e, S_succ h, card_biUnion]
  · refine sum_congr rfl (fun s hs => ?_)
    rw [card_image_of_injOn]
    · rfl
    · intro A hA B hB hAB
      have nA : s ∉ A := fun hm =>
        lt_irrefl _ ((mem_band_Lp h hs).1 ((mem_S.1 (mem_coe.1 hA)).1 hm)).2.1
      have nB : s ∉ B := fun hm =>
        lt_irrefl _ ((mem_band_Lp h hs).1 ((mem_S.1 (mem_coe.1 hB)).1 hm)).2.1
      have := congrArg (fun X => X.erase s) hAB
      simp only [erase_insert nA, erase_insert nB] at this
      exact this
  · intro s1 hs1 s2 hs2 hne
    rw [Function.onFun, disjoint_left]
    intro W h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨W1, hW1, rfl⟩ := h1
    obtain ⟨W2, hW2, e⟩ := h2
    have m2 : s2 ∈ insert s1 W1 := by rw [← e]; exact mem_insert_self _ _
    have m1 : s1 ∈ insert s2 W2 := by rw [e]; exact mem_insert_self _ _
    rw [mem_insert] at m1 m2
    rcases m2 with m2 | m2
    · exact hne m2.symm
    rcases m1 with m1 | m1
    · exact hne m1
    have a1 := ((mem_band_Lp h hs1).1 ((mem_S.1 hW1).1 m2)).2.1
    have a2 := ((mem_band_Lp h hs2).1 ((mem_S.1 hW2).1 m1)).2.1
    exact lt_asymm a1 a2

lemma cnt_zero (D : ℕ) (L H : ℤ → ℤ) : cnt D L H 0 = 1 := by
  unfold cnt; rw [powersetCard_zero, filter_singleton, if_pos]; · rfl
  intro a ha; simp at ha

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

def NN (L H : ℤ → ℤ) (f : ℤ) : ℕ := ((H f - L f) / 4 + 1).toNat

lemma sum_band {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) (g : ℤ → ℕ) :
    ∑ s ∈ band D L H, g s = ∑ k ∈ range (NN L H 1), g (L 1 + 4 * k) +
      ∑ k ∈ range (NN L H (-1)), g (-(L (-1) + 4 * k)) := by
  have hL1 := h.lpos; have hL2 := h.lneg; have r1 := h.rl1; have r2 := h.rl2
  have eb : band D L H = (range (NN L H 1)).image (fun k : ℕ => L 1 + 4 * k) ∪
      (range (NN L H (-1))).image (fun k : ℕ => -(L (-1) + 4 * k)) := by
    ext s
    rw [mem_band, mem_union, mem_image, mem_image]
    simp only [mem_range, NN]
    constructor
    · rintro ⟨hr, ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩⟩
      · left; refine ⟨((s - L 1) / 4).toNat, by omega, by omega⟩
      · right; refine ⟨((-s - L (-1)) / 4).toNat, by omega, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
      · refine ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  rw [eb, sum_union, sum_image, sum_image]
  · intro a _ b _ e; simp only at e; omega
  · intro a _ b _ e; simp only at e; omega
  · rw [disjoint_left]
    intro s h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, e⟩ := h2
    omega

def T (D : ℕ) (L H : ℤ → ℤ) (j : ℕ) : ℕ :=
  ∑ c ∈ range (j + 1), ∑ f ∈ ({1, -1} : Finset ℤ),
    j.choose c * ((H ((-1) ^ c * f) - L f - 2 * D * c) / 4 + 1).toNat.choose (j + 1)

lemma pair_sum (u : ℤ → ℕ) : ∑ f ∈ ({1, -1} : Finset ℤ), u f = u 1 + u (-1) := by
  rw [sum_pair (by norm_num)]

lemma neg_one_pow_mul (c : ℕ) (f : ℤ) : (-1 : ℤ) ^ (c + 1) * (-f) = (-1) ^ c * f := by
  rw [pow_succ]; ring

/-- The sum over first letters on one side. -/
lemma side_sum {D : ℕ} {L H : ℤ → ℤ} (h : Hyp D L H) (j : ℕ) (f : ℤ) (hf : f = 1 ∨ f = -1)
    (Lq : ℕ → ℤ → ℤ) (hLq : ∀ k : ℕ, Lq k f = L f + 4 * k + 4 ∧
      Lq k (-f) = L f + 4 * k + 2 * D + 4) :
    ∑ k ∈ range (NN L H f), T D (Lq k) H j =
      ∑ c ∈ range (j + 2), (j + 1).choose c *
        ((H ((-1) ^ c * f) - L f - 2 * D * c) / 4 + 1).toNat.choose (j + 2) := by
  have hdh := abs_le.1 h.dh
  set ψ : ℕ → ℤ := fun c => (H ((-1) ^ c * f) - L f - 2 * D * c) / 4 with hψ
  have eT : ∀ k : ℕ, T D (Lq k) H j = ∑ c ∈ range (j + 2), (j + 1).choose c *
      ((ψ c - k).toNat).choose (j + 1) := by
    intro k
    rw [← pascal_sum]
    unfold T
    refine sum_congr rfl (fun c _ => ?_)
    have fs : ({1, -1} : Finset ℤ) = {f, -f} := by
      rcases hf with rfl | rfl
      · rfl
      · rw [neg_neg, pair_comm]
    rw [fs, sum_pair (by rcases hf with rfl | rfl <;> norm_num), ← mul_add]
    congr 2
    · congr 2; rw [(hLq k).1]; simp only [hψ]; omega
    · congr 2; rw [(hLq k).2, show (-1 : ℤ) ^ c * -f = (-1) ^ (c + 1) * f by ring]; simp only [hψ]; push_cast
      rw [show (2 * D * (c + 1) : ℤ) = 2 * D * c + 2 * D by ring]
      omega
  rw [sum_congr rfl (fun k _ => eT k), sum_comm]
  refine sum_congr rfl (fun c _ => ?_)
  rw [← mul_sum, hockey]
  simp only [hψ, NN]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, sub_zero]; omega
  · have e1 : (-1 : ℤ) ^ c * f = 1 ∨ (-1 : ℤ) ^ c * f = -1 := by
      rcases neg_one_pow_eq_or ℤ c with e | e <;> rw [e] <;> rcases hf with rfl | rfl <;>
        norm_num
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    have hD : (0 : ℤ) ≤ D := by positivity
    have : (2 * D : ℤ) ≤ 2 * D * c := by nlinarith
    rcases e1 with e1 | e1 <;> rw [e1] <;> rcases hf with rfl | rfl <;> omega

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

lemma Lp_pos {D : ℕ} {L : ℤ → ℤ} (hL : (D : ℤ) < L 1) (k : ℕ) :
    Lp D (L 1 + 4 * k) 1 = L 1 + 4 * k + 4 ∧
      Lp D (L 1 + 4 * k) (-1) = L 1 + 4 * k + 2 * D + 4 := by
  have h0 : 0 < L 1 + 4 * (k : ℤ) := by omega
  have hs : sg (L 1 + 4 * k) = 1 := by simp [sg, h0]
  simp only [Lp, hs, abs_of_pos h0]; norm_num

lemma Lp_neg {D : ℕ} {L : ℤ → ℤ} (hL : (D : ℤ) < L (-1)) (k : ℕ) :
    Lp D (-(L (-1) + 4 * k)) (-1) = L (-1) + 4 * k + 4 ∧
      Lp D (-(L (-1) + 4 * k)) (-(-1)) = L (-1) + 4 * k + 2 * D + 4 := by
  have h0 : 0 < L (-1) + 4 * (k : ℤ) := by omega
  have hs : sg (-(L (-1) + 4 * k)) = -1 := by simp [sg]; linarith
  simp only [Lp, hs, abs_neg, abs_of_pos h0]; norm_num

theorem cnt_eq (D : ℕ) (H : ℤ → ℤ) (j : ℕ) : ∀ L : ℤ → ℤ, Hyp D L H →
    cnt D L H (j + 1) = T D L H j := by
  induction j with
  | zero =>
    intro L h
    rw [cnt_succ h, sum_congr rfl (fun s _ => cnt_zero D (Lp D s) H)]
    have := sum_band h (fun _ => 1)
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    rw [card_eq_sum_ones] at this
    rw [this]
    simp only [T, zero_add, range_one, sum_singleton, Nat.choose_zero_right, pow_zero, one_mul,
      CharP.cast_eq_zero, mul_zero, sub_zero, Nat.choose_one_right]
    rw [pair_sum]; rfl
  | succ j ih =>
    intro L h
    rw [cnt_succ h, sum_congr rfl (fun s hs => ih (Lp D s) (hyp_Lp h hs)),
      sum_band h (fun s => T D (Lp D s) H j)]
    rw [side_sum h j 1 (Or.inl rfl) (fun k => Lp D (L 1 + 4 * k)) (Lp_pos h.lpos),
      side_sum h j (-1) (Or.inr rfl) (fun k => Lp D (-(L (-1) + 4 * k))) (Lp_neg h.lneg)]
    unfold T
    rw [sum_comm, pair_sum]

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

lemma image_cons {m : ℕ} (a : ℤ) (τ : Fin m → ℤ) :
    univ.image (Fin.cons a τ : Fin (m + 1) → ℤ) = insert a (univ.image τ) := by
  ext x; simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ]; tauto

lemma card_cons {m : ℕ} (W : Finset ℤ) (P : (Fin (m + 1) → ℤ) → Prop) [DecidablePred P] :
    #{τ ∈ Fintype.piFinset (fun _ : Fin (m + 1) => W) | P τ} =
      ∑ a ∈ W, #{τ ∈ Fintype.piFinset (fun _ : Fin m => W) | P (Fin.cons a τ)} := by
  rw [card_eq_sum_card_fiberwise (f := fun τ => τ 0) (t := W)]
  · refine sum_congr rfl (fun a ha => ?_)
    refine card_bij' (fun τ _ => Fin.tail τ) (fun τ _ => Fin.cons a τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [mem_filter, Fintype.mem_piFinset] at hτ ⊢
      refine ⟨fun i => hτ.1.1 _, ?_⟩
      have : (Fin.cons a (Fin.tail τ) : Fin (m + 1) → ℤ) = τ := by
        rw [← hτ.2]; exact Fin.cons_self_tail τ
      rw [this]; exact hτ.1.2
    · intro τ hτ
      simp only [mem_filter, Fintype.mem_piFinset] at hτ ⊢
      refine ⟨⟨fun i => ?_, hτ.2⟩, by simp⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hτ.1 j
    · intro τ hτ
      simp only [mem_filter] at hτ
      rw [← hτ.2]; exact Fin.cons_self_tail τ
    · intro τ _; exact Fin.tail_cons _ _
  · intro τ hτ
    exact Fintype.mem_piFinset.1 (mem_filter.1 hτ).1 0

def surj (m : ℕ) (W : Finset ℤ) : ℕ :=
  #{τ ∈ Fintype.piFinset (fun _ : Fin m => W) | univ.image τ = W}

lemma image_sub {m : ℕ} {W : Finset ℤ} {τ : Fin m → ℤ}
    (h : τ ∈ Fintype.piFinset (fun _ : Fin m => W)) : univ.image τ ⊆ W := by
  intro x hx
  simp only [mem_image, mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Fintype.mem_piFinset.1 h i

theorem surj_eq (m : ℕ) : ∀ W : Finset ℤ, surj m W = W.card.factorial * Nat.stirlingSecond m W.card := by
  induction m with
  | zero =>
    intro W
    unfold surj
    rcases W.eq_empty_or_nonempty with rfl | hW
    · simp
    · have : W.card ≠ 0 := (card_pos.2 hW).ne'
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.pos_of_ne_zero this), mul_zero]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro τ _
      simp only [univ_eq_empty, image_empty]
      exact hW.ne_empty.symm
  | succ m ih =>
    intro W
    unfold surj
    rw [card_cons]
    have step : ∀ a ∈ W, #{τ ∈ Fintype.piFinset (fun _ : Fin m => W) |
        univ.image (Fin.cons a τ : Fin (m + 1) → ℤ) = W} = surj m W + surj m (W.erase a) := by
      intro a ha
      unfold surj
      rw [← card_union_of_disjoint]
      · congr 1
        ext τ
        simp only [mem_filter, mem_union, image_cons]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hm : a ∈ univ.image τ
          · left; rw [insert_eq_of_mem hm] at h2; exact ⟨h1, h2⟩
          · right
            have e : univ.image τ = W.erase a := by
              rw [← h2, erase_insert hm]
            refine ⟨Fintype.mem_piFinset.2 (fun i => ?_), e⟩
            rw [← e]; simp
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨h1, ?_⟩; rw [h2, insert_eq_of_mem ha]
          · refine ⟨Fintype.mem_piFinset.2 (fun i => ?_), ?_⟩
            · exact mem_of_mem_erase (Fintype.mem_piFinset.1 h1 i)
            · rw [h2, insert_erase ha]
      · rw [disjoint_left]
        intro τ h1 h2
        simp only [mem_filter] at h1 h2
        have : a ∈ univ.image τ := by rw [h1.2]; exact ha
        rw [h2.2] at this; simp at this
    rw [sum_congr rfl step, sum_add_distrib]
    simp only [ih, sum_const, smul_eq_mul]
    rw [sum_congr rfl (fun a ha => by rw [card_erase_of_mem ha])]
    rw [sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos W.card with h0 | hpos
    · rw [h0]; simp [Nat.stirlingSecond_succ_zero]
    · obtain ⟨k, hk⟩ : ∃ k, W.card = k + 1 := ⟨W.card - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

theorem img_count (m : ℕ) (U : Finset ℤ) (Ψ : Finset ℤ → Prop) [DecidablePred Ψ] :
    #{τ ∈ Fintype.piFinset (fun _ : Fin m => U) | Ψ (univ.image τ)} =
      ∑ j ∈ range (m + 1), Nat.stirlingSecond m j * j.factorial *
        #{W ∈ U.powersetCard j | Ψ W} := by
  rw [card_eq_sum_card_fiberwise (f := fun τ => (univ.image τ).card) (t := range (m + 1))]
  · refine sum_congr rfl (fun j _ => ?_)
    rw [card_eq_sum_card_fiberwise (f := fun τ => univ.image τ) (t := U.powersetCard j)]
    · have e : ∀ W ∈ U.powersetCard j,
          #{τ ∈ {τ ∈ {τ ∈ Fintype.piFinset (fun _ : Fin m => U) | Ψ (univ.image τ)} |
            (univ.image τ).card = j} | univ.image τ = W} =
          if Ψ W then Nat.stirlingSecond m j * j.factorial else 0 := by
        intro W hW
        rw [mem_powersetCard] at hW
        split_ifs with hΨ
        · rw [← hW.2, mul_comm, ← surj_eq]
          unfold surj
          congr 1
          ext τ
          simp only [mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨⟨⟨h1, -⟩, -⟩, h2⟩
            refine ⟨fun i => ?_, h2⟩
            rw [← h2]; simp
          · rintro ⟨h1, h2⟩
            refine ⟨⟨⟨fun i => hW.1 (h1 i), by rw [h2]; exact hΨ⟩, by rw [h2]⟩, h2⟩
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro τ hτ e
          simp only [mem_filter] at hτ
          exact hΨ (e ▸ hτ.1.2)
      rw [sum_congr rfl e, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    · intro τ hτ
      rw [mem_coe, mem_filter, mem_filter] at hτ
      rw [mem_coe, mem_powersetCard]
      exact ⟨image_sub hτ.1.1, hτ.2⟩
  · intro τ _
    rw [mem_coe, mem_range, Nat.lt_succ_iff]
    exact (card_image_le).trans (by simp)

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

section peel
variable (conf : ℤ → ℤ → Prop) [DecidableRel conf]

def Val {m : ℕ} (σ : Fin m → ℤ) : Prop := ∀ i j, i ≠ j → ¬ conf (σ i) (σ j)

instance {m : ℕ} : DecidablePred (Val conf (m := m)) := fun σ => by unfold Val; infer_instance

variable {conf}

lemma image_insertNth {m : ℕ} (i : Fin (m + 1)) (a : ℤ) (τ : Fin m → ℤ) :
    univ.image (Fin.insertNth i a τ) = insert a (univ.image τ) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · left; simp
    · right; exact ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨i.succAbove j, by simp⟩

lemma val_insertNth (hs : ∀ x y, conf x y → conf y x) {m : ℕ} (i : Fin (m + 1)) (a : ℤ)
    (τ : Fin m → ℤ) :
    Val conf (Fin.insertNth i a τ) ↔ Val conf τ ∧ ∀ j, ¬ conf a (τ j) := by
  constructor
  · intro h
    refine ⟨fun j j' hjj' => ?_, fun j => ?_⟩
    · have := h (i.succAbove j) (i.succAbove j') (fun e => hjj' (Fin.succAbove_right_injective e))
      simpa using this
    · have := h i (i.succAbove j) (Fin.succAbove_ne i j).symm
      simpa using this
  · rintro ⟨h1, h2⟩ k k' hk
    rcases Fin.eq_self_or_eq_succAbove i k with e1 | ⟨j, e1⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove i k' with e2 | ⟨j', e2⟩ <;> rw [e1, e2] at hk ⊢
    · exact absurd rfl hk
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; exact h2 j'
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact fun c => h2 j (hs _ _ c)
    · simp only [Fin.insertNth_apply_succAbove]
      exact h1 j j' (fun e => hk (by rw [e]))

theorem peel (hs : ∀ x y, conf x y → conf y x) (R : Finset ℤ) (a : ℤ) (haR : a ∈ R)
    (ha : conf a a) (Φ : Finset ℤ → Prop) [DecidablePred Φ] (m : ℕ) :
    #{σ ∈ Fintype.piFinset (fun _ : Fin (m + 1) => R) |
        Val conf σ ∧ a ∈ univ.image σ ∧ Φ (univ.image σ)} =
      (m + 1) * #{τ ∈ Fintype.piFinset (fun _ : Fin m => R) |
        Val conf τ ∧ (∀ j, ¬ conf a (τ j)) ∧ Φ (insert a (univ.image τ))} := by
  set F := {σ ∈ Fintype.piFinset (fun _ : Fin (m + 1) => R) |
        Val conf σ ∧ a ∈ univ.image σ ∧ Φ (univ.image σ)} with hF
  have one : ∀ σ ∈ F, #{i ∈ (univ : Finset (Fin (m + 1))) | σ i = a} = 1 := by
    intro σ hσ
    rw [hF, mem_filter] at hσ
    obtain ⟨-, hv, hm, -⟩ := hσ
    simp only [mem_image, mem_univ, true_and] at hm
    obtain ⟨i0, hi0⟩ := hm
    rw [card_eq_one]
    refine ⟨i0, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      by_contra hne
      exact hv i i0 hne (by rw [hi, hi0]; exact ha)
    · rintro rfl; exact hi0
  have e1 : #F = ∑ i : Fin (m + 1), #{σ ∈ F | σ i = a} := by
    rw [card_eq_sum_ones, ← sum_congr rfl one]
    simp only [card_filter]
    rw [sum_comm]
  rw [e1]
  have e2 : ∀ i : Fin (m + 1), #{σ ∈ F | σ i = a} =
      #{τ ∈ Fintype.piFinset (fun _ : Fin m => R) |
        Val conf τ ∧ (∀ j, ¬ conf a (τ j)) ∧ Φ (insert a (univ.image τ))} := by
    intro i
    symm
    refine card_bij' (fun τ _ => Fin.insertNth i a τ) (fun σ _ => i.removeNth σ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [hF, mem_filter, Fintype.mem_piFinset] at hτ ⊢
      refine ⟨⟨fun k => ?_, (val_insertNth hs i a τ).2 ⟨hτ.2.1, hτ.2.2.1⟩, ?_, ?_⟩, by simp⟩
      · rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
        · simpa using haR
        · simpa using hτ.1 j
      · rw [image_insertNth]; exact mem_insert_self _ _
      · rw [image_insertNth]; exact hτ.2.2.2
    · intro σ hσ
      simp only [hF, mem_filter, Fintype.mem_piFinset] at hσ ⊢
      have eσ : Fin.insertNth i a (i.removeNth σ) = σ := by
        rw [← hσ.2]; exact Fin.insertNth_self_removeNth i σ
      have hv := hσ.1.2.1
      rw [← eσ, val_insertNth hs] at hv
      refine ⟨fun j => hσ.1.1 _, hv.1, hv.2, ?_⟩
      rw [← image_insertNth, eσ]; exact (hσ.1).2.2.2
    · intro τ _; simp
    · intro σ hσ
      simp only [hF, mem_filter] at hσ
      rw [← hσ.2]; exact Fin.insertNth_self_removeNth i σ
  rw [sum_congr rfl (fun i _ => e2 i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end peel

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

def Rt (D t : ℕ) : Finset ℤ :=
  ((range (4 * t)).image (fun i : ℕ => (i : ℤ) + 1 - 2 * t)).filter (fun s => (s + D) % 4 = 0)

lemma mem_Rt {D t : ℕ} {s : ℤ} : s ∈ Rt D t ↔ -(2 * t : ℤ) < s ∧ s ≤ 2 * t ∧ (s + D) % 4 = 0 := by
  unfold Rt
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    rw [mem_range] at hi
    refine ⟨by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨(s - 1 + 2 * t).toNat, by rw [mem_range]; omega, by omega⟩, h3⟩

def cf (D t : ℕ) (s s' : ℤ) : Prop := |s + s'| ≤ 2 * D ∨ 4 * (t : ℤ) - 2 * D ≤ |s + s'|

instance (D t : ℕ) : DecidableRel (cf D t) := fun _ _ => by unfold cf; infer_instance

lemma cf_symm {D t : ℕ} (x y : ℤ) : cf D t x y → cf D t y x := by
  unfold cf; rw [add_comm]; exact id

def refl (t : ℕ) (y : ℤ) : ℤ := if y ≤ 0 then y + 2 * t else y - 2 * t

def compat (D t : ℕ) (A : Option ℤ) (B : Option ℤ) (s : ℤ) : Prop :=
  (∀ a ∈ A, ¬ cf D t a s) ∧ (∀ y ∈ B, ¬ cf D t (refl t y) s)

lemma mem_nearSet {D : ℕ} {x : ℤ} : x ∈ nearSet D ↔ -(D : ℤ) ≤ x ∧ x ≤ D ∧ (x + D) % 4 = 0 := by
  unfold nearSet
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    rw [mem_range] at hi
    refine ⟨by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(x + D).toNat, by rw [mem_range]; omega, by omega⟩, h3⟩

lemma mem_farSet {D : ℕ} {y : ℤ} : y ∈ farSet D ↔ -(D : ℤ) ≤ y ∧ y ≤ D ∧ (y + D + 2) % 4 = 0 := by
  unfold farSet
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    rw [mem_range] at hi
    refine ⟨by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(y + D).toNat, by rw [mem_range]; omega, by omega⟩, h3⟩

theorem band_char {D t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) (A B : Option ℤ)
    (hA : ∀ x ∈ A, x ∈ nearSet D) (hB : ∀ y ∈ B, y ∈ farSet D) (s : ℤ) :
    s ∈ band D (lo D · A) (hi D t · B) ↔
      s ∈ Rt D t ∧ (D : ℤ) < |s| ∧ |s| < 2 * t - D ∧ compat D t A B s := by
  rw [mem_band, mem_Rt]
  unfold compat cf refl
  rcases A with _ | x <;> rcases B with _ | y <;>
    simp only [lo, hi, Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, forall_const,
      and_true, one_mul, neg_mul, neg_neg, Option.some.injEq, forall_eq'] at hA hB ⊢ <;>
    (try rw [mem_nearSet] at hA) <;> (try rw [mem_farSet] at hB) <;> (try split_ifs) <;>
    simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_and_or, not_le, not_lt] <;>
    constructor <;> intro h <;> (try constructorm* _ ∧ _) <;> omega

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

def Q (D t n : ℕ) (Φ : Finset ℤ → Prop) [DecidablePred Φ] : ℕ :=
  #{σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t) | Val (cf D t) σ ∧ Φ (univ.image σ)}

lemma Q_congr {D t n : ℕ} {Φ Φ' : Finset ℤ → Prop} [DecidablePred Φ] [DecidablePred Φ']
    (h : ∀ σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t), Val (cf D t) σ →
      (Φ (univ.image σ) ↔ Φ' (univ.image σ))) : Q D t n Φ = Q D t n Φ' := by
  unfold Q; congr 1
  exact filter_congr (fun σ hσ => ⟨fun ⟨h1, h2⟩ => ⟨h1, (h σ hσ h1).1 h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, (h σ hσ h1).2 h2⟩⟩)

lemma Q_peel {D t : ℕ} (n : ℕ) {a : ℤ} (haR : a ∈ Rt D t) (ha : cf D t a a)
    (Φ : Finset ℤ → Prop) [DecidablePred Φ] :
    Q D t n (fun I => a ∈ I ∧ Φ I) =
      n * Q D t (n - 1) (fun I => (∀ x ∈ I, ¬ cf D t a x) ∧ Φ (insert a I)) := by
  rcases n with _ | m
  · unfold Q; simp
  · unfold Q
    have := peel (conf := cf D t) cf_symm (Rt D t) a haR ha Φ m
    rw [this, Nat.add_sub_cancel]
    congr 2
    refine filter_congr (fun τ _ => ?_)
    simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

open scoped Classical in
lemma Q_end {D t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) (A B : Option ℤ)
    (hA : ∀ x ∈ A, x ∈ nearSet D) (hB : ∀ y ∈ B, y ∈ farSet D) (m : ℕ) :
    Q D t m (fun I => ∀ x ∈ I, (D : ℤ) < |x| ∧ |x| < 2 * t - D ∧ compat D t A B x) =
      ∑ j ∈ range (m + 1), Nat.stirlingSecond m j * j.factorial * words D t j A B := by
  have e : Q D t m (fun I => ∀ x ∈ I, (D : ℤ) < |x| ∧ |x| < 2 * t - D ∧ compat D t A B x) =
      #{τ ∈ Fintype.piFinset (fun _ : Fin m => band D (lo D · A) (hi D t · B)) |
        Good D (univ.image τ)} := by
    unfold Q; congr 1
    ext τ
    simp only [mem_filter, Fintype.mem_piFinset, mem_image, mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, band_char ht hDt A B hA hB]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ⟨h1 i, h3 i⟩, ?_⟩
      intro u hu v hv huv
      simp only [mem_image, mem_univ, true_and] at hu hv
      obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
      have := h2 i j (fun e => huv (by rw [e]))
      unfold cf at this
      push_neg at this
      exact this.1
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => (h1 i).1, fun i j hij => ?_, fun i => (h1 i).2⟩
      unfold cf
      have hi := (h1 i).2; have hj := (h1 j).2
      have hri := mem_Rt.1 (h1 i).1; have hrj := mem_Rt.1 (h1 j).1
      by_cases e : τ i = τ j
      · rw [e]
        have := hj.1; have := hj.2.1
        simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_le] at *
        constructor <;> omega
      · have g := h2 (τ i) (by simp) (τ j) (by simp) e
        simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_le] at *
        constructor <;> omega
  rw [e, img_count]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1
  rcases j with _ | j
  · simp only [words, if_pos rfl, powersetCard_zero, filter_singleton]
    rw [if_pos]; · rfl
    intro a ha; simp at ha
  · have hyp : Hyp D (lo D · A) (hi D t · B) := by
      rcases A with _ | x <;> rcases B with _ | y <;>
        simp only [Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, forall_const,
          Option.some.injEq, forall_eq'] at hA hB <;>
        (try rw [mem_nearSet] at hA) <;> (try rw [mem_farSet] at hB) <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lo, hi, abs_le] <;>
        (try constructor) <;> omega
    have := cnt_eq D (hi D t · B) j (lo D · A) hyp
    unfold cnt at this
    rw [this]
    simp only [words, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero j), T]

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

lemma range_ext {m n : ℕ} (h : m ≤ n) (f : ℕ → ℕ) (hf : ∀ j, m < j → f j = 0) :
    ∑ j ∈ range (m + 1), f j = ∑ j ∈ range (n + 1), f j := by
  apply sum_subset
  · intro j hj; rw [mem_range] at hj ⊢; omega
  · intro j hj hj'; rw [mem_range] at hj hj'; exact hf j (by omega)

def PhiA (D : ℕ) (A : Option ℤ) (I : Finset ℤ) : Prop :=
  match A with
  | none => ∀ x ∈ I, ¬ (|x| ≤ D)
  | some a => a ∈ I

def PhiB (D t : ℕ) (B : Option ℤ) (I : Finset ℤ) : Prop :=
  match B with
  | none => ∀ x ∈ I, ¬ (2 * (t : ℤ) - D ≤ |x|)
  | some y => refl t y ∈ I

lemma near_facts {D t : ℕ} (hDt : 4 * D + 4 < t) {a : ℤ} (ha : a ∈ nearSet D) :
    a ∈ Rt D t ∧ cf D t a a ∧ |a| ≤ D ∧ ¬ (2 * (t : ℤ) - D ≤ |a|) := by
  rw [mem_nearSet] at ha
  rw [mem_Rt]; unfold cf
  simp only [abs_le, le_abs, not_or, not_le]
  omega

lemma far_facts {D t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) {y : ℤ} (hy : y ∈ farSet D) :
    refl t y ∈ Rt D t ∧ cf D t (refl t y) (refl t y) ∧ ¬ (|refl t y| ≤ D) ∧
      2 * (t : ℤ) - D ≤ |refl t y| := by
  rw [mem_farSet] at hy
  rw [mem_Rt]; unfold cf refl
  split_ifs <;> simp only [abs_le, le_abs, not_or, not_le, not_and_or, not_lt] <;> omega

lemma mem_im {n : ℕ} {σ : Fin n → ℤ} {x : ℤ} : x ∈ univ.image σ ↔ ∃ i, σ i = x := by
  simp

lemma forall_im {n : ℕ} {σ : Fin n → ℤ} {P : ℤ → Prop} :
    (∀ x ∈ univ.image σ, P x) ↔ ∀ i, P (σ i) := by
  simp

open scoped Classical in
theorem Q_case {D t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) (A B : Option ℤ)
    (hA : ∀ x ∈ A, x ∈ nearSet D) (hB : ∀ y ∈ B, y ∈ farSet D) (n : ℕ) :
    Q D t n (fun I => PhiA D A I ∧ PhiB D t B I) =
      n.descFactorial ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0)) *
        ∑ j ∈ range (n + 1),
          Nat.stirlingSecond (n - ((if A.isSome then 1 else 0) + (if B.isSome then 1 else 0))) j *
            j.factorial * words D t j A B := by
  have fz : ∀ m, ∀ j, m < j → Nat.stirlingSecond m j * j.factorial * words D t j A B = 0 :=
    fun m j h => by rw [Nat.stirlingSecond_eq_zero_of_lt h]; simp
  rcases A with _ | a <;> rcases B with _ | y <;>
    simp only [Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, forall_const,
      Option.some.injEq, forall_eq', Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      if_false, if_true, zero_add, add_zero, Nat.descFactorial_zero, one_mul, Nat.sub_zero] at hA hB ⊢
  · rw [← Q_end ht hDt none none (by simp) (by simp) n]
    refine Q_congr (fun σ hσ _ => ?_)
    simp only [PhiA, PhiB, forall_im, compat, Option.mem_def, reduceCtorEq, false_imp_iff,
      imp_true_iff, and_true, ← forall_and, not_le]
  · obtain ⟨b1, b2, b3, b4⟩ := far_facts ht hDt hB
    have e1 : Q D t n (fun I => PhiA D none I ∧ PhiB D t (some y) I) =
        Q D t n (fun I => refl t y ∈ I ∧ ∀ x ∈ I, ¬ (|x| ≤ D)) :=
      Q_congr (fun σ _ _ => by simp only [PhiA, PhiB]; tauto)
    rw [e1, Q_peel n b1 b2, Nat.descFactorial_one,
      ← range_ext (Nat.sub_le n 1) _ (fz (n - 1)), ← Q_end ht hDt none (some y) (by simp)
        (by simpa using hB) (n - 1)]
    congr 1
    refine Q_congr (fun σ hσ _ => ?_)
    simp only [forall_mem_insert, forall_im, compat, Option.mem_def, reduceCtorEq, false_imp_iff,
      imp_true_iff, true_and, Option.some.injEq, forall_eq']
    rw [Fintype.mem_piFinset] at hσ
    constructor
    · rintro ⟨h1, -, h2⟩ i
      have r := mem_Rt.1 (hσ i); have h1 := h1 i; have h2 := h2 i
      rw [mem_farSet] at hB
      revert h1 h2 r; unfold cf refl
      split_ifs <;> simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_le, not_and_or,
        not_lt] <;> intro h1 h2 r <;> (try constructorm* _ ∧ _) <;> omega
    · intro h
      exact ⟨fun i => (h i).2.2, b3, fun i => not_le.2 (h i).1⟩
  · obtain ⟨a1, a2, a3, a4⟩ := near_facts hDt hA
    have e1 : Q D t n (fun I => PhiA D (some a) I ∧ PhiB D t none I) =
        Q D t n (fun I => a ∈ I ∧ ∀ x ∈ I, ¬ (2 * (t : ℤ) - D ≤ |x|)) :=
      Q_congr (fun σ _ _ => Iff.rfl)
    rw [e1, Q_peel n a1 a2, Nat.descFactorial_one,
      ← range_ext (Nat.sub_le n 1) _ (fz (n - 1)), ← Q_end ht hDt (some a) none
        (by simpa using hA) (by simp) (n - 1)]
    congr 1
    refine Q_congr (fun σ hσ _ => ?_)
    simp only [forall_mem_insert, forall_im, compat, Option.mem_def, reduceCtorEq, false_imp_iff,
      imp_true_iff, and_true, Option.some.injEq, forall_eq']
    rw [Fintype.mem_piFinset] at hσ
    rw [mem_nearSet] at hA
    constructor
    · rintro ⟨h1, -, h2⟩ i
      have r := mem_Rt.1 (hσ i); have h1 := h1 i; have h2 := h2 i
      revert h1 h2 r; unfold cf
      simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_le, not_and_or,
        not_lt] <;> intro h1 h2 r <;> (try constructorm* _ ∧ _) <;> omega
    · intro h
      exact ⟨fun i => (h i).2.2, a4, fun i => not_le.2 (h i).2.1⟩
  · obtain ⟨a1, a2, a3, a4⟩ := near_facts hDt hA
    obtain ⟨b1, b2, b3, b4⟩ := far_facts ht hDt hB
    have hab : refl t y ≠ a := fun e => b3 (e ▸ a3)
    have nab : ¬ cf D t a (refl t y) := by
      have := mem_nearSet.1 hA; have := mem_farSet.1 hB
      unfold cf refl
      split_ifs <;> simp only [abs_le, le_abs, not_or, not_le, not_and_or, not_lt] <;>
        (try constructorm* _ ∧ _) <;> omega
    have e1 : Q D t n (fun I => PhiA D (some a) I ∧ PhiB D t (some y) I) =
        Q D t n (fun I => a ∈ I ∧ refl t y ∈ I) :=
      Q_congr (fun σ _ _ => Iff.rfl)
    rw [e1, Q_peel n a1 a2]
    have e2 : Q D t (n - 1) (fun I => (∀ x ∈ I, ¬ cf D t a x) ∧ refl t y ∈ insert a I) =
        Q D t (n - 1) (fun I => refl t y ∈ I ∧ ∀ x ∈ I, ¬ cf D t a x) :=
      Q_congr (fun σ _ _ => by rw [mem_insert]; tauto)
    rw [e2, Q_peel (n - 1) b1 b2]
    have hd : n.descFactorial (1 + 1) = n * (n - 1) := by
      simp [Nat.descFactorial_succ]; ring
    rw [hd, show n - (1 + 1) = n - 1 - 1 by omega, mul_assoc,
      ← range_ext (show n - 1 - 1 ≤ n by omega) _ (fz (n - 1 - 1)),
      ← Q_end ht hDt (some a) (some y) (by simpa using hA) (by simpa using hB) (n - 1 - 1)]
    congr 2
    refine Q_congr (fun σ hσ _ => ?_)
    simp only [forall_mem_insert, forall_im, compat, Option.mem_def, Option.some.injEq,
      forall_eq']
    rw [Fintype.mem_piFinset] at hσ
    rw [mem_nearSet] at hA; rw [mem_farSet] at hB
    constructor
    · rintro ⟨h1, -, h2⟩ i
      have r := mem_Rt.1 (hσ i); have h1 := h1 i; have h2 := h2 i
      refine ⟨?_, ?_, h2, h1⟩ <;> revert h1 h2 r <;> unfold cf refl <;>
      split_ifs <;> simp only [abs_le, le_abs, abs_lt, lt_abs, not_or, not_le, not_and_or,
        not_lt] <;> intro h1 h2 r <;> (try constructorm* _ ∧ _) <;> omega
    · intro h
      exact ⟨fun i => (h i).2.2.2, nab, fun i => (h i).2.2.1⟩

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

open scoped Classical in
lemma uniqA {D t n : ℕ} (hDt : 4 * D + 4 < t) {σ : Fin n → ℤ}
    (hσ : σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t)) (hv : Val (cf D t) σ) :
    #{A ∈ (nearSet D).insertNone | PhiA D A (univ.image σ)} = 1 := by
  rw [Fintype.mem_piFinset] at hσ
  rw [card_eq_one]
  by_cases hx : ∃ i, |σ i| ≤ D
  · obtain ⟨i, hi⟩ := hx
    refine ⟨some (σ i), ?_⟩
    ext A
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hA, hP⟩
      rcases A with _ | a
      · exact absurd hi (hP (σ i) (by simp))
      · simp only [PhiA, mem_im] at hP
        obtain ⟨j, rfl⟩ := hP
        rw [Option.some_inj]
        by_contra hne
        have ha := mem_nearSet.1 (Finset.some_mem_insertNone.1 hA)
        apply hv j i (fun e => hne (by rw [e]))
        unfold cf; left
        rw [abs_le] at hi ⊢; constructor <;> omega
    · rintro rfl
      refine ⟨Finset.some_mem_insertNone.2 ?_, by simp [PhiA]⟩
      have := mem_Rt.1 (hσ i)
      rw [mem_nearSet]; rw [abs_le] at hi; omega
  · simp only [not_exists, not_le] at hx
    refine ⟨none, ?_⟩
    ext A
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hA, hP⟩
      rcases A with _ | a
      · rfl
      · simp only [PhiA, mem_im] at hP
        obtain ⟨j, rfl⟩ := hP
        have ha := mem_nearSet.1 (Finset.some_mem_insertNone.1 hA)
        have := hx j; rw [lt_abs] at this; omega
    · rintro rfl
      refine ⟨Finset.none_mem_insertNone, ?_⟩
      simp only [PhiA, forall_im, not_le]
      exact hx

open scoped Classical in
lemma uniqB {D t n : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) {σ : Fin n → ℤ}
    (hσ : σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t)) (hv : Val (cf D t) σ) :
    #{B ∈ (farSet D).insertNone | PhiB D t B (univ.image σ)} = 1 := by
  rw [Fintype.mem_piFinset] at hσ
  rw [card_eq_one]
  by_cases hx : ∃ i, 2 * (t : ℤ) - D ≤ |σ i|
  · obtain ⟨i, hi⟩ := hx
    have r := mem_Rt.1 (hσ i)
    set y : ℤ := if 0 < σ i then σ i - 2 * t else σ i + 2 * t with hy
    have hyf : y ∈ farSet D := by
      rw [mem_farSet, hy]
      split_ifs <;> simp only [le_abs] at hi <;> omega
    have hry : refl t y = σ i := by
      unfold refl; rw [hy]; split_ifs <;> simp only [le_abs] at hi <;> omega
    refine ⟨some y, ?_⟩
    ext B
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hB, hP⟩
      rcases B with _ | y'
      · exact absurd hi (hP (σ i) (by simp))
      · simp only [PhiB, mem_im] at hP
        obtain ⟨j, hj⟩ := hP
        have hy' := mem_farSet.1 (Finset.some_mem_insertNone.1 hB)
        have hyf' := mem_farSet.1 hyf
        rw [Option.some_inj]
        by_cases e : σ j = σ i
        · have hj2 : refl t y' = refl t y := hj.symm.trans (e.trans hry.symm)
          revert hj2; unfold refl; split_ifs <;> intro hj2 <;> omega
        · exfalso
          apply hv j i (fun h => e (by rw [h]))
          rw [hj, ← hry]
          unfold cf refl
          split_ifs <;> simp only [abs_le, le_abs] <;> omega
    · rintro rfl
      exact ⟨Finset.some_mem_insertNone.2 hyf, by simp only [PhiB, hry, mem_im]; exact ⟨i, rfl⟩⟩
  · simp only [not_exists, not_le] at hx
    refine ⟨none, ?_⟩
    ext B
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hB, hP⟩
      rcases B with _ | y
      · rfl
      · simp only [PhiB, mem_im] at hP
        obtain ⟨j, hj⟩ := hP
        have hy := mem_farSet.1 (Finset.some_mem_insertNone.1 hB)
        have := hx j; rw [hj] at this
        revert this; unfold refl; split_ifs <;> simp only [abs_lt] <;> omega
    · rintro rfl
      refine ⟨Finset.none_mem_insertNone, ?_⟩
      simp only [PhiB, forall_im, not_le]
      exact hx

open scoped Classical in
theorem total {D t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) (n : ℕ) :
    #{σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t) | Val (cf D t) σ} = chiValue n D t := by
  set F := {σ ∈ Fintype.piFinset (fun _ : Fin n => Rt D t) | Val (cf D t) σ} with hF
  have one : ∀ σ ∈ F, (∑ A ∈ (nearSet D).insertNone, if PhiA D A (univ.image σ) then 1 else 0) *
      (∑ B ∈ (farSet D).insertNone, if PhiB D t B (univ.image σ) then 1 else 0) = 1 := by
    intro σ hσ
    rw [hF, mem_filter] at hσ
    rw [← card_filter, ← card_filter, uniqA hDt hσ.1 hσ.2, uniqB ht hDt hσ.1 hσ.2]
  rw [card_eq_sum_ones, ← sum_congr rfl one]
  simp only [sum_mul_sum]
  rw [sum_comm]
  unfold chiValue
  refine sum_congr rfl (fun A hA => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun B hB => ?_)
  rw [← Q_case ht hDt A B ?_ ?_ n]
  · unfold Q
    rw [hF, sum_filter, card_filter]
    refine sum_congr rfl (fun σ _ => ?_)
    by_cases h1 : Val (cf D t) σ <;> by_cases h2 : PhiA D A (univ.image σ) <;>
      by_cases h3 : PhiB D t B (univ.image σ) <;> simp [h1, h2, h3]
  · intro x hx; rw [Option.mem_def] at hx; subst hx; exact Finset.some_mem_insertNone.1 hA
  · intro y hy; rw [Option.mem_def] at hy; subst hy; exact Finset.some_mem_insertNone.1 hB

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

lemma card_Rt {D t : ℕ} : (Rt D t).card = t := by
  set s0 : ℤ := -(2 * t : ℤ) + 1 + ((2 * t - 1 - D : ℤ) % 4) with hs0
  have e : Rt D t = (range t).image (fun k : ℕ => s0 + 4 * k) := by
    ext s
    rw [mem_Rt, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨((s - s0) / 4).toNat, by rw [mem_range]; omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      omega
  rw [e, card_image_of_injective _ (fun a b h => by
    have h' : s0 + 4 * (a : ℤ) = s0 + 4 * b := h
    omega), card_range]

/-- A bound used to pin down multiples of `t`. -/
lemma mult_small {t : ℕ} (ht : 0 < t) {k : ℤ} {a : ℤ} (hk : a = t * k) (h1 : -(2 * (t : ℤ)) < a)
    (h2 : a < 2 * t) : k = -1 ∨ k = 0 ∨ k = 1 := by
  have htp : (0 : ℤ) < t := by exact_mod_cast ht
  have : k < 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have : -2 < k := by
    by_contra hc; push_neg at hc; nlinarith
  omega

def cc (l t : ℕ) : ℤ := l * ((t + 1) / 2 : ℕ)

def phi (D l t : ℕ) (s : ℤ) : ZMod t := (((s + D) / 4 - cc l t : ℤ) : ZMod t)

lemma phi_inj {D l t : ℕ} (ht0 : 0 < t) {s s' : ℤ} (hs : s ∈ Rt D t) (hs' : s' ∈ Rt D t)
    (h : phi D l t s = phi D l t s') : s = s' := by
  unfold phi at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  rw [mem_Rt] at hs hs'
  rcases mult_small ht0 hk (by omega) (by omega) with rfl | rfl | rfl <;> omega

/-- The conflict of two residues in the model. -/
lemma conflict_iff {D l t : ℕ} (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) {s s' : ℤ}
    (hs : s ∈ Rt D t) (hs' : s' ∈ Rt D t) :
    (∃ h : Fin (D + 1), phi D l t s + phi D l t s' = (((h : ℕ) : ℤ) - l : ℤ)) ↔ cf D t s s' := by
  have ht0 : 0 < t := by omega
  have hc : 2 * cc l t = l * (t + 1) := by
    unfold cc
    have : ((((t + 1) / 2 : ℕ)) : ℤ) * 2 = t + 1 := by
      have : (t + 1) / 2 * 2 = t + 1 := by omega
      exact_mod_cast this
    calc 2 * ((l : ℤ) * (((t + 1) / 2 : ℕ) : ℤ)) = l * ((((t + 1) / 2 : ℕ) : ℤ) * 2) := by ring
      _ = l * (t + 1) := by rw [this]
  rw [mem_Rt] at hs hs'
  unfold phi cf
  simp only [← Int.cast_add]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hlt : (l : ℤ) * (t + 1) = l * t + l := by ring
  constructor
  · rintro ⟨h, k, hk⟩
    have hh := h.isLt
    have e : ((h : ℕ) : ℤ) - (s + D) / 4 - (s' + D) / 4 = t * (k - l) := by
      rw [mul_sub]; linarith
    have := mult_small ht0 e (by omega) (by omega)
    simp only [abs_le, le_abs]
    rcases this with h1 | h1 | h1 <;> rw [h1] at e <;> omega
  · intro hcf
    simp only [abs_le, le_abs] at hcf
    rcases hcf with hcf | hcf | hcf
    · refine ⟨⟨((s + D) / 4 + (s' + D) / 4).toNat, by omega⟩, l, ?_⟩
      simp only
      rw [Int.toNat_of_nonneg (by omega)]
      linarith
    · refine ⟨⟨((s + D) / 4 + (s' + D) / 4 - t).toNat, by omega⟩, l - 1, ?_⟩
      simp only
      rw [Int.toNat_of_nonneg (by omega)]
      linarith
    · refine ⟨⟨((s + D) / 4 + (s' + D) / 4 + t).toNat, by omega⟩, l + 1, ?_⟩
      simp only
      rw [Int.toNat_of_nonneg (by omega)]
      linarith

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

theorem avoid_eq {D t : ℕ} [NeZero t] (ht : t % 2 = 1) (hDt : 4 * D + 4 < t) (n l : ℕ) :
    #{x : Fin n → ZMod t | ∀ i j : Fin n, i < j → ∀ h : Fin (D + 1),
        x i + x j ≠ ((((h : ℕ) : ℤ) - l : ℤ) : ZMod t)} = chiValue n D t := by
  have ht0 : 0 < t := by omega
  rw [← total ht hDt n]
  set P : (Fin n → ZMod t) → Prop := fun x => ∀ i j : Fin n, i < j → ∀ h : Fin (D + 1),
        x i + x j ≠ ((((h : ℕ) : ℤ) - l : ℤ) : ZMod t) with hP
  have inj : Set.InjOn (fun σ : Fin n → ℤ => fun i => phi D l t (σ i))
      (Fintype.piFinset (fun _ : Fin n => Rt D t) : Set (Fin n → ℤ)) := by
    intro σ hσ σ' hσ' e
    rw [mem_coe, Fintype.mem_piFinset] at hσ hσ'
    funext i
    exact phi_inj ht0 (hσ i) (hσ' i) (congrFun e i)
  have himg : (Fintype.piFinset (fun _ : Fin n => Rt D t)).image
      (fun σ : Fin n → ℤ => fun i => phi D l t (σ i)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj, Fintype.card_piFinset, prod_const, card_Rt, card_univ,
      Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  symm
  refine card_bij (fun σ _ => fun i => phi D l t (σ i)) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_filter] at hσ ⊢
    refine ⟨mem_univ _, fun i j hij h e => ?_⟩
    rw [Fintype.mem_piFinset] at hσ
    have := (conflict_iff (l := l) ht hDt (hσ.1 i) (hσ.1 j)).1 ⟨h, e⟩
    exact hσ.2 i j (ne_of_lt hij) this
  · intro σ hσ σ' hσ' e
    exact inj (mem_coe.2 (mem_filter.1 hσ).1) (mem_coe.2 (mem_filter.1 hσ').1) e
  · intro x hx
    have hx' : x ∈ (Fintype.piFinset (fun _ : Fin n => Rt D t)).image
        (fun σ : Fin n → ℤ => fun i => phi D l t (σ i)) := by rw [himg]; exact mem_univ _
    rw [mem_image] at hx'
    obtain ⟨σ, hσ, rfl⟩ := hx'
    refine ⟨σ, ?_, rfl⟩
    rw [mem_filter] at hx ⊢
    refine ⟨hσ, fun i j hij hc => ?_⟩
    rw [Fintype.mem_piFinset] at hσ
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨hh, e⟩ := (conflict_iff (l := l) ht hDt (hσ i) (hσ j)).2 hc
      exact hx.2 i j h hh e
    · obtain ⟨hh, e⟩ := (conflict_iff (l := l) ht hDt (hσ j) (hσ i)).2 (cf_symm _ _ hc)
      exact hx.2 j i h hh e

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

abbrev Eqn (n : ℕ) := (Fin n → ℤ) × ℤ

def sat (K : Type*) [Field K] {n : ℕ} (E : List (Eqn n)) (x : Fin n → K) : Prop :=
  ∀ q ∈ E, ∑ i, (q.1 i : K) * x i = (q.2 : K)

def hom (K : Type*) [Field K] {n : ℕ} (E : List (Eqn n)) : Submodule K (Fin n → K) where
  carrier := {x | ∀ q ∈ E, ∑ i, (q.1 i : K) * x i = 0}
  add_mem' := by
    intro a b ha hb q hq
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ha q hq, hb q hq, add_zero]
  zero_mem' := by intro q _; simp
  smul_mem' := by
    intro c a ha q hq
    simp only [Set.mem_setOf_eq] at ha ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, ha q hq, mul_zero]

lemma mem_hom {K : Type*} [Field K] {n : ℕ} {E : List (Eqn n)} {x : Fin n → K} :
    x ∈ hom K E ↔ ∀ q ∈ E, ∑ i, (q.1 i : K) * x i = 0 := Iff.rfl

def GoodF (K : Type*) [Field K] (B : ℕ) : Prop := ∀ z : ℤ, z ≠ 0 → |z| ≤ B → (z : K) ≠ 0

lemma GoodF.mono {K : Type*} [Field K] {B B' : ℕ} (h : GoodF K B) (hB : B' ≤ B) : GoodF K B' :=
  fun z hz hzB => h z hz (hzB.trans (by exact_mod_cast hB))

def bnd {n : ℕ} (E : List (Eqn n)) : ℕ := (E.map (fun q => q.2.natAbs)).sum

lemma le_bnd {n : ℕ} {E : List (Eqn n)} {q : Eqn n} (hq : q ∈ E) : q.2.natAbs ≤ bnd E := by
  unfold bnd
  exact List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)

theorem elim (n : ℕ) : ∀ E : List (Eqn n), ∃ B d : ℕ, ∃ s : Prop,
    ∀ (K : Type) [Field K], GoodF K B → ((∃ x, sat K E x) ↔ s) ∧
      Module.finrank K (hom K E) = d := by
  induction n with
  | zero =>
    intro E
    refine ⟨bnd E, 0, ∀ q ∈ E, q.2 = 0, fun K _ hK => ⟨?_, ?_⟩⟩
    · simp only [sat, univ_eq_empty, sum_empty]
      constructor
      · rintro ⟨x, hx⟩ q hq
        by_contra hne
        exact hK q.2 hne (by rw [Int.abs_eq_natAbs]; exact_mod_cast le_bnd hq) (hx q hq).symm
      · intro h; exact ⟨0, fun q hq => by rw [h q hq]; simp⟩
    · apply Nat.eq_zero_of_le_zero
      calc Module.finrank K (hom K E) ≤ Module.finrank K (Fin 0 → K) :=
            Submodule.finrank_le _
        _ = 0 := by simp
  | succ n ih =>
    intro E
    have split : ∀ (K : Type) [Field K] (a : Fin (n + 1) → ℤ) (x : Fin (n + 1) → K),
        ∑ i, (a i : K) * x i = (a 0 : K) * x 0 + ∑ i : Fin n, (a i.succ : K) * Fin.tail x i :=
      fun K _ a x => Fin.sum_univ_succ _
    by_cases h0 : ∃ q ∈ E, q.1 0 ≠ 0
    · obtain ⟨q0, hq0, hc⟩ := h0
      set c := q0.1 0 with hcdef
      set E' : List (Eqn n) := E.map (fun q => (fun i => c * q.1 i.succ - q.1 0 * q0.1 i.succ,
        c * q.2 - q.1 0 * q0.2)) with hE'
      obtain ⟨B, d, s, hB⟩ := ih E'
      refine ⟨max B c.natAbs, d, s, fun K _ hK => ?_⟩
      have hcK : (c : K) ≠ 0 :=
        hK c hc (by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _)
      obtain ⟨h1, h2⟩ := hB K (hK.mono (le_max_left _ _))
      have tr : ∀ q : Eqn (n + 1), ∀ x' : Fin n → K,
          ∑ i : Fin n, (((c * q.1 i.succ - q.1 0 * q0.1 i.succ : ℤ)) : K) * x' i =
            (c : K) * ∑ i : Fin n, (q.1 i.succ : K) * x' i -
              (q.1 0 : K) * ∑ i : Fin n, (q0.1 i.succ : K) * x' i := by
        intro q x'
        simp only [Int.cast_sub, Int.cast_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
      have key : ∀ (b : Eqn (n + 1) → ℤ) (x : Fin (n + 1) → K),
          (∀ q ∈ E, ∑ i, (q.1 i : K) * x i = (b q : K)) ↔
            ((c : K) * x 0 + ∑ i : Fin n, (q0.1 i.succ : K) * Fin.tail x i = (b q0 : K) ∧
              ∀ q ∈ E, ∑ i : Fin n, (((c * q.1 i.succ - q.1 0 * q0.1 i.succ : ℤ)) : K) *
                Fin.tail x i = (((c * b q - q.1 0 * b q0 : ℤ)) : K)) := by
        intro b x
        constructor
        · intro hx
          have e0 := hx q0 hq0
          rw [split] at e0
          refine ⟨e0, fun q hq => ?_⟩
          have eq := hx q hq
          rw [split] at eq
          rw [tr]; push_cast
          rw [← e0, ← eq]; ring
        · rintro ⟨e0, hx⟩ q hq
          have eq := hx q hq
          rw [tr] at eq; push_cast at eq
          rw [split]
          apply mul_left_cancel₀ hcK
          rw [← e0] at eq
          linear_combination eq
      have hsat : ∀ x : Fin (n + 1) → K, sat K E x ↔
          ((c : K) * x 0 + ∑ i : Fin n, (q0.1 i.succ : K) * Fin.tail x i = (q0.2 : K) ∧
            sat K E' (Fin.tail x)) := by
        intro x
        unfold sat
        rw [key (fun q => q.2)]
        simp only [hE', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hhom : ∀ x : Fin (n + 1) → K, x ∈ hom K E ↔
          ((c : K) * x 0 + ∑ i : Fin n, (q0.1 i.succ : K) * Fin.tail x i = 0 ∧
            Fin.tail x ∈ hom K E') := by
        intro x
        rw [mem_hom, mem_hom]
        have := key (fun _ => 0) x
        simp only [Int.cast_zero, mul_zero, sub_zero] at this
        rw [this]
        simp only [hE', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨?_, ?_⟩
      · rw [← h1]
        constructor
        · rintro ⟨x, hx⟩; exact ⟨_, ((hsat x).1 hx).2⟩
        · rintro ⟨x', hx'⟩
          refine ⟨Fin.cons (((q0.2 : K) - ∑ i : Fin n, (q0.1 i.succ : K) * x' i) / c) x', ?_⟩
          rw [hsat]
          simp only [Fin.cons_zero, Fin.tail_cons]
          refine ⟨?_, hx'⟩
          field_simp; ring
      · rw [← h2]
        let f : hom K E →ₗ[K] hom K E' :=
          { toFun := fun x => ⟨Fin.tail x.1, ((hhom x.1).1 x.2).2⟩
            map_add' := fun x y => rfl
            map_smul' := fun r x => rfl }
        have bij : Function.Bijective f := by
          constructor
          · intro x y hxy
            have ht : Fin.tail x.1 = Fin.tail y.1 := congrArg Subtype.val hxy
            have ex := ((hhom x.1).1 x.2).1
            have ey := ((hhom y.1).1 y.2).1
            rw [ht] at ex
            have e0 : x.1 0 = y.1 0 := by
              apply mul_left_cancel₀ hcK
              linear_combination ex - ey
            apply Subtype.ext
            rw [← Fin.cons_self_tail x.1, ← Fin.cons_self_tail y.1, e0, ht]
          · intro x'
            refine ⟨⟨Fin.cons (-(∑ i : Fin n, (q0.1 i.succ : K) * x'.1 i) / c) x'.1, ?_⟩, ?_⟩
            · rw [hhom]
              simp only [Fin.cons_zero, Fin.tail_cons]
              refine ⟨?_, x'.2⟩
              field_simp; ring
            · rfl
        exact (LinearEquiv.ofBijective f bij).finrank_eq
    · simp only [not_exists, not_and, not_not] at h0
      set E' : List (Eqn n) := E.map (fun q => (fun i => q.1 i.succ, q.2)) with hE'
      obtain ⟨B, d, s, hB⟩ := ih E'
      refine ⟨B, d + 1, s, fun K _ hK => ?_⟩
      obtain ⟨h1, h2⟩ := hB K hK
      have red : ∀ (b : Eqn (n + 1) → ℤ) (x : Fin (n + 1) → K),
          (∀ q ∈ E, ∑ i, (q.1 i : K) * x i = (b q : K)) ↔
            ∀ q ∈ E, ∑ i : Fin n, (q.1 i.succ : K) * Fin.tail x i = (b q : K) := by
        intro b x
        refine forall₂_congr (fun q hq => ?_)
        rw [split, h0 q hq]; simp
      have hsat : ∀ x : Fin (n + 1) → K, sat K E x ↔ sat K E' (Fin.tail x) := by
        intro x
        unfold sat
        rw [red (fun q => q.2)]
        simp only [hE', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hhom : ∀ x : Fin (n + 1) → K, x ∈ hom K E ↔ Fin.tail x ∈ hom K E' := by
        intro x
        rw [mem_hom, mem_hom]
        have := red (fun _ => 0) x
        simp only [Int.cast_zero] at this
        rw [this]
        simp only [hE', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨?_, ?_⟩
      · rw [← h1]
        constructor
        · rintro ⟨x, hx⟩; exact ⟨_, (hsat x).1 hx⟩
        · rintro ⟨x', hx'⟩
          exact ⟨Fin.cons 0 x', by rw [hsat]; simpa using hx'⟩
      · rw [← h2]
        let f : hom K E →ₗ[K] K × hom K E' :=
          { toFun := fun x => (x.1 0, ⟨Fin.tail x.1, (hhom x.1).1 x.2⟩)
            map_add' := fun x y => rfl
            map_smul' := fun r x => rfl }
        have bij : Function.Bijective f := by
          constructor
          · intro x y hxy
            have e0 : x.1 0 = y.1 0 := congrArg Prod.fst hxy
            have ht : Fin.tail x.1 = Fin.tail y.1 := congrArg (fun z => z.2.1) hxy
            apply Subtype.ext
            rw [← Fin.cons_self_tail x.1, ← Fin.cons_self_tail y.1, e0, ht]
          · rintro ⟨a, x'⟩
            refine ⟨⟨Fin.cons a x'.1, by rw [hhom]; simpa using x'.2⟩, ?_⟩
            show (_, _) = _
            simp
        rw [(LinearEquiv.ofBijective f bij).finrank_eq, Module.finrank_prod, Module.finrank_self,
          add_comm]

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset

noncomputable section

theorem incl_excl {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] (E : ι → X → Prop)
    [∀ i, DecidablePred (E i)] :
    (#{x : X | ∀ i, ¬ E i x} : ℤ) =
      ∑ S : Finset ι, (-1) ^ S.card * (#{x : X | ∀ i ∈ S, E i x} : ℤ) := by
  have pt : ∀ x : X, (if ∀ i, ¬ E i x then (1 : ℤ) else 0) =
      ∑ S : Finset ι, (-1) ^ S.card * (if ∀ i ∈ S, E i x then (1 : ℤ) else 0) := by
    intro x
    have h1 : (if ∀ i, ¬ E i x then (1 : ℤ) else 0) =
        ∏ i, (-(if E i x then (1 : ℤ) else 0) + 1) := by
      by_cases h : ∀ i, ¬ E i x
      · rw [if_pos h]; symm; apply prod_eq_one; intro i _; simp [h i]
      · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
        symm; apply prod_eq_zero (mem_univ i); simp [hi]
    rw [h1, prod_add, powerset_univ]
    refine sum_congr rfl (fun S _ => ?_)
    rw [prod_neg, prod_const_one, mul_one, prod_boole]
    congr 1
    by_cases h : ∀ i ∈ S, E i x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  rw [natCast_card_filter, sum_congr rfl (fun x _ => pt x), sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [← mul_sum, natCast_card_filter]

/-- Solutions of an affine system over a finite field. -/
theorem card_sat {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (E : List (Eqn n))
    [DecidablePred (sat K E)] :
    #{x : Fin n → K | sat K E x} =
      if ∃ x, sat K E x then Fintype.card K ^ Module.finrank K (hom K E) else 0 := by
  split_ifs with h
  · obtain ⟨x0, hx0⟩ := h
    letI : Fintype (hom K E) := Fintype.ofFinite _
    rw [← Module.card_eq_pow_finrank (K := K) (V := hom K E), ← card_univ]
    symm
    refine card_bij (fun y _ => x0 + y.1) ?_ ?_ ?_
    · intro y _
      rw [mem_filter]
      refine ⟨mem_univ _, fun q hq => ?_⟩
      have := y.2 q hq
      simp only [Pi.add_apply, mul_add, sum_add_distrib, hx0 q hq, this, add_zero]
    · intro y _ y' _ e
      exact Subtype.ext (add_left_cancel e)
    · intro x hx
      rw [mem_filter] at hx
      refine ⟨⟨x - x0, fun q hq => ?_⟩, mem_univ _, by simp⟩
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hx.2 q hq, hx0 q hq, sub_self]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    exact h ⟨x, hx⟩

lemma goodF_real (B : ℕ) : GoodF ℝ B := fun z hz _ => by exact_mod_cast hz

lemma goodF_zmod {p B : ℕ} [Fact p.Prime] (hp : B < p) : GoodF (ZMod p) B := by
  intro z hz hzB h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 h)
  omega

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset Polynomial

noncomputable section

def eqOf (l : ℕ) {n w : ℕ} (e : Label n w) : Eqn n :=
  (fun k => (if k = e.1.1.1 then 1 else 0) + (if k = e.1.1.2 then 1 else 0), ((e.2 : ℕ) : ℤ) - l)

def ES (l : ℕ) {n w : ℕ} (S : Finset (Label n w)) : List (Eqn n) := S.toList.map (eqOf l)

lemma sum_eqOf (K : Type) [Field K] (l : ℕ) {n w : ℕ} (e : Label n w) (x : Fin n → K) :
    ∑ k, (((eqOf l e).1 k : ℤ) : K) * x k = x e.1.1.1 + x e.1.1.2 := by
  simp only [eqOf, Int.cast_add, add_mul, sum_add_distrib, apply_ite (fun z : ℤ => (z : K)),
    Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

lemma sat_ES (K : Type) [Field K] (l : ℕ) {n w : ℕ} (S : Finset (Label n w)) (x : Fin n → K) :
    sat K (ES l S) x ↔ ∀ e ∈ S, x e.1.1.1 + x e.1.1.2 = (((((e.2 : ℕ) : ℤ) - l : ℤ)) : K) := by
  unfold sat ES
  simp only [List.mem_map, mem_toList, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    sum_eqOf]
  rfl

lemma mem_hom_ES (K : Type) [Field K] (l : ℕ) {n w : ℕ} (S : Finset (Label n w)) (x : Fin n → K) :
    x ∈ hom K (ES l S) ↔ ∀ e ∈ S, x e.1.1.1 + x e.1.1.2 = 0 := by
  rw [mem_hom]
  unfold ES
  simp only [List.mem_map, mem_toList, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    sum_eqOf]

open scoped Classical in
theorem charPoly_prime (n l m : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    (charPoly n l m).eval (p : ℤ) =
      (#{x : Fin n → ZMod p | ∀ e : Label n (l + m),
        x e.1.1.1 + x e.1.1.2 ≠ (((((e.2 : ℕ) : ℤ) - l : ℤ)) : ZMod p)} : ℤ) := by
  have := fun S : Finset (Label n (l + m)) => elim n (ES l S)
  choose B d s hS using this
  refine ⟨univ.sup B, fun p _ hpB => ?_⟩
  rw [incl_excl (fun (e : Label n (l + m)) (x : Fin n → ZMod p) =>
    x e.1.1.1 + x e.1.1.2 = (((((e.2 : ℕ) : ℤ) - l : ℤ)) : ZMod p))]
  unfold charPoly
  rw [eval_finset_sum]
  refine sum_congr rfl (fun S _ => ?_)
  have hBS : B S < p := lt_of_le_of_lt (le_sup (mem_univ S)) hpB
  obtain ⟨hR1, hR2⟩ := hS S ℝ (goodF_real _)
  obtain ⟨hP1, hP2⟩ := hS S (ZMod p) (goodF_zmod hBS)
  have hc : #{x : Fin n → ZMod p | ∀ e ∈ S,
      x e.1.1.1 + x e.1.1.2 = (((((e.2 : ℕ) : ℤ) - l : ℤ)) : ZMod p)} =
      #{x : Fin n → ZMod p | sat (ZMod p) (ES l S) x} := by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and, sat_ES]
  rw [hc, card_sat, ZMod.card]
  have hker : LinearMap.ker (normals S) = hom ℝ (ES l S) := by
    ext x
    rw [LinearMap.mem_ker, mem_hom_ES, funext_iff]
    simp only [normals, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Subtype.forall]
  have hsol : (∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l) ↔ ∃ x, sat ℝ (ES l S) x := by
    refine exists_congr (fun x => ?_)
    rw [sat_ES]
    simp only [heights, Subtype.forall]
    push_cast
    rfl
  by_cases h : ∃ x, sat ℝ (ES l S) x
  · have h' : ∃ x, sat (ZMod p) (ES l S) x := hP1.2 (hR1.1 h)
    rw [if_pos (hsol.2 h), if_pos h', hker, hR2, ← hP2]
    simp
  · have h' : ¬ ∃ x, sat (ZMod p) (ES l S) x := fun h' => h (hR1.2 (hP1.1 h'))
    rw [if_neg (fun h2 => h (hsol.1 h2)), if_neg h']
    simp

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset Polynomial

noncomputable section

lemma gq_shift {D t : ℕ} (ht : t % 2 = 1) (c : ℕ) {f : ℤ} (hf : f = 1 ∨ f = -1)
    (A B : Option ℤ) : gq D t c f A B = ((t : ℤ) - 1) / 2 + gq D 1 c f A B := by
  unfold gq
  generalize 2 * (D : ℤ) * c = w
  rcases neg_one_pow_eq_or ℤ c with e | e <;> rw [e] <;> rcases hf with rfl | rfl <;>
    rcases A with _ | x <;> rcases B with _ | y <;> simp only [hi, lo] <;> push_cast <;> omega

lemma gq_pos {n D t : ℕ} (hb : 4 * (D + 1) * (n + 1) < t) {c : ℕ} (hc : c + 1 ≤ n)
    {f : ℤ} (hf : f = 1 ∨ f = -1) {A B : Option ℤ} (hA : A ∈ (nearSet D).insertNone)
    (hB : B ∈ (farSet D).insertNone) : 1 ≤ gq D t c f A B := by
  unfold gq
  have h1 : 2 * (D : ℤ) * c ≤ 2 * D * n := by
    have : (c : ℤ) ≤ n := by omega
    have : (0 : ℤ) ≤ D := by positivity
    nlinarith
  have h2n : 2 * (2 * D * n) + 4 * D + 4 * n + 4 < t := by
    have : 4 * (D + 1) * (n + 1) = 2 * (2 * D * n) + 4 * D + 4 * n + 4 := by ring
    omega
  have h2 : (2 * (2 * D * n) + 4 * D + 4 * n + 4 : ℤ) < t := by exact_mod_cast h2n
  generalize 2 * (D : ℤ) * c = w at h1 ⊢
  generalize 2 * (D : ℤ) * n = v at h1 h2
  rcases neg_one_pow_eq_or ℤ c with e' | e' <;> rw [e'] <;> rcases hf with rfl | rfl <;>
    rcases A with _ | x <;> rcases B with _ | y <;>
    (try simp only [Finset.some_mem_insertNone, mem_nearSet] at hA) <;>
    (try simp only [Finset.some_mem_insertNone, mem_farSet] at hB) <;>
    simp only [hi, lo] <;> push_cast <;> omega

lemma binP_eval {t : ℕ} (ht : t % 2 = 1) (j : ℕ) (ν : ℤ) (hN : 0 ≤ ((t : ℤ) - 1) / 2 + ν) :
    (((((t : ℤ) - 1) / 2 + ν).toNat.choose j : ℕ) : ℚ) = (binP j ν).eval (t : ℚ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  unfold binP
  rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, div_eq_inv_mul]
  congr 2
  obtain ⟨u, hu⟩ : ∃ u : ℕ, t = 2 * u + 1 := ⟨t / 2, by omega⟩
  have e1 : ((t : ℤ) - 1) / 2 = u := by omega
  rw [e1]
  have e2 : (((u : ℤ) + ν).toNat : ℚ) = ((u : ℤ) + ν : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [e2, hu]; push_cast; ring

theorem Rpoly_eval {n D t : ℕ} (ht : t % 2 = 1) (hb : 4 * (D + 1) * (n + 1) < t) :
    ((chiValue n D t : ℕ) : ℚ) = (Rpoly n D).eval (t : ℚ) := by
  unfold chiValue Rpoly
  push_cast
  simp only [eval_finset_sum, eval_mul, eval_C]
  refine sum_congr rfl (fun A hA => sum_congr rfl (fun B hB => ?_))
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  congr 1
  unfold words Wp
  split_ifs with h0
  · simp
  · push_cast
    simp only [eval_finset_sum, eval_mul, eval_C]
    refine sum_congr rfl (fun c hc => sum_congr rfl (fun f hf => ?_))
    congr 1
    have hf' : f = 1 ∨ f = -1 := by simpa using hf
    rw [mem_range] at hc hj
    have hpos := gq_pos hb (show c + 1 ≤ n by omega) hf' hA hB
    have hs := gq_shift (D := D) ht c hf' A B
    have := binP_eval ht j (gq D 1 c f A B) (by rw [← hs]; omega)
    rw [← this, ← hs]
    rfl

end
end OMA.P_arxiv_1904_08903_c2

namespace OMA.P_arxiv_1904_08903_c2
open OMA.S_arxiv_1904_08903_c2 Finset Polynomial

noncomputable section

theorem polyEq (n l m : ℕ) : (charPoly n l m).map (Int.castRingHom ℚ) = Rpoly n (l + m) := by
  obtain ⟨B, hB⟩ := charPoly_prime n l m
  set P : ℚ[X] := (charPoly n l m).map (Int.castRingHom ℚ) with hP
  have hPe : ∀ z : ℕ, P.eval (z : ℚ) = (((charPoly n l m).eval (z : ℤ) : ℤ) : ℚ) := by
    intro z
    have := eval_intCast_map (Int.castRingHom ℚ) (charPoly n l m) (z : ℤ)
    rw [Int.cast_natCast] at this
    rw [hP, this]
    rfl
  have key : ∀ p : ℕ, p.Prime → max B (4 * (l + m + 1) * (n + 1)) < p →
      P.eval (p : ℚ) = (Rpoly n (l + m)).eval (p : ℚ) := by
    intro p hp hpb
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : B < p := lt_of_le_of_lt (le_max_left _ _) hpb
    have h2 : 4 * (l + m + 1) * (n + 1) < p := lt_of_le_of_lt (le_max_right _ _) hpb
    have hp2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exfalso; have : 4 ≤ 4 * (l + m + 1) * (n + 1) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (show 1 ≤ l + m + 1 by omega))
            (show 1 ≤ n + 1 by omega)
          simpa using this
        omega
      · exact h
    have hDt : 4 * (l + m) + 4 < p := by
      have := Nat.mul_le_mul_left (4 * (l + m + 1)) (show 1 ≤ n + 1 by omega)
      omega
    rw [hPe, hB p h1, ← Rpoly_eval hp2 (by simpa using h2), ← avoid_eq hp2 hDt n l,
      Int.cast_natCast]
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx i j hij h
      exact hx (⟨(i, j), hij⟩, h)
    · rintro hx ⟨⟨⟨i, j⟩, hij⟩, h⟩
      exact hx i j hij h
  have hPR : P = Rpoly n (l + m) := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max B (4 * (l + m + 1) * (n + 1)) + ⌈a⌉₊ + 1)
    refine ⟨p, key p hp2 (by omega), ?_⟩
    calc a ≤ ⌈a⌉₊ := Nat.le_ceil a
      _ < p := by exact_mod_cast (show ⌈a⌉₊ < p by omega)
  exact hPR

theorem sol : (∀ n l m : ℕ, (charPoly n l m).map (Int.castRingHom ℚ) = Rpoly n (l + m)) ∧
    ∀ n l m t : ℕ, Odd t → 4 * (l + m + 1) * (n + 1) < t →
    (charPoly n l m).eval (t : ℤ) = (chiValue n (l + m) t : ℤ) := by
  refine ⟨polyEq, fun n l m t hodd hb => ?_⟩
  have hPe : ∀ z : ℕ, ((charPoly n l m).map (Int.castRingHom ℚ)).eval (z : ℚ) =
      (((charPoly n l m).eval (z : ℤ) : ℤ) : ℚ) := by
    intro z
    have := eval_intCast_map (Int.castRingHom ℚ) (charPoly n l m) (z : ℤ)
    rw [Int.cast_natCast] at this
    rw [this]
    rfl
  have ht : t % 2 = 1 := Nat.odd_iff.1 hodd
  have := Rpoly_eval (n := n) (D := l + m) ht (by simpa using hb)
  rw [← polyEq, hPe] at this
  exact_mod_cast this.symm

end
end OMA.P_arxiv_1904_08903_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08903_c2.main := OMA.P_arxiv_1904_08903_c2.sol
