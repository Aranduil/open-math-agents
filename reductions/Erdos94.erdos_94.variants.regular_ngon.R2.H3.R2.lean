import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2

-- Reduction Erdos94.erdos_94.variants.regular_ngon.R2.H3.R2 of step Erdos94.erdos_94.variants.regular_ngon.R2.H3
-- Credit: @MonMothma1ABY

/-!
For each length, count the vertices seeing exactly one neighbor and the total
number of neighbors beyond the first two at each vertex. Write S and B for
these counts summed over the lengths. All these counts can be made separately
at each vertex, without identifying the lengths between rows.

In a counterexample every individual length has small degree variance compared
with the surplus T of ordered isosceles triples above n(n-1). Mark a most frequent
length. It occurs at least n+1 times. In the first case the required estimate
is linear in S and B. In the second, the term r(n-1-r) comes from packing singleton
counts into columns of capacity n-1. It suffices to take k to be the quotient
of S by n-1, but the proof works for any certificate k.
-/

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H3_R2

open EuclideanGeometry Finset

/-- A length with n+1 edges only needs a linear count of singleton incidences. -/
def H1 : Prop :=
  ∀ (P : Finset ℝ²), Odd P.card → ConvexIndep (P : Set ℝ²) →
    ∀ a ∈ distanceSet P, distanceMultiplicity P a = P.card + 1 →
    let n := (P.card : ℝ)
    let d := fun u p => (P.filter fun q => dist p q = u).card
    let T := (∑ u ∈ distanceSet P, ∑ p ∈ P, (d u p : ℝ)^2) - 2 * n * (n - 1)
    let S := ∑ u ∈ distanceSet P, ((P.filter fun p => d u p = 1).card : ℝ)
    let B := ∑ u ∈ distanceSet P, ∑ p ∈ P, ((d u p - 2 : ℕ) : ℝ)
    (∑ p ∈ P, ∑ q ∈ P, ((d a p : ℝ) - d a q)^2) < 2 * n * T →
    2 * B ≤ S

/-- For a denser length, use the remainder from the singleton packing bound. -/
def H2 : Prop :=
  ∀ (P : Finset ℝ²), Odd P.card → ConvexIndep (P : Set ℝ²) →
    ∀ a ∈ distanceSet P, P.card + 1 < distanceMultiplicity P a →
    let n := (P.card : ℝ)
    let d := fun u p => (P.filter fun q => dist p q = u).card
    let T := (∑ u ∈ distanceSet P, ∑ p ∈ P, (d u p : ℝ)^2) - 2 * n * (n - 1)
    let S := ∑ u ∈ distanceSet P, ((P.filter fun p => d u p = 1).card : ℝ)
    let B := ∑ u ∈ distanceSet P, ∑ p ∈ P, ((d u p - 2 : ℕ) : ℝ)
    (∑ p ∈ P, ∑ q ∈ P, ((d a p : ℝ) - d a q)^2) < 2 * n * T →
    ∃ k : ℕ, let r := S - k * (n - 1)
      2 * (distanceMultiplicity P a : ℝ) * B ≤ (n + 1) * S + r * (n - 1 - r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ad7d09a4e58bc8c565dcc90a21b1e60d6750214/reductions/Erdos94.erdos_94.variants.regular_ngon.R3.H2.R2.lean#L331-L343 (via LTS Wiki)
lemma pin_sum (P : Finset ℝ²) (u : ℝ) (hu : u ∈ distanceSet P) :
    (∑ p ∈ P, ∑ q ∈ P, if dist p q = u then (1:ℝ) else 0) =
      2 * (distanceMultiplicity P u : ℝ) := by
  classical
  have hn : u ≠ 0 := by
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hu
    exact dist_ne_zero.mpr (mem_offDiag.mp h).2.2
  rw [← Finset.sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  simp only [dist_self, Ne.symm hn, if_false, sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold distanceMultiplicity
  exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_card_offDiag_filter_dist_eq P u))).symm

lemma radius_profile (P : Finset ℝ²) (u : ℝ) (hu : u ∈ distanceSet P) :
    let d := fun p => (P.filter fun q => dist p q = u).card
    let s : ℝ := (P.filter fun p => d p = 1).card
    let b : ℝ := ∑ p ∈ P, ((d p - 2 : ℕ) : ℝ)
    let z : ℝ := (P.filter fun p => d p = 0).card
    2 * (distanceMultiplicity P u : ℝ) = 2 * P.card - 2 * z - s + b := by
  classical
  intro d s b z
  have hd (p : ℝ²) :
      (∑ q ∈ P, if dist p q = u then (1 : ℝ) else 0) =
        2 - 2 * (if d p = 0 then (1 : ℝ) else 0) -
          (if d p = 1 then (1 : ℝ) else 0) + ((d p - 2 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    change (d p : ℝ) = _
    by_cases h : d p = 0
    · simp [h]
    by_cases h' : d p = 1
    · norm_num [h']
    rw [if_neg h, if_neg h', Nat.cast_sub (show 2 ≤ d p by omega)]
    push_cast
    ring
  rw [← pin_sum P u hu]
  simp_rw [hd, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  simp [z, s, b, mul_comm]

/-- A lower bound on four times the energy deficit of one length. -/
lemma one_radius (n s b z m M : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (ht : s + z ≤ n) (hm : 2 * m = 2 * n - 2 * z - s + b) (hM : m ≤ M) :
    n * s + s * (n - s) - 2 * M * b ≤ 4 * (n * m - m^2) := by
  have hd : 0 ≤ 2 * m - s := by linarith
  have h : 0 ≤ 2 * z * (2 * m - s) + s * b + 2 * (M - m) * b :=
    add_nonneg (by positivity) (mul_nonneg (by linarith) hb)
  linear_combination h + (2 * m - s) * hm

lemma energy_of_credit (P : Finset ℝ²) (f : ℝ → ℝ)
    (hc : ∀ u ∈ distanceSet P, f u ≤
      4 * ((P.card : ℝ) * (distanceMultiplicity P u : ℝ) - (distanceMultiplicity P u : ℝ)^2))
    (h : 0 ≤ ∑ u ∈ distanceSet P, f u) :
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) / 2 := by
  have ht := h.trans (sum_le_sum hc)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_distanceMultiplicity,
    Nat.cast_choose_two] at ht
  linarith

/-- A graph of degree one everywhere has even order. -/
lemma singletons_lt (P : Finset ℝ²) (ho : Odd P.card) (u : ℝ) (hu : u ∈ distanceSet P) :
    (P.filter fun p => (P.filter fun q => dist p q = u).card = 1).card < P.card := by
  classical
  by_contra! h
  have all := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h
  have hd (p : ℝ²) (hp : p ∈ P) :
      (∑ q ∈ P, if dist p q = u then (1 : ℝ) else 0) = 1 := by
    have hx := (mem_filter.mp (show p ∈ P.filter fun x =>
        (P.filter fun q => dist x q = u).card = 1 by rw [all]; exact hp)).2
    rw [← Finset.sum_filter, sum_const, hx, one_smul]
  have e := pin_sum P u hu
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, mul_one] at e
  have eq : P.card = 2 * distanceMultiplicity P u := by exact_mod_cast e
  obtain ⟨k, hk⟩ := ho
  omega

/-- A concentrated list with entries bounded by a has the smallest total x(a-x).
Here k is arbitrary, so no division is needed even for a = 0. -/
lemma packing {ι : Type*} (U : Finset ι) (f : ι → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ i ∈ U, 0 ≤ f i ∧ f i ≤ a) (k : ℕ) :
    let r := (∑ i ∈ U, f i) - k * a
    r * (a - r) ≤ ∑ i ∈ U, f i * (a - f i) := by
  classical
  induction U using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty, zero_sub, sub_neg_eq_add]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  | @insert i U hi ih =>
    have h := hf i (mem_insert_self _ _)
    have hf' : ∀ j ∈ U, 0 ≤ f j ∧ f j ≤ a := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    by_cases hle : (k : ℝ) * a ≤ ∑ j ∈ U, f j
    · have hh := ih hf' k
      have hx := mul_nonneg h.1 (sub_nonneg.mpr hle)
      dsimp only at hh
      nlinarith
    · cases k with
      | zero =>
        push_cast at hle
        exact (hle (by simpa using sum_nonneg (fun j hj => (hf' j hj).1))).elim
      | succ k =>
        have hh := ih hf' k
        dsimp only at hh
        push_cast at hle ⊢
        have hx := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (le_of_not_ge hle))
        nlinarith

lemma energy_of_packing (P : Finset ℝ²) (ho : Odd P.card) (M : ℝ)
    (hM : ∀ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ≤ M) :
    let d := fun u p => (P.filter fun q => dist p q = u).card
    let s := fun u => ((P.filter fun p => d u p = 1).card : ℝ)
    let b := fun u => ∑ p ∈ P, ((d u p - 2 : ℕ) : ℝ)
    let S := ∑ u ∈ distanceSet P, s u
    let E := 2 * M * (∑ u ∈ distanceSet P, b u) - ((P.card : ℝ) + 1) * S
    (E ≤ 0 ∨ ∃ k : ℕ, let r := S - k * ((P.card : ℝ) - 1)
              E ≤ r * (P.card - 1 - r)) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) / 2 := by
  classical
  intro d s b S E h
  apply energy_of_credit P (fun u => ((P.card : ℝ) + 1) * s u + s u * (P.card - 1 - s u) - 2 * M * b u)
  · intro u hu
    let z : ℝ := (P.filter fun p => d u p = 0).card
    have ht : s u + z ≤ P.card := by
      have hle : (P.filter fun p => d u p = 1).card ≤ (P.filter fun p => ¬ d u p = 0).card :=
        card_le_card (by
          intro p hp
          obtain ⟨hp, he⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hp, by omega⟩)
      have he := Finset.card_filter_add_card_filter_not (s := P) (fun p => d u p = 0)
      unfold s z
      exact_mod_cast (show (P.filter fun p => d u p = 1).card +
        (P.filter fun p => d u p = 0).card ≤ P.card by omega)
    have hh := one_radius _ (s u) (b u) z _ M (by unfold s; positivity)
      (by unfold b; positivity) (by unfold z; positivity) ht (radius_profile P u hu) (hM u hu)
    linarith
  · rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hn : 1 ≤ (P.card : ℝ) := by exact_mod_cast (show 1 ≤ P.card from ho.pos)
    have hi (u) (hu : u ∈ distanceSet P) : 0 ≤ s u ∧ s u ≤ (P.card : ℝ) - 1 := by
      refine ⟨by unfold s; positivity, le_sub_iff_add_le.mpr ?_⟩
      unfold s d
      exact_mod_cast (singletons_lt P ho u hu)
    suffices E ≤ ∑ u ∈ distanceSet P, s u * (P.card - 1 - s u) by
      unfold E S at this
      linarith
    rcases h with he | ⟨k, hk⟩
    · exact he.trans (sum_nonneg fun u hu =>
        mul_nonneg (hi u hu).1 (sub_nonneg.mpr (hi u hu).2))
    · exact hk.trans (packing (distanceSet P) s _ (sub_nonneg.mpr hn) hi k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6cf161877164c6430a7c6dcd2d269eff611912d9/reductions/Erdos94.erdos_94.variants.regular_ngon.R1.H3.R2.lean#L36-L41 (via LTS Wiki)
lemma spread_identity {ι : Type*} (V : Finset ι) (f : ι → ℝ) :
    (∑ p ∈ V, ∑ q ∈ V, (f p - f q)^2) =
      2 * ((V.card : ℝ) * (∑ p ∈ V, (f p)^2) - (∑ p ∈ V, f p)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A single length with enough variation in its degrees already rules out a counterexample. -/
lemma necessary_spread (P : Finset ℝ²) (a : ℝ) (ha : a ∈ distanceSet P)
    (bad : (P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) / 2 <
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) :
    let n := (P.card : ℝ)
    let d := fun u p => (P.filter fun q => dist p q = u).card
    let T := (∑ u ∈ distanceSet P, ∑ p ∈ P, (d u p : ℝ)^2) - 2 * n * (n - 1)
    (∑ p ∈ P, ∑ q ∈ P, ((d a p : ℝ) - d a q)^2) < 2 * n * T := by
  classical
  intro n d T
  let V := fun u => ∑ p ∈ P, ∑ q ∈ P, ((d u p : ℝ) - d u q)^2
  have h (u : ℝ) (hu : u ∈ distanceSet P) :
      V u = 2 * (n * (∑ p ∈ P, (d u p : ℝ)^2) - 4 * (distanceMultiplicity P u : ℝ)^2) := by
    have hs : ∑ p ∈ P, (d u p : ℝ) = 2 * (distanceMultiplicity P u : ℝ) := by
      simpa [d] using pin_sum P u hu
    unfold V
    rw [spread_identity P (fun p => (d u p : ℝ)), hs, mul_pow]
    norm_num [n]
  have hl := single_le_sum (f := V) (fun u _ => by unfold V; positivity) ha
  rw [sum_congr rfl h, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hl
  change V a < 2 * n * T
  unfold T
  change n^2 * (n - 1) / 2 < _ at bad
  linarith

lemma maximal_small (P : Finset ℝ²)
    (h : ∀ u ∈ distanceSet P, distanceMultiplicity P u ≤ P.card) :
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) / 2 := by
  apply energy_of_credit P (fun _ => 0)
  · intro u hu
    have h' : (distanceMultiplicity P u : ℝ) ≤ P.card := by exact_mod_cast h u hu
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg (α := ℝ) (distanceMultiplicity P u))]
  · simp

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2.H3 := by
  classical
  intro h₁ h₂ P ho hP
  by_contra! bad
  have rich : ∃ a ∈ distanceSet P, P.card < distanceMultiplicity P a := by
    by_contra! h
    exact (not_le.mpr bad) (maximal_small P h)
  obtain ⟨b, hb, hb'⟩ := rich
  obtain ⟨a, ha, hm⟩ := exists_max_image (distanceSet P) (distanceMultiplicity P) ⟨b, hb⟩
  have ha' := lt_of_lt_of_le hb' (hm b hb)
  have hs := necessary_spread P a ha bad
  apply (not_le.mpr bad)
  apply energy_of_packing P ho (distanceMultiplicity P a) (fun u hu => by exact_mod_cast hm u hu)
  rcases (show P.card + 1 ≤ distanceMultiplicity P a from ha').eq_or_lt with h | h
  · left
    have ht := h₁ P ho hP a ha h.symm hs
    dsimp only at ht ⊢
    rw [← h, Nat.cast_add, Nat.cast_one, mul_comm (2 : ℝ) ((P.card : ℝ) + 1), mul_assoc]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left ht (by positivity))
  · right
    obtain ⟨k, hk⟩ := h₂ P ho hP a ha h hs
    refine ⟨k, ?_⟩
    dsimp only
    exact sub_le_iff_le_add'.mpr hk

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H3_R2
