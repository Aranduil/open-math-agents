import OMAReductions.R_mo_93972_R2
import Mathlib

-- Credit: @Qwert-ly
/-!
# Rounding rational agreements in blocks of eight

The two open problems ask for fractional certificates, split after the first
four possible positive row counts. A row may fall below seven expected hits
if it already has six fixed hits. At most half the rows may use this allowance.
We prove a stronger rounding statement preserving all marginals in convex hull.
-/

namespace OMA.R_mo_93972_R2_H1_R2
open Finset

def H1 : Prop := ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
    (T : I → Finset (B × Fin 8)),
    0 < Fintype.card I → Fintype.card I ≤ 64 →
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
    (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ (s : I → Bool) (x : B × Fin 8 → ℚ),
      let c := fun p => ((univ.filter (fun i => p ∈ T i)).filter (fun i => s i)).card
      let h := fun i p => if s i then x p else 1 - x p
      (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
      (∀ b, ∑ j, x (b,j) = 4) ∧
      (∀ p q, p.1 = q.1 → 0 < x p ∧ x p < 1 → 0 < x q ∧ x q < 1 → c p = c q) ∧
      (∀ i, 7 ≤ ∑ p ∈ T i, h i p ∨ 6 ≤ ((T i).filter (fun p => h i p = 1)).card) ∧
      2 * (univ.filter (fun i => (∑ p ∈ T i, h i p) < 7)).card ≤ Fintype.card I

def H2 : Prop := ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
    (T : I → Finset (B × Fin 8)),
    64 < Fintype.card I →
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
    (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ (s : I → Bool) (x : B × Fin 8 → ℚ),
      let c := fun p => ((univ.filter (fun i => p ∈ T i)).filter (fun i => s i)).card
      let h := fun i p => if s i then x p else 1 - x p
      (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
      (∀ b, ∑ j, x (b,j) = 4) ∧
      (∀ p q, p.1 = q.1 → 0 < x p ∧ x p < 1 → 0 < x q ∧ x q < 1 → c p = c q) ∧
      (∀ i, 7 ≤ ∑ p ∈ T i, h i p ∨ 6 ≤ ((T i).filter (fun p => h i p = 1)).card) ∧
      2 * (univ.filter (fun i => (∑ p ∈ T i, h i p) < 7)).card ≤ Fintype.card I

section

variable {E B I : Type}

private def live (t : ℚ) : Prop := 0 < t ∧ t < 1

private instance liveDec (t : ℚ) : Decidable (live t) := by unfold live; infer_instance

private def mass (t : ℚ) : ℚ := if live t then t else 0

private def hit (s : Bool) (t : ℚ) : ℚ := if s then t else 1 - t

private def box (x : E → ℚ) := ∀ p, 0 ≤ x p ∧ x p ≤ 1

private def free [Fintype E] (x : E → ℚ) := univ.filter (fun p => live (x p))

private lemma mem_free [Fintype E] {x : E → ℚ} {p : E} :
    p ∈ free x ↔ live (x p) := by simp [free]

private lemma fixed {t : ℚ} (ht : 0 ≤ t ∧ t ≤ 1) (hn : ¬ live t) :
    t = 0 ∨ t = 1 := by unfold live at hn; grind

private lemma hit_live (s : Bool) {t : ℚ} : live (hit s t) ↔ live t := by
  cases s <;> simp [hit, live]
  grind

private lemma hit_box (s : Bool) {t : ℚ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ hit s t ∧ hit s t ≤ 1 := by
  cases s <;> simp [hit] <;> grind

private lemma mass_nn (t : ℚ) : 0 ≤ mass t := by
  unfold mass
  split
  · exact le_of_lt ‹live t›.1
  · exact le_rfl

private lemma mass_split (S : Finset E) (x : E → ℚ) (hx : box x) :
    (∑ p ∈ S, mass (x p)) = (∑ p ∈ S, x p) - ((S.filter (fun p => x p = 1)).card : ℚ) := by
  rw [← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : live (x p)
  · simp [mass, h, ne_of_lt h.2]
  rcases fixed (hx p) h with he|he <;> norm_num [mass, he, live]

-- Removing the ones from a balanced block leaves an integer sum.
-- If any coordinate is live, this sum is positive, hence at least one.
private lemma quota (x : Fin 8 → ℚ) (hx : box x) (bal : ∑ j, x j = 4)
    (h : ∃ j, live (x j)) : 1 ≤ ∑ j, mass (x j) := by
  obtain ⟨j,hj⟩ := h
  have pos : 0 < ∑ j, mass (x j) :=
    sum_pos' (fun i _ => mass_nn _) ⟨j, mem_univ _, by simpa [mass, hj] using hj.1⟩
  rw [mass_split _ _ hx, bal] at pos ⊢
  have lt : (univ.filter (fun i => x i = 1)).card < 4 := by
    exact_mod_cast (sub_pos.mp pos)
  have le : ((univ.filter (fun i => x i = 1)).card : ℚ) ≤ 3 := by exact_mod_cast (by omega :
    (univ.filter (fun i => x i = 1)).card ≤ 3)
  linarith

variable [Fintype B] [Fintype I] [DecidableEq B]

private def plus (T : I → Finset (B × Fin 8)) (s : I → Bool) (p : B × Fin 8) :=
  ((univ.filter (fun i => p ∈ T i)).filter (fun i => s i)).card

private def tied (T : I → Finset (B × Fin 8)) (s : I → Bool) (x : B × Fin 8 → ℚ) :=
  ∀ p q, p.1 = q.1 → live (x p) → live (x q) → plus T s p = plus T s q

private def pins (S : Finset E) (s : Bool) (x : E → ℚ) :=
  (S.filter (fun p => hit s (x p) = 1)).card

private def demand (T : I → Finset E) (s : I → Bool) (x : E → ℚ) :=
  ∀ i, 7 ≤ ∑ p ∈ T i, hit (s i) (x p) ∨ 6 ≤ pins (T i) (s i) x

private def active (T : I → Finset E) (s : I → Bool) (x : E → ℚ) :=
  univ.filter fun i => pins (T i) (s i) x < 6

private def credit (T : I → Finset E) (s : I → Bool) (x : E → ℚ) (i : I) :=
  ∑ p ∈ T i, mass (hit (s i) (x p))

private lemma credit_bound {T : I → Finset E} {s : I → Bool} {x : E → ℚ}
    (hx : box x) (hd : demand T s x) {i : I} (hi : i ∈ active T s x) :
    2 ≤ credit T s x i := by
  have hp := (mem_filter.mp hi).2
  have hle : (pins (T i) (s i) x : ℚ) ≤ 5 := by
    exact_mod_cast (show pins (T i) (s i) x ≤ 5 by omega)
  have h := (hd i).resolve_right (not_le.mpr hp)
  unfold credit
  rw [mass_split _ (fun p => hit (s i) (x p)) (fun p => hit_box _ (hx p))]
  unfold pins at hle
  linarith

private def receipts (T : I → Finset (B × Fin 8)) (s : I → Bool)
    (x : B × Fin 8 → ℚ) (p : B × Fin 8) :=
  ∑ i ∈ univ.filter (fun i => p ∈ T i), mass (hit (s i) (x p))

private lemma exchange [Fintype E] [DecidableEq E] (T : I → Finset E) (f : I → E → ℚ) :
    (∑ i, ∑ p ∈ T i, f i p) = ∑ p, ∑ i ∈ univ.filter (fun i => p ∈ T i), f i p := by
  simp only [sum_filter]
  rw [sum_comm (s := (univ : Finset E))]
  simp

omit [Fintype B] in
private lemma receipt_formula {T : I → Finset (B × Fin 8)}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (s : I → Bool) (x : B × Fin 8 → ℚ) (p : B × Fin 8) :
    receipts T s x p = plus T s p * mass (x p) + (2 - (plus T s p : ℚ)) * mass (1 - x p) := by
  let S := univ.filter (fun i => p ∈ T i)
  have eq : ((S.filter (fun i => ¬ s i = true)).card : ℚ) + (plus T s p : ℚ) = 2 := by
    exact_mod_cast ((Nat.add_comm _ _).trans
      ((card_filter_add_card_filter_not (s := S) (fun i => s i = true)).trans (deg p)))
  rw [← eq_sub_of_add_eq eq]
  unfold receipts
  rw [← sum_filter_add_sum_filter_not _ (fun i => s i = true)]
  congr 1
  · rw [sum_congr rfl (g := fun _ => mass (x p)) (fun i hi => by
      simp [hit, (mem_filter.mp hi).2])]
    simp [plus]
  · rw [sum_congr rfl (g := fun _ => mass (1 - x p)) (fun i hi => by
      simp [hit, (mem_filter.mp hi).2])]
    simp [S]

private def blocks (x : B × Fin 8 → ℚ) := (free x).image Prod.fst

private lemma mem_blocks {x : B × Fin 8 → ℚ} {b : B} :
    b ∈ blocks x ↔ ∃ j, live (x (b,j)) := by
  simp [blocks, mem_image, Prod.exists, mem_free]

private lemma mass_pair (t : ℚ) :
    mass t + mass (1 - t) = if live t then 1 else 0 := by
  have h : live (1 - t) ↔ live t := hit_live false
  simp only [mass, h]
  split <;> ring

-- If the common positive endpoint count is c, the fractional losses
-- are (2-c) times the red mass plus c times the blue mass. Both masses
-- are at least one, so every live block costs at least two hits.
private lemma block_bound {T : I → Finset (B × Fin 8)} {s : I → Bool} {x : B × Fin 8 → ℚ}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hx : box x) (bal : ∀ b, ∑ j, x (b,j) = 4) (ht : tied T s x) (b : B) :
    (∑ j, receipts T s x (b,j)) + (if b ∈ blocks x then 2 else 0) ≤
      2 * ∑ j, if live (x (b,j)) then (1 : ℚ) else 0 := by
  by_cases hb : b ∈ blocks x
  · obtain ⟨k,hk⟩ := mem_blocks.mp hb
    let c : ℚ := plus T s (b,k)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have hc' : c ≤ 2 := by
      unfold c
      exact_mod_cast (show plus T s (b,k) ≤ 2 from
        le_trans (card_filter_le _ _) (deg (b,k)).le)
    have eq (j : Fin 8) : receipts T s x (b,j) =
        c * mass (x (b,j)) + (2 - c) * mass (1 - x (b,j)) := by
      rw [receipt_formula deg]
      by_cases hj : live (x (b,j))
      · rw [ht (b,j) (b,k) rfl hj hk]
      · have hn : ¬ live (1 - x (b,j)) := mt (hit_live false).mp hj
        simp [mass, hj, hn]
    have red := quota (fun j => x (b,j)) (fun j => hx _) (bal b) ⟨k,hk⟩
    have blue := quota (fun j => 1 - x (b,j)) (fun j => hit_box false (hx (b,j)))
      (by rw [sum_sub_distrib, bal]; norm_num) ⟨k, (hit_live false).mpr hk⟩
    simp only [if_pos hb, eq, ← mass_pair, sum_add_distrib, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left red (sub_nonneg.mpr hc'),
      mul_le_mul_of_nonneg_left blue hc]
  · have hn (j : Fin 8) : ¬ live (x (b,j)) := fun h => hb (mem_blocks.mpr ⟨j,h⟩)
    have hn' (j : Fin 8) : ¬ live (1 - x (b,j)) := mt (hit_live false).mp (hn j)
    simp [receipt_formula deg, mass, hn, hn', hb]

private lemma total_bound {T : I → Finset (B × Fin 8)} {s : I → Bool} {x : B × Fin 8 → ℚ}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hx : box x) (bal : ∀ b, ∑ j, x (b,j) = 4) (ht : tied T s x) :
    (∑ i, credit T s x i) + 2 * (blocks x).card ≤ 2 * ((free x).card : ℚ) := by
  have h := sum_le_sum (s := univ) (fun b _ => block_bound deg hx bal ht b)
  rw [sum_add_distrib, ← Fintype.sum_prod_type (f := receipts T s x), ← mul_sum] at h
  have cost : (∑ b, if b ∈ blocks x then (2 : ℚ) else 0) = 2 * (blocks x).card := by
    rw [← sum_filter]
    simp [mul_comm]
  rw [cost] at h
  unfold credit
  rw [exchange T (fun i p => mass (hit (s i) (x p)))]
  unfold free
  rw [← sum_boole, Fintype.sum_prod_type (f := fun p => if live (x p) then (1 : ℚ) else 0)]
  exact h

-- Equality leaves no fractional incidence outside the active rows.
-- Each active row needs at least two fractional hits. Consequently
-- twice the number of active rows is at most twice the number of
-- fractional points minus twice the number of live blocks.
private lemma budget {T : I → Finset (B × Fin 8)} {s : I → Bool} {x : B × Fin 8 → ℚ}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hx : box x) (bal : ∀ b, ∑ j, x (b,j) = 4) (ht : tied T s x) (hd : demand T s x) :
    (blocks x).card + (active T s x).card ≤ (free x).card ∧
    ((blocks x).card + (active T s x).card = (free x).card →
      ∀ i, i ∉ active T s x → ∀ p ∈ T i, p ∉ free x) := by
  classical
  let U := active T s x
  let f := fun i => if i ∈ U then (2 : ℚ) else 0
  have lower (i) (_ : i ∈ univ) : f i ≤ credit T s x i := by
    unfold f
    split
    · exact credit_bound hx hd ‹i ∈ U›
    · exact sum_nonneg fun _ _ => mass_nn _
  have fs : ∑ i, f i = 2 * (U.card : ℚ) := by
    unfold f
    rw [← sum_filter]
    simp [mul_comm]
  have low := sum_le_sum lower
  have high := total_bound deg hx bal ht
  constructor
  · have le : ((blocks x).card : ℚ) + U.card ≤ (free x).card := by linarith
    exact_mod_cast le
  intro he i hi p hp hfree
  have eq : ((blocks x).card : ℚ) + U.card = (free x).card := by exact_mod_cast he
  have heq := (sum_eq_sum_iff_of_le lower).mp (by linarith) i (mem_univ _)
  have hz : credit T s x i = 0 := heq.symm.trans (if_neg hi)
  have he' := (sum_eq_zero_iff_of_nonneg (fun _ _ => mass_nn _)).mp hz p hp
  have hl := (hit_live (s i)).mpr (mem_free.mp hfree)
  exact hl.1.ne' ((if_pos hl).symm.trans he')

-- Directions use ordinary row sums. For a negative row the change
-- in hit sum is just the negative of the change in its ordinary sum.
private def extend [DecidableEq E] (F : Finset E) (v : ↥F → ℚ) (p : E) :=
  if h : p ∈ F then v ⟨p,h⟩ else 0

private def equations (T : I → Finset (B × Fin 8)) (F : Finset (B × Fin 8))
    (D : Finset B) (U : Finset I) :
    (↥F → ℚ) →ₗ[ℚ] ((↥D → ℚ) × (↥U → ℚ)) where
  toFun v := (fun b => ∑ j, extend F v (b.val,j), fun i => ∑ p ∈ T i.val, extend F v p)
  map_add' v w := by
    have add (p) : extend F (v + w) p = extend F v p + extend F w p := by
      unfold extend
      split <;> simp
    apply Prod.ext <;> funext i <;>
      simp only [add, sum_add_distrib, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  map_smul' a v := by
    have scale (p) : extend F (a • v) p = a * extend F v p := by
      unfold extend
      split <;> simp
    apply Prod.ext <;> funext i <;> simp [scale, ← mul_sum]

private lemma double_count {T : I → Finset (B × Fin 8)}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2) (d : B × Fin 8 → ℚ) :
    (∑ i, ∑ p ∈ T i, d p) = 2 * ∑ b, ∑ j, d (b,j) := by
  rw [exchange T (fun _ p => d p), ← Fintype.sum_prod_type d, mul_sum]
  simp [deg]

private lemma singular {T : I → Finset (B × Fin 8)} {F : Finset (B × Fin 8)}
    {D : Finset B} {U : Finset I}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hD : D = F.image Prod.fst) (ne : F.Nonempty)
    (size : D.card + U.card ≤ F.card)
    (tight : D.card + U.card = F.card → ∀ i, i ∉ U → ∀ p ∈ T i, p ∉ F) :
    ¬ Function.Injective (equations T F D U) := by
  classical
  intro inj
  have rev := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_coe] at rev
  have eq := le_antisymm size rev
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, eq] :
      Module.finrank ℚ (↥F → ℚ) = Module.finrank ℚ ((↥D → ℚ) × (↥U → ℚ)))).mp inj
  -- In the square case surjectivity would permit unit block changes
  -- and zero row changes. Summing by the two endpoints forbids this.
  obtain ⟨v,hv⟩ := sur (fun _ => 1, fun _ => 0)
  have rows (i) : ∑ p ∈ T i, extend F v p = 0 := by
    by_cases hi : i ∈ U
    · exact congrFun (congrArg Prod.snd hv) ⟨i,hi⟩
    exact sum_eq_zero fun p hp => dif_neg (tight eq i hi p hp)
  have cols (b) : ∑ j, extend F v (b,j) = if b ∈ D then 1 else 0 := by
    split
    · exact congrFun (congrArg Prod.fst hv) ⟨b,‹b ∈ D›⟩
    · refine sum_eq_zero fun j _ => dif_neg fun hj => ?_
      exact ‹b ∉ D› (hD.symm ▸ mem_image_of_mem Prod.fst hj)
  have dc := double_count deg (extend F v)
  simp only [rows, sum_const_zero, cols, sum_boole] at dc
  have pos : 0 < D.card := card_pos.mpr (hD.symm ▸ ne.image _)
  have nz : (0 : ℚ) < 2 * (D.card : ℚ) := by positivity
  apply nz.ne
  simpa only [filter_mem_eq_inter, univ_inter] using dc

private def preserves (T : I → Finset (B × Fin 8)) (s : I → Bool)
    (x d : B × Fin 8 → ℚ) :=
  (∀ p, p ∉ free x → d p = 0) ∧ (∀ b, ∑ j, d (b,j) = 0) ∧
  (∀ i ∈ active T s x, ∑ p ∈ T i, d p = 0)

private lemma direction {T : I → Finset (B × Fin 8)} {s : I → Bool} {x : B × Fin 8 → ℚ}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hx : box x) (bal : ∀ b, ∑ j, x (b,j) = 4) (ht : tied T s x) (hd : demand T s x)
    (hne : (free x).Nonempty) : ∃ d, d ≠ 0 ∧ preserves T s x d := by
  obtain ⟨size,tight⟩ := budget deg hx bal ht hd
  have fail := singular deg (D := blocks x) rfl hne size tight
  let L := equations T (free x) (blocks x) (active T s x)
  have ex : ∃ v, v ≠ 0 ∧ L v = 0 := by
    by_contra! h
    apply fail
    intro v w he
    by_contra hn
    exact h (v-w) (sub_ne_zero.mpr hn) (by rw [map_sub, show L v = L w from he, sub_self])
  obtain ⟨v,hv,eq⟩ := ex
  refine ⟨extend (free x) v, ?_, fun p hp => dif_neg hp, ?_, ?_⟩
  · intro hz
    apply hv
    funext p
    simpa [extend, p.property] using congrFun hz p.val
  · intro b
    by_cases hb : b ∈ blocks x
    · exact congrFun (congrArg Prod.fst eq) ⟨b,hb⟩
    exact sum_eq_zero fun j _ => dif_neg (fun h => hb (mem_image_of_mem Prod.fst h))
  · intro i hi
    exact congrFun (congrArg Prod.snd eq) ⟨i,hi⟩

-- First contact with either wall of the unit interval.
private def travel (t u : ℚ) := if 0 < u then (1 - t) / u else t / (-u)

private lemma travel_pos {t u : ℚ} (h : live t) (hu : u ≠ 0) : 0 < travel t u := by
  unfold travel
  split
  · exact div_pos (sub_pos.mpr h.2) ‹0 < u›
  · exact div_pos h.1 (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp ‹¬ 0 < u›) hu))

private lemma travel_box {t u a : ℚ} (h : live t) (hu : u ≠ 0)
    (ha : 0 < a) (le : a ≤ travel t u) : 0 ≤ t + a * u ∧ t + a * u ≤ 1 := by
  unfold travel at le
  split at le
  · have := (le_div_iff₀ ‹0 < u›).mp le
    constructor
    · exact add_nonneg h.1.le (mul_pos ha ‹0 < u›).le
    · linarith
  · have hn := lt_of_le_of_ne (not_lt.mp ‹¬ 0 < u›) hu
    have := (le_div_iff₀ (neg_pos.mpr hn)).mp le
    constructor <;> linarith [h.2, mul_neg_of_pos_of_neg ha hn]

private lemma travel_stop {t u : ℚ} (hu : u ≠ 0) : ¬ live (t + travel t u * u) := by
  unfold travel
  split
  · rw [div_mul_cancel₀ _ hu]
    unfold live
    grind
  · rw [div_neg, neg_mul, div_mul_cancel₀ _ hu]
    simp [live]

private lemma boundary [Fintype E] {x d : E → ℚ} (hx : box x) (hne : d ≠ 0)
    (supp : ∀ p, p ∉ free x → d p = 0) :
    ∃ a : ℚ, 0 < a ∧ box (x + a • d) ∧ (free (x + a • d)).card < (free x).card := by
  let S := univ.filter fun p => d p ≠ 0
  have ne : S.Nonempty := by
    by_contra hn
    apply hne
    funext p
    exact of_not_not fun hp => hn ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have fd (p) (hp : d p ≠ 0) : live (x p) :=
    mem_free.mp (of_not_not fun h => hp (supp p h))
  obtain ⟨q,hq,minq⟩ := exists_min_image S (fun p => travel (x p) (d p)) ne
  have dq := (mem_filter.mp hq).2
  have pos := travel_pos (fd q dq) dq
  refine ⟨_,pos,?_,card_lt_card ⟨?_,?_⟩⟩
  · intro p
    by_cases hp : d p = 0
    · simpa [hp] using hx p
    exact travel_box (fd p hp) hp pos (minq p (mem_filter.mpr ⟨mem_univ _,hp⟩))
  · intro p hp
    by_contra hn
    exact hn (by simpa [mem_free, supp p hn] using hp)
  · intro sub
    have hh := mem_free.mp (sub (mem_free.mpr (fd q dq)))
    exact travel_stop (t := x q) dq hh

private lemma shifted_sum (S : Finset E) (x d : E → ℚ) (a : ℚ) (hz : ∑ p ∈ S, d p = 0) :
    ∑ p ∈ S, (x + a • d) p = ∑ p ∈ S, x p := by
  simp [sum_add_distrib, ← mul_sum, hz]

private lemma shifted_hits (S : Finset E) (x d : E → ℚ) (a : ℚ) (s : Bool)
    (hz : ∑ p ∈ S, d p = 0) :
    ∑ p ∈ S, hit s ((x + a • d) p) = ∑ p ∈ S, hit s (x p) := by
  cases s
  · simp only [hit, Bool.false_eq_true, if_false, sum_sub_distrib, shifted_sum S x d a hz]
  · exact shifted_sum S x d a hz

omit [DecidableEq B] in
private lemma shifted_demand {T : I → Finset (B × Fin 8)} {s : I → Bool} {x d : B × Fin 8 → ℚ}
    (hd : demand T s x) (hp : preserves T s x d) (a : ℚ) : demand T s (x + a • d) := by
  intro i
  by_cases hi : pins (T i) (s i) x < 6
  · left
    rw [shifted_hits _ _ _ _ _ (hp.2.2 i (mem_filter.mpr ⟨mem_univ _,hi⟩))]
    exact (hd i).resolve_right (not_le.mpr hi)
  right
  apply le_trans (le_of_not_gt hi)
  apply card_le_card
  intro p h
  obtain ⟨hm,he⟩ := mem_filter.mp h
  have hn : p ∉ free x := fun hh => (hit_live (s i) |>.mpr (mem_free.mp hh)).2.ne he
  exact mem_filter.mpr ⟨hm, by simpa [hp.1 p hn] using he⟩

private def balanced (x : B × Fin 8 → ℚ) := ∀ b, ∑ j, x (b,j) = 4

private def endpoints (T : I → Finset (B × Fin 8)) (s : I → Bool) :
    Set (B × Fin 8 → ℚ) :=
  {y | box y ∧ balanced y ∧ free y = ∅ ∧ ∀ i, 6 ≤ pins (T i) (s i) y}

private lemma integral_hits [Fintype E] {x : E → ℚ} (hx : box x) (hf : free x = ∅)
    (S : Finset E) (s : Bool) :
    (∑ p ∈ S, hit s (x p)) = (pins S s x : ℚ) := by
  have eq := mass_split S (fun p => hit s (x p)) (fun p => hit_box s (hx p))
  have hn (p) : ¬ live (hit s (x p)) := by
    rw [hit_live, ← mem_free, hf]
    simp
  rw [← sub_eq_zero]
  exact eq.symm.trans (sum_eq_zero fun p _ => if_neg (hn p))

private lemma convex_step {C : Set (E → ℚ)} (hc : Convex ℚ C) (x d : E → ℚ)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h₁ : x + a • d ∈ C) (h₂ : x + b • -d ∈ C) :
    x ∈ C := by
  have hs : 0 < a + b := add_pos ha hb
  have eq : b / (a + b) + a / (a + b) = 1 := by rw [← add_div, add_comm b, div_self hs.ne']
  have comb := hc h₁ h₂ (div_pos hb hs).le (div_pos ha hs).le eq
  have e : (b / (a + b)) • (x + a • d) + (a / (a + b)) • (x + b • -d) = x := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  exact e ▸ comb

private lemma step {T : I → Finset (B × Fin 8)} {s : I → Bool} {x d : B × Fin 8 → ℚ}
    (hx : box x) (bal : balanced x) (ht : tied T s x) (hd : demand T s x)
    (nd : d ≠ 0) (hp : preserves T s x d) :
    ∃ a : ℚ, 0 < a ∧
      let y := x + a • d
      box y ∧ balanced y ∧ tied T s y ∧ demand T s y ∧ (free y).card < (free x).card := by
  obtain ⟨a,ha,hy,hlt⟩ := boundary hx nd hp.1
  refine ⟨a,ha,hy,?_,?_,shifted_demand hd hp a,hlt⟩
  · intro b
    exact (shifted_sum univ (fun j => x (b,j)) (fun j => d (b,j)) a (hp.2.1 b)).trans (bal b)
  · have sub (p) (h : live ((x + a • d) p)) : live (x p) := by
      by_contra hn
      have hz := hp.1 p (mt mem_free.mp hn)
      exact hn (by simpa [hz] using h)
    exact fun p q he h k => ht p q he (sub p h) (sub q k)

-- The two first contacts have strictly smaller fractional support.
-- Weighting them by opposite travel distances recovers x exactly.
private lemma rounding {T : I → Finset (B × Fin 8)} {s : I → Bool}
    (deg : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2)
    (x : B × Fin 8 → ℚ) (hx : box x) (bal : balanced x) (ht : tied T s x)
    (hd : demand T s x) : x ∈ convexHull ℚ (endpoints T s) := by
  induction hn : (free x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases (free x).eq_empty_or_nonempty with hf|hf
    · apply subset_convexHull ℚ (endpoints T s)
      refine ⟨hx,bal,hf,fun i => ?_⟩
      rcases hd i with he|he
      · rw [integral_hits hx hf] at he
        have : 7 ≤ pins (T i) (s i) x := by exact_mod_cast he
        omega
      · exact he
    obtain ⟨d,nd,hp⟩ := direction deg hx bal ht hd hf
    have move (v) (nv : v ≠ 0) (hv : preserves T s x v) :
        ∃ a : ℚ, 0 < a ∧ x + a • v ∈ convexHull ℚ (endpoints T s) := by
      obtain ⟨a,ha,hy,balanceY,ty,dy,lt⟩ := step hx bal ht hd nv hv
      refine ⟨a,ha,ih _ (lt.trans_eq hn) _ hy balanceY ty dy rfl⟩
    obtain ⟨a,ha,h₁⟩ := move d nd hp
    have neg : preserves T s x (-d) := by
      refine ⟨fun p h => by simp [hp.1 p h], fun b => ?_, fun i hi => ?_⟩
      · simp [sum_neg_distrib, hp.2.1 b]
      · simp [sum_neg_distrib, hp.2.2 i hi]
    obtain ⟨b,hb,h₂⟩ := move (-d) (neg_ne_zero.mpr nd) neg
    exact convex_step (convex_convexHull ℚ _) x d ha hb h₁ h₂

-- With the additional bound on exceptions, some integral outcome has
-- at least 13/2 agreements per row on average.
private def score (T : I → Finset E) (s : I → Bool) (x : E → ℚ) :=
  ∑ i, ∑ p ∈ T i, hit (s i) (x p)

private lemma expected {T : I → Finset E} {s : I → Bool} {x : E → ℚ}
    (hx : box x) (hd : demand T s x)
    (lim : 2 * (univ.filter (fun i => (∑ p ∈ T i, hit (s i) (x p)) < 7)).card ≤ Fintype.card I) :
    13 / 2 * (Fintype.card I : ℚ) ≤ score T s x := by
  let H := fun i => ∑ p ∈ T i, hit (s i) (x p)
  have lower (i : I) (_ : i ∈ univ) : 7 - (if H i < 7 then (1 : ℚ) else 0) ≤ H i := by
    split
    · have big := (hd i).resolve_left (not_le.mpr ‹H i < 7›)
      have h6 : (6 : ℚ) ≤ pins (T i) (s i) x := by exact_mod_cast big
      have hm : 0 ≤ ∑ p ∈ T i, mass (hit (s i) (x p)) := sum_nonneg fun _ _ => mass_nn _
      rw [mass_split _ (fun p => hit (s i) (x p)) (fun p => hit_box _ (hx p))] at hm
      unfold H
      unfold pins at h6
      linarith
    · linarith
  have he := sum_le_sum lower
  rw [sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul] at he
  have hlim : 2 * ((univ.filter (fun i => H i < 7)).card : ℚ) ≤ Fintype.card I := by
    exact_mod_cast lim
  change _ ≤ ∑ i, H i
  linarith

private lemma score_mix (T : I → Finset E) (s : I → Bool) (x y : E → ℚ)
    {a b : ℚ} (hab : a + b = 1) :
    score T s (a • x + b • y) = a * score T s x + b * score T s y := by
  unfold score
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  cases s i <;> simp [hit]
  linarith

omit [DecidableEq B] in
private lemma select_outcome {T : I → Finset (B × Fin 8)} {s : I → Bool} {x : B × Fin 8 → ℚ}
    (hull : x ∈ convexHull ℚ (endpoints T s)) (hx : box x) (hd : demand T s x)
    (lim : 2 * (univ.filter (fun i => (∑ p ∈ T i, hit (s i) (x p)) < 7)).card ≤ Fintype.card I) :
    ∃ y ∈ endpoints T s, 13 / 2 * (Fintype.card I : ℚ) ≤ score T s y := by
  by_contra! bad
  let k := 13 / 2 * (Fintype.card I : ℚ)
  have cv : Convex ℚ {y | score T s y < k} := by
    intro u hu v hv a b ha hb hab
    change score T s u < k at hu
    change score T s v < k at hv
    change score T s _ < k
    rw [score_mix T s u v hab]
    rcases ha.eq_or_lt with h|h
    · subst a
      simp at hab
      simpa [hab] using hv
    · linarith only [mul_lt_mul_of_pos_left hu h, mul_le_mul_of_nonneg_left hv.le hb,
        congrArg (fun t => t * k) hab]
  exact (not_lt.mpr (expected hx hd lim)) (convexHull_min (fun y hy => bad y hy) cv hull)

omit [Fintype I] [DecidableEq B] in
private lemma colour {T : I → Finset (B × Fin 8)} {s : I → Bool} {y : B × Fin 8 → ℚ}
    (sz : ∀ i, (T i).card = 9) (hy : y ∈ endpoints T s) :
    ∃ a : B → Finset (Fin 8), (∀ b, (a b).card = 4) ∧
      ∀ i, ((T i).filter (fun p => p.2 ∈ a p.1)).card ≤ 3 ∨
           ((T i).filter (fun p => p.2 ∉ a p.1)).card ≤ 3 := by
  obtain ⟨hb,bal,hf,hits⟩ := hy
  let a := fun b => univ.filter fun j => y (b,j) = 1
  have zero (p) : ¬ live (y p) := by rw [← mem_free, hf]; simp
  refine ⟨a,fun b => ?_,fun i => ?_⟩
  · have eq := mass_split univ (fun j => y (b,j)) (fun j => hb _)
    rw [bal b] at eq
    simp only [mass, if_neg (zero _), sum_const_zero] at eq
    unfold a
    exact_mod_cast (sub_eq_zero.mp eq.symm).symm
  have total := card_filter_add_card_filter_not (s := T i) (fun p => p.2 ∈ a p.1)
  have cnt := hits i
  have size := sz i
  cases he : s i
  · have blue : 6 ≤ ((T i).filter (fun p => p.2 ∉ a p.1)).card := by
      apply le_trans cnt
      apply card_le_card
      intro p hp
      obtain ⟨hm,hh⟩ := mem_filter.mp hp
      simp [hit, he] at hh
      exact mem_filter.mpr ⟨hm, by simp [a, hh]⟩
    left
    omega
  · have red : 6 ≤ ((T i).filter (fun p => p.2 ∈ a p.1)).card := by
      simpa [pins,hit,he,a] using cnt
    right
    omega

end

theorem main : H1 → H2 → OMA.R_mo_93972_R2.H1 := by
  intro small large B I fB fI dB T sz sep deg lin
  by_cases hn : Fintype.card I = 0
  · let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp hn
    exact ⟨fun _ => {0,1,2,3}, fun _ => (by decide : ({0,1,2,3} : Finset (Fin 8)).card = 4),
      fun i => isEmptyElim i⟩
  have cert : ∃ (s : I → Bool) (x : B × Fin 8 → ℚ),
      box x ∧ balanced x ∧ tied T s x ∧ demand T s x ∧
      2 * (univ.filter (fun i => (∑ p ∈ T i, hit (s i) (x p)) < 7)).card ≤ Fintype.card I := by
    rcases le_or_gt (Fintype.card I) 64 with h|h
    · exact small B I T (Nat.pos_of_ne_zero hn) h sz sep deg lin
    · exact large B I T h sz sep deg lin
  obtain ⟨s,x,hx,bal,ht,hd,limit⟩ := cert
  have hull := rounding deg x hx bal ht hd
  obtain ⟨y,hy,_⟩ := select_outcome hull hx hd limit
  exact colour sz hy

end OMA.R_mo_93972_R2_H1_R2
