import OMAReductions.R_oeis_a384004_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1.H2 by proving:
1. Smooth-dominance obstruction: for any prime set P dominating k.primeFactors via an injection f
   with f p <= p and either some strict drop f p < p or an extra prime q in P with q < k, any
   P-smooth integer t with P-smooth count equal to A010846 k must omit at least one prime of P.
2. Exact cardinality-dependent lower bounds and polynomial upper bounds on A010846 k:
   - card = 2 implies k > 2^68 and 3 * n <= (Nat.log 2 k + 3)^2;
   - card = 3 implies k >= 955514880 and 18 * n <= (Nat.log 2 k + 4)^3;
   - card = 4 implies k >= 2100875 and 180 * n <= (Nat.log 2 k + 6)^4;
   - card >= 6 implies k >= 30030^2 = 901800900.
3. Certified finite exclusion of all powerful non-prime-power k in (1000000, 20000000] with
   A010846 k > 1519 (210 candidates across 152 prime tuples with card >= 4 and rad <= 4472),
   accelerated via kernel-verified balanced BSTs for {2,3}-smooth (206 nodes) and {2,3,5}-smooth
   (861 nodes) integers up to 20000000 plus per-tuple monotonicity pruning (134/152 tuples closed
   by a single count check), raising the lower bound 20x from 1000000 to 20000000.
4. Four-way disjoint split of the remaining pairs by (k.primeFactors.card, l.primeFactors.card):
   H1: (2, 2), H2: (2, >= 3), H3: (3, >= 3), H4: (>= 4, >= 4).
-/

namespace OMA.R_oeis_a384004_R1_H2_R1
open OMA.S_oeis_a384004

/-! Section A: Smooth-row basics and verified BST smooth-number counters -/

private def row (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => m.primeFactors ⊆ s)

private theorem in_row {s : Finset ℕ} {m n : ℕ} :
    m ∈ row s n ↔ (1 ≤ m ∧ m ≤ n) ∧ m.primeFactors ⊆ s := by
  simp [row]

private theorem row_zero (s : Finset ℕ) : row s 0 = ∅ := by
  simp [row]

private theorem row_mono {s : Finset ℕ} {a b : ℕ} (h : a ≤ b) : row s a ⊆ row s b := by
  intro m hm
  rw [in_row] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩

private theorem row_empty {n : ℕ} (hn : 0 < n) : row ∅ n = {1} := by
  ext m
  rw [Finset.mem_singleton, in_row]
  constructor
  · rintro ⟨⟨hp, _⟩, sub⟩
    by_contra hm
    have pr := Nat.minFac_prime hm
    exact Finset.notMem_empty _ (sub (Nat.mem_primeFactors.mpr ⟨pr, Nat.minFac_dvd _, by omega⟩))
  · rintro rfl
    exact ⟨⟨by decide, hn⟩, by simp⟩

private theorem row_insert {p n : ℕ} {s : Finset ℕ} (pp : p.Prime) (fresh : p ∉ s) :
    (row (insert p s) n).card = (row s n).card + (row (insert p s) (n / p)).card := by
  let a := row s n
  let b := row (insert p s) (n / p)
  have image_mem (v : ℕ) (hv : v ∈ b) : v * p ∈ row (insert p s) n := by
    obtain ⟨⟨vp, vl⟩, sup⟩ := in_row.mp hv
    apply in_row.mpr
    refine ⟨⟨Nat.mul_pos vp pp.pos, (Nat.le_div_iff_mul_le pp.pos).mp vl⟩, ?_⟩
    rw [Nat.primeFactors_mul (by omega) pp.ne_zero, pp.primeFactors]
    exact Finset.union_subset sup (by simp)
  have eq : row (insert p s) n = a ∪ b.image (fun v => v * p) := by
    ext m
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨⟨mp, ml⟩, sup⟩ := in_row.mp hm
      by_cases divides : p ∣ m
      · obtain ⟨v, rfl⟩ := divides
        have vp : 0 < v := by by_contra! h; simp_all
        right
        refine ⟨v, in_row.mpr ⟨⟨vp, (Nat.le_div_iff_mul_le pp.pos).mpr
          (by simpa [Nat.mul_comm] using ml)⟩, ?_⟩, Nat.mul_comm _ _⟩
        exact (Nat.primeFactors_mono (by simp) (by omega : p * v ≠ 0)).trans sup
      · left
        refine in_row.mpr ⟨⟨mp, ml⟩, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp (sup hq) with rfl | h
        · exact False.elim (divides (Nat.mem_primeFactors.mp hq).2.1)
        · exact h
    · rintro (h | ⟨v, h, rfl⟩)
      · have hm := in_row.mp h
        exact in_row.mpr ⟨hm.1, hm.2.trans (Finset.subset_insert _ _)⟩
      · exact image_mem _ h
  have dis : Disjoint a (b.image fun v => v * p) := by
    apply Finset.disjoint_left.mpr
    intro m hm hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    have hh := in_row.mp hm
    exact fresh (hh.2 (Nat.mem_primeFactors.mpr ⟨pp, by simp, by omega⟩))
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right pp.pos h

private inductive BST : Type
  | empty : BST
  | node : ℕ → ℕ → BST → BST → BST

private def BST.size : BST → ℕ
  | .empty => 0
  | .node _ lsz _ r => lsz + 1 + r.size

private def BST.toSet : BST → Finset ℕ
  | .empty => ∅
  | .node v _ l r => insert v (l.toSet ∪ r.toSet)

private def BST.wf (lo hi : ℕ) : BST → Bool
  | .empty => true
  | .node v lsz l r =>
    Nat.blt lo v && Nat.blt v hi && (lsz == l.size) && l.wf lo v && r.wf v hi

private def BST.mem : BST → ℕ → Bool
  | .empty, _ => false
  | .node v _ l r, x =>
    if x == v then true
    else if Nat.blt x v then l.mem x
    else r.mem x

private def BST.countLe : BST → ℕ → ℕ
  | .empty, _ => 0
  | .node v lsz l r, x =>
    if Nat.blt x v then l.countLe x
    else lsz + 1 + r.countLe x

private def BST.allOk (f : ℕ → Bool) : BST → Bool
  | .empty => true
  | .node v _ l r => f v && l.allOk f && r.allOk f

private theorem BST.wf_bounds : ∀ {t : BST} {lo hi : ℕ},
    t.wf lo hi = true → ∀ x ∈ t.toSet, lo < x ∧ x < hi
  | .empty, _, _, _, _, hx => by simp [BST.toSet] at hx
  | .node v lsz l r, lo, hi, hwf, x, hx => by
    simp only [BST.wf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨hlov, hvhi⟩, _⟩, hl⟩, hr⟩
    simp only [BST.toSet, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxl | hxr
    · exact ⟨hlov, hvhi⟩
    · have hb := BST.wf_bounds hl x hxl; omega
    · have hb := BST.wf_bounds hr x hxr; omega

private theorem BST.size_eq_card : ∀ {t : BST} {lo hi : ℕ},
    t.wf lo hi = true → t.size = t.toSet.card
  | .empty, _, _, _ => by simp [BST.size, BST.toSet]
  | .node v lsz l r, lo, hi, hwf => by
    simp only [BST.wf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨_, _⟩, hsz⟩, hl⟩, hr⟩
    have hbl := BST.wf_bounds hl
    have hbr := BST.wf_bounds hr
    have hdis : Disjoint l.toSet r.toSet := Finset.disjoint_left.mpr fun x hxl hxr => by
      have := hbl x hxl; have := hbr x hxr; omega
    have hvnot : v ∉ l.toSet ∪ r.toSet := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => by have := hbl v h; omega, fun h => by have := hbr v h; omega⟩
    rw [BST.size, BST.toSet, Finset.card_insert_of_notMem hvnot,
      Finset.card_union_of_disjoint hdis, hsz, BST.size_eq_card hl, BST.size_eq_card hr]
    omega

private theorem BST.mem_iff : ∀ {t : BST} {lo hi : ℕ},
    t.wf lo hi = true → ∀ x, t.mem x = true ↔ x ∈ t.toSet
  | .empty, _, _, _, x => by simp [BST.mem, BST.toSet]
  | .node v lsz l r, lo, hi, hwf, x => by
    simp only [BST.wf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨_, _⟩, _⟩, hl⟩, hr⟩
    have hbl := BST.wf_bounds hl
    have hbr := BST.wf_bounds hr
    simp only [BST.mem, BST.toSet, Finset.mem_insert, Finset.mem_union]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      rw [hbeq, if_neg Bool.false_ne_true]
      by_cases hlt : x < v
      · rw [Nat.blt_eq.mpr hlt, if_pos rfl, BST.mem_iff hl x]
        constructor
        · intro h; exact Or.inr (Or.inl h)
        · rintro (rfl | h | h)
          · exact False.elim (hxv rfl)
          · exact h
          · have := hbr x h; omega
      · have hbf : Nat.blt x v = false :=
          Bool.eq_false_iff.mpr fun ht => hlt (Nat.blt_eq.mp ht)
        rw [hbf, if_neg Bool.false_ne_true, BST.mem_iff hr x]
        constructor
        · intro h; exact Or.inr (Or.inr h)
        · rintro (rfl | h | h)
          · exact False.elim (hxv rfl)
          · have := hbl x h; omega
          · exact h

private theorem BST.countLe_eq_card : ∀ {t : BST} {lo hi : ℕ},
    t.wf lo hi = true → ∀ x, t.countLe x = (t.toSet.filter (· ≤ x)).card
  | .empty, _, _, _, x => by simp [BST.countLe, BST.toSet]
  | .node v lsz l r, lo, hi, hwf, x => by
    simp only [BST.wf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨_, _⟩, hsz⟩, hl⟩, hr⟩
    have hbl := BST.wf_bounds hl
    have hbr := BST.wf_bounds hr
    rw [BST.countLe]
    by_cases hlt : x < v
    · rw [Nat.blt_eq.mpr hlt, if_pos rfl, BST.countLe_eq_card hl x]
      congr 1; ext y
      simp only [BST.toSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hyl, hyx⟩; exact ⟨Or.inr (Or.inl hyl), hyx⟩
      · rintro ⟨rfl | hyl | hyr, hyx⟩
        · omega
        · exact ⟨hyl, hyx⟩
        · have := hbr y hyr; omega
    · have hbf : Nat.blt x v = false :=
        Bool.eq_false_iff.mpr fun ht => hlt (Nat.blt_eq.mp ht)
      rw [hbf, if_neg Bool.false_ne_true, hsz, BST.size_eq_card hl, BST.countLe_eq_card hr x]
      have hset : (BST.node v l.toSet.card l r).toSet.filter (· ≤ x) =
          insert v (l.toSet ∪ r.toSet.filter (· ≤ x)) := by
        ext y
        simp only [BST.toSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hyl | hyr, hyx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hyl)
          · exact Or.inr (Or.inr ⟨hyr, hyx⟩)
        · rintro (rfl | hyl | ⟨hyr, hyx⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr (Or.inl hyl), by have := hbl y hyl; omega⟩
          · exact ⟨Or.inr (Or.inr hyr), hyx⟩
      have hdis : Disjoint l.toSet (r.toSet.filter (· ≤ x)) :=
        Finset.disjoint_left.mpr fun y hyl hyr => by
          have := hbl y hyl; have := hbr y (Finset.mem_filter.mp hyr).1; omega
      have hvnot : v ∉ l.toSet ∪ r.toSet.filter (· ≤ x) := by
        simp only [Finset.mem_union, Finset.mem_filter, not_or]
        exact ⟨fun h => by have := hbl v h; omega, fun h => by have := hbr v h.1; omega⟩
      rw [hset, Finset.card_insert_of_notMem hvnot, Finset.card_union_of_disjoint hdis]
      omega

private theorem BST.allOk_iff {f : ℕ → Bool} : ∀ {t : BST},
    t.allOk f = true ↔ ∀ x ∈ t.toSet, f x = true
  | .empty => by simp [BST.allOk, BST.toSet]
  | .node v _ l r => by
    simp only [BST.allOk, BST.toSet, Bool.and_eq_true, Finset.mem_insert, Finset.mem_union,
      BST.allOk_iff]
    constructor
    · rintro ⟨⟨hv, hl⟩, hr⟩ x (rfl | h | h)
      · exact hv
      · exact hl x h
      · exact hr x h
    · intro h
      exact ⟨⟨h v (Or.inl rfl), fun x hx => h x (Or.inr (Or.inl hx))⟩,
        fun x hx => h x (Or.inr (Or.inr hx))⟩

private def checkSmoothBST (ps : List ℕ) (M : ℕ) (t : BST) : Bool :=
  t.wf 0 (M + 1) && t.mem 1 &&
  t.allOk (fun v => (v == 1) || ps.any (fun p => (v % p == 0) && t.mem (v / p))) &&
  t.allOk (fun v => ps.all (fun p => Nat.blt M (p * v) || t.mem (p * v)))

private theorem checkSmoothBST_sound {ps : List ℕ} {M : ℕ} {t : BST}
    (hpr : ∀ p ∈ ps, p.Prime) (h : checkSmoothBST ps M t = true) :
    ∀ k ≤ M, t.countLe k = (row ps.toFinset k).card := by
  simp only [checkSmoothBST, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hwf, hmem1⟩, hback⟩, hfwd⟩
  have hmem := BST.mem_iff hwf
  have hb := BST.wf_bounds hwf
  have hback' := BST.allOk_iff.mp hback
  have hfwd' := BST.allOk_iff.mp hfwd
  have heq : t.toSet = row ps.toFinset M := by
    ext m
    rw [in_row]
    constructor
    · intro hm
      have hmb := hb m hm
      have hsub : m.primeFactors ⊆ ps.toFinset := by
        induction m using Nat.strong_induction_on with
        | h m ih =>
          have hbf := hback' m hm
          simp only [Bool.or_eq_true, beq_iff_eq] at hbf
          rcases hbf with rfl | hany
          · simp
          · obtain ⟨p, hpps, hpe⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, beq_iff_eq] at hpe
            have pp : p.Prime := hpr p hpps
            have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hpe.1
            have hpmem : m / p ∈ t.toSet := (hmem _).mp hpe.2
            have hlt : m / p < m := Nat.div_lt_self (by omega) pp.one_lt
            have hsub' := ih (m / p) hlt hpmem (hb (m / p) hpmem)
            have hmeq : p * (m / p) = m := Nat.mul_div_cancel' hdvd
            rw [← hmeq, Nat.primeFactors_mul pp.ne_zero (by have := (hb (m / p) hpmem).1; omega),
              pp.primeFactors]
            exact Finset.union_subset (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hpps))
              hsub'
      exact ⟨⟨by omega, by omega⟩, hsub⟩
    · rintro ⟨⟨hm1, hml⟩, hsub⟩
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases h1 : m = 1
        · subst h1; exact (hmem 1).mp hmem1
        · have pp : m.minFac.Prime := Nat.minFac_prime h1
          have hpm : m.minFac ∣ m := Nat.minFac_dvd m
          have hpps : m.minFac ∈ ps :=
            List.mem_toFinset.mp (hsub (Nat.mem_primeFactors.mpr ⟨pp, hpm, by omega⟩))
          have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) pp.one_lt
          have hqpos : 1 ≤ m / m.minFac := by
            have := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) pp.pos; omega
          have hqsub : (m / m.minFac).primeFactors ⊆ ps.toFinset :=
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) (by omega)).trans hsub
          have hqmem : m / m.minFac ∈ t.toSet := ih (m / m.minFac) hlt hqsub hqpos (by omega)
          have hstep := List.all_eq_true.mp (hfwd' (m / m.minFac) hqmem) m.minFac hpps
          simp only [Bool.or_eq_true, Nat.blt_eq] at hstep
          have hmeq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpm
          rcases hstep with hgt | htin
          · rw [hmeq] at hgt; omega
          · rw [hmeq] at htin; exact (hmem m).mp htin
  intro k hk
  rw [BST.countLe_eq_card hwf k, heq]
  congr 1; ext m
  simp only [in_row, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hm1, _⟩, hs⟩, hmk⟩; exact ⟨⟨hm1, hmk⟩, hs⟩
  · rintro ⟨⟨hm1, hmk⟩, hs⟩; exact ⟨⟨⟨hm1, hmk.trans hk⟩, hs⟩, hmk⟩

private def bst23 : BST := BST.node 118098 103 (BST.node 2916 51 (BST.node 216 25 (BST.node 32 12 (BST.node 9 6 (BST.node 4 3 (BST.node 2 1 (BST.node 1 0 (BST.empty) (BST.empty)) (BST.node 3 0 (BST.empty) (BST.empty))) (BST.node 8 1 (BST.node 6 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 18 2 (BST.node 16 1 (BST.node 12 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 27 1 (BST.node 24 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 96 6 (BST.node 64 3 (BST.node 48 1 (BST.node 36 0 (BST.empty) (BST.empty)) (BST.node 54 0 (BST.empty) (BST.empty))) (BST.node 81 1 (BST.node 72 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 144 2 (BST.node 128 1 (BST.node 108 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 192 1 (BST.node 162 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 864 12 (BST.node 486 6 (BST.node 324 3 (BST.node 256 1 (BST.node 243 0 (BST.empty) (BST.empty)) (BST.node 288 0 (BST.empty) (BST.empty))) (BST.node 432 1 (BST.node 384 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 648 2 (BST.node 576 1 (BST.node 512 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 768 1 (BST.node 729 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 1728 6 (BST.node 1296 3 (BST.node 1024 1 (BST.node 972 0 (BST.empty) (BST.empty)) (BST.node 1152 0 (BST.empty) (BST.empty))) (BST.node 1536 1 (BST.node 1458 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 2187 2 (BST.node 2048 1 (BST.node 1944 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 2592 1 (BST.node 2304 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 20736 25 (BST.node 8192 12 (BST.node 5184 6 (BST.node 4096 3 (BST.node 3456 1 (BST.node 3072 0 (BST.empty) (BST.empty)) (BST.node 3888 0 (BST.empty) (BST.empty))) (BST.node 4608 1 (BST.node 4374 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 6561 2 (BST.node 6144 1 (BST.node 5832 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 7776 1 (BST.node 6912 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 13824 6 (BST.node 11664 3 (BST.node 9216 1 (BST.node 8748 0 (BST.empty) (BST.empty)) (BST.node 10368 0 (BST.empty) (BST.empty))) (BST.node 13122 1 (BST.node 12288 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 17496 2 (BST.node 16384 1 (BST.node 15552 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 19683 1 (BST.node 18432 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 52488 12 (BST.node 34992 6 (BST.node 27648 3 (BST.node 24576 1 (BST.node 23328 0 (BST.empty) (BST.empty)) (BST.node 26244 0 (BST.empty) (BST.empty))) (BST.node 32768 1 (BST.node 31104 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 41472 2 (BST.node 39366 1 (BST.node 36864 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 49152 1 (BST.node 46656 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 78732 6 (BST.node 65536 3 (BST.node 59049 1 (BST.node 55296 0 (BST.empty) (BST.empty)) (BST.node 62208 0 (BST.empty) (BST.empty))) (BST.node 73728 1 (BST.node 69984 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 98304 2 (BST.node 93312 1 (BST.node 82944 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 110592 1 (BST.node 104976 0 (BST.empty) (BST.empty)) (BST.empty))))))) (BST.node 1990656 51 (BST.node 524288 25 (BST.node 248832 12 (BST.node 177147 6 (BST.node 147456 3 (BST.node 131072 1 (BST.node 124416 0 (BST.empty) (BST.empty)) (BST.node 139968 0 (BST.empty) (BST.empty))) (BST.node 165888 1 (BST.node 157464 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 209952 2 (BST.node 196608 1 (BST.node 186624 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 236196 1 (BST.node 221184 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 373248 6 (BST.node 314928 3 (BST.node 279936 1 (BST.node 262144 0 (BST.empty) (BST.empty)) (BST.node 294912 0 (BST.empty) (BST.empty))) (BST.node 354294 1 (BST.node 331776 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 442368 2 (BST.node 419904 1 (BST.node 393216 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 497664 1 (BST.node 472392 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 1048576 12 (BST.node 746496 6 (BST.node 629856 3 (BST.node 559872 1 (BST.node 531441 0 (BST.empty) (BST.empty)) (BST.node 589824 0 (BST.empty) (BST.empty))) (BST.node 708588 1 (BST.node 663552 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 884736 2 (BST.node 839808 1 (BST.node 786432 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 995328 1 (BST.node 944784 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 1492992 6 (BST.node 1259712 3 (BST.node 1119744 1 (BST.node 1062882 0 (BST.empty) (BST.empty)) (BST.node 1179648 0 (BST.empty) (BST.empty))) (BST.node 1417176 1 (BST.node 1327104 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1679616 2 (BST.node 1594323 1 (BST.node 1572864 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 1889568 1 (BST.node 1769472 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 6718464 25 (BST.node 3779136 12 (BST.node 2834352 6 (BST.node 2359296 3 (BST.node 2125764 1 (BST.node 2097152 0 (BST.empty) (BST.empty)) (BST.node 2239488 0 (BST.empty) (BST.empty))) (BST.node 2654208 1 (BST.node 2519424 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 3188646 2 (BST.node 3145728 1 (BST.node 2985984 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 3538944 1 (BST.node 3359232 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 5038848 6 (BST.node 4478976 3 (BST.node 4194304 1 (BST.node 3981312 0 (BST.empty) (BST.empty)) (BST.node 4251528 0 (BST.empty) (BST.empty))) (BST.node 4782969 1 (BST.node 4718592 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 5971968 2 (BST.node 5668704 1 (BST.node 5308416 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 6377292 1 (BST.node 6291456 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 12582912 12 (BST.node 9437184 6 (BST.node 8388608 3 (BST.node 7558272 1 (BST.node 7077888 0 (BST.empty) (BST.empty)) (BST.node 7962624 0 (BST.empty) (BST.empty))) (BST.node 8957952 1 (BST.node 8503056 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 10616832 2 (BST.node 10077696 1 (BST.node 9565938 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 11943936 1 (BST.node 11337408 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 15925248 5 (BST.node 14155776 2 (BST.node 13436928 1 (BST.node 12754584 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 15116544 1 (BST.node 14348907 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 17915904 2 (BST.node 17006112 1 (BST.node 16777216 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 19131876 1 (BST.node 18874368 0 (BST.empty) (BST.empty)) (BST.empty)))))))

private def bst235 : BST := BST.node 450000 430 (BST.node 21600 215 (BST.node 2000 107 (BST.node 288 53 (BST.node 64 26 (BST.node 20 13 (BST.node 8 6 (BST.node 4 3 (BST.node 2 1 (BST.node 1 0 (BST.empty) (BST.empty)) (BST.node 3 0 (BST.empty) (BST.empty))) (BST.node 6 1 (BST.node 5 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 15 3 (BST.node 10 1 (BST.node 9 0 (BST.empty) (BST.empty)) (BST.node 12 0 (BST.empty) (BST.empty))) (BST.node 18 1 (BST.node 16 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 40 6 (BST.node 30 3 (BST.node 25 1 (BST.node 24 0 (BST.empty) (BST.empty)) (BST.node 27 0 (BST.empty) (BST.empty))) (BST.node 36 1 (BST.node 32 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 50 2 (BST.node 48 1 (BST.node 45 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 60 1 (BST.node 54 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 150 13 (BST.node 100 6 (BST.node 81 3 (BST.node 75 1 (BST.node 72 0 (BST.empty) (BST.empty)) (BST.node 80 0 (BST.empty) (BST.empty))) (BST.node 96 1 (BST.node 90 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 128 3 (BST.node 120 1 (BST.node 108 0 (BST.empty) (BST.empty)) (BST.node 125 0 (BST.empty) (BST.empty))) (BST.node 144 1 (BST.node 135 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 225 6 (BST.node 192 3 (BST.node 162 1 (BST.node 160 0 (BST.empty) (BST.empty)) (BST.node 180 0 (BST.empty) (BST.empty))) (BST.node 216 1 (BST.node 200 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 250 2 (BST.node 243 1 (BST.node 240 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 270 1 (BST.node 256 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 810 26 (BST.node 512 13 (BST.node 400 6 (BST.node 360 3 (BST.node 320 1 (BST.node 300 0 (BST.empty) (BST.empty)) (BST.node 324 0 (BST.empty) (BST.empty))) (BST.node 384 1 (BST.node 375 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 480 3 (BST.node 432 1 (BST.node 405 0 (BST.empty) (BST.empty)) (BST.node 450 0 (BST.empty) (BST.empty))) (BST.node 500 1 (BST.node 486 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 675 6 (BST.node 625 3 (BST.node 576 1 (BST.node 540 0 (BST.empty) (BST.empty)) (BST.node 600 0 (BST.empty) (BST.empty))) (BST.node 648 1 (BST.node 640 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 750 2 (BST.node 729 1 (BST.node 720 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 800 1 (BST.node 768 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 1296 13 (BST.node 1080 6 (BST.node 972 3 (BST.node 900 1 (BST.node 864 0 (BST.empty) (BST.empty)) (BST.node 960 0 (BST.empty) (BST.empty))) (BST.node 1024 1 (BST.node 1000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1215 3 (BST.node 1152 1 (BST.node 1125 0 (BST.empty) (BST.empty)) (BST.node 1200 0 (BST.empty) (BST.empty))) (BST.node 1280 1 (BST.node 1250 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 1620 6 (BST.node 1500 3 (BST.node 1440 1 (BST.node 1350 0 (BST.empty) (BST.empty)) (BST.node 1458 0 (BST.empty) (BST.empty))) (BST.node 1600 1 (BST.node 1536 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1875 2 (BST.node 1800 1 (BST.node 1728 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 1944 1 (BST.node 1920 0 (BST.empty) (BST.empty)) (BST.empty))))))) (BST.node 7500 53 (BST.node 4000 26 (BST.node 2916 13 (BST.node 2400 6 (BST.node 2187 3 (BST.node 2048 1 (BST.node 2025 0 (BST.empty) (BST.empty)) (BST.node 2160 0 (BST.empty) (BST.empty))) (BST.node 2304 1 (BST.node 2250 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 2592 3 (BST.node 2500 1 (BST.node 2430 0 (BST.empty) (BST.empty)) (BST.node 2560 0 (BST.empty) (BST.empty))) (BST.node 2880 1 (BST.node 2700 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 3456 6 (BST.node 3200 3 (BST.node 3072 1 (BST.node 3000 0 (BST.empty) (BST.empty)) (BST.node 3125 0 (BST.empty) (BST.empty))) (BST.node 3375 1 (BST.node 3240 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 3750 2 (BST.node 3645 1 (BST.node 3600 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 3888 1 (BST.node 3840 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 5760 13 (BST.node 4800 6 (BST.node 4374 3 (BST.node 4096 1 (BST.node 4050 0 (BST.empty) (BST.empty)) (BST.node 4320 0 (BST.empty) (BST.empty))) (BST.node 4608 1 (BST.node 4500 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 5184 3 (BST.node 5000 1 (BST.node 4860 0 (BST.empty) (BST.empty)) (BST.node 5120 0 (BST.empty) (BST.empty))) (BST.node 5625 1 (BST.node 5400 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 6480 6 (BST.node 6144 3 (BST.node 6000 1 (BST.node 5832 0 (BST.empty) (BST.empty)) (BST.node 6075 0 (BST.empty) (BST.empty))) (BST.node 6400 1 (BST.node 6250 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 6912 2 (BST.node 6750 1 (BST.node 6561 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 7290 1 (BST.node 7200 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 12960 26 (BST.node 10125 13 (BST.node 8748 6 (BST.node 8100 3 (BST.node 7776 1 (BST.node 7680 0 (BST.empty) (BST.empty)) (BST.node 8000 0 (BST.empty) (BST.empty))) (BST.node 8640 1 (BST.node 8192 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 9600 3 (BST.node 9216 1 (BST.node 9000 0 (BST.empty) (BST.empty)) (BST.node 9375 0 (BST.empty) (BST.empty))) (BST.node 10000 1 (BST.node 9720 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 11664 6 (BST.node 10935 3 (BST.node 10368 1 (BST.node 10240 0 (BST.empty) (BST.empty)) (BST.node 10800 0 (BST.empty) (BST.empty))) (BST.node 11520 1 (BST.node 11250 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 12288 2 (BST.node 12150 1 (BST.node 12000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 12800 1 (BST.node 12500 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 17280 13 (BST.node 15360 6 (BST.node 14400 3 (BST.node 13500 1 (BST.node 13122 0 (BST.empty) (BST.empty)) (BST.node 13824 0 (BST.empty) (BST.empty))) (BST.node 15000 1 (BST.node 14580 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 16200 3 (BST.node 15625 1 (BST.node 15552 0 (BST.empty) (BST.empty)) (BST.node 16000 0 (BST.empty) (BST.empty))) (BST.node 16875 1 (BST.node 16384 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 19440 6 (BST.node 18432 3 (BST.node 18000 1 (BST.node 17496 0 (BST.empty) (BST.empty)) (BST.node 18225 0 (BST.empty) (BST.empty))) (BST.node 19200 1 (BST.node 18750 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 20250 2 (BST.node 20000 1 (BST.node 19683 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 20736 1 (BST.node 20480 0 (BST.empty) (BST.empty)) (BST.empty)))))))) (BST.node 118098 107 (BST.node 54000 53 (BST.node 34560 26 (BST.node 28125 13 (BST.node 24576 6 (BST.node 23328 3 (BST.node 22500 1 (BST.node 21870 0 (BST.empty) (BST.empty)) (BST.node 23040 0 (BST.empty) (BST.empty))) (BST.node 24300 1 (BST.node 24000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 26244 3 (BST.node 25600 1 (BST.node 25000 0 (BST.empty) (BST.empty)) (BST.node 25920 0 (BST.empty) (BST.empty))) (BST.node 27648 1 (BST.node 27000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 31250 6 (BST.node 30375 3 (BST.node 29160 1 (BST.node 28800 0 (BST.empty) (BST.empty)) (BST.node 30000 0 (BST.empty) (BST.empty))) (BST.node 31104 1 (BST.node 30720 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 32768 2 (BST.node 32400 1 (BST.node 32000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 33750 1 (BST.node 32805 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 43740 13 (BST.node 38880 6 (BST.node 36864 3 (BST.node 36000 1 (BST.node 34992 0 (BST.empty) (BST.empty)) (BST.node 36450 0 (BST.empty) (BST.empty))) (BST.node 38400 1 (BST.node 37500 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 40960 3 (BST.node 40000 1 (BST.node 39366 0 (BST.empty) (BST.empty)) (BST.node 40500 0 (BST.empty) (BST.empty))) (BST.node 43200 1 (BST.node 41472 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 49152 6 (BST.node 46875 3 (BST.node 46080 1 (BST.node 45000 0 (BST.empty) (BST.empty)) (BST.node 46656 0 (BST.empty) (BST.empty))) (BST.node 48600 1 (BST.node 48000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 51200 2 (BST.node 50625 1 (BST.node 50000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 52488 1 (BST.node 51840 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 80000 26 (BST.node 65536 13 (BST.node 60000 6 (BST.node 57600 3 (BST.node 55296 1 (BST.node 54675 0 (BST.empty) (BST.empty)) (BST.node 56250 0 (BST.empty) (BST.empty))) (BST.node 59049 1 (BST.node 58320 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 62500 3 (BST.node 61440 1 (BST.node 60750 0 (BST.empty) (BST.empty)) (BST.node 62208 0 (BST.empty) (BST.empty))) (BST.node 64800 1 (BST.node 64000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 73728 6 (BST.node 69984 3 (BST.node 67500 1 (BST.node 65610 0 (BST.empty) (BST.empty)) (BST.node 69120 0 (BST.empty) (BST.empty))) (BST.node 72900 1 (BST.node 72000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 77760 2 (BST.node 76800 1 (BST.node 75000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 78732 1 (BST.node 78125 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 98304 13 (BST.node 90000 6 (BST.node 84375 3 (BST.node 81920 1 (BST.node 81000 0 (BST.empty) (BST.empty)) (BST.node 82944 0 (BST.empty) (BST.empty))) (BST.node 87480 1 (BST.node 86400 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 93750 3 (BST.node 92160 1 (BST.node 91125 0 (BST.empty) (BST.empty)) (BST.node 93312 0 (BST.empty) (BST.empty))) (BST.node 97200 1 (BST.node 96000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 108000 6 (BST.node 102400 3 (BST.node 100000 1 (BST.node 98415 0 (BST.empty) (BST.empty)) (BST.node 101250 0 (BST.empty) (BST.empty))) (BST.node 104976 1 (BST.node 103680 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 112500 2 (BST.node 110592 1 (BST.node 109350 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 116640 1 (BST.node 115200 0 (BST.empty) (BST.empty)) (BST.empty))))))) (BST.node 240000 53 (BST.node 165888 26 (BST.node 144000 13 (BST.node 129600 6 (BST.node 124416 3 (BST.node 121500 1 (BST.node 120000 0 (BST.empty) (BST.empty)) (BST.node 122880 0 (BST.empty) (BST.empty))) (BST.node 128000 1 (BST.node 125000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 138240 3 (BST.node 131220 1 (BST.node 131072 0 (BST.empty) (BST.empty)) (BST.node 135000 0 (BST.empty) (BST.empty))) (BST.node 140625 1 (BST.node 139968 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 156250 6 (BST.node 151875 3 (BST.node 147456 1 (BST.node 145800 0 (BST.empty) (BST.empty)) (BST.node 150000 0 (BST.empty) (BST.empty))) (BST.node 155520 1 (BST.node 153600 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 162000 2 (BST.node 160000 1 (BST.node 157464 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 164025 1 (BST.node 163840 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 200000 13 (BST.node 184320 6 (BST.node 177147 3 (BST.node 172800 1 (BST.node 168750 0 (BST.empty) (BST.empty)) (BST.node 174960 0 (BST.empty) (BST.empty))) (BST.node 182250 1 (BST.node 180000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 194400 3 (BST.node 187500 1 (BST.node 186624 0 (BST.empty) (BST.empty)) (BST.node 192000 0 (BST.empty) (BST.empty))) (BST.node 196830 1 (BST.node 196608 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 221184 6 (BST.node 209952 3 (BST.node 204800 1 (BST.node 202500 0 (BST.empty) (BST.empty)) (BST.node 207360 0 (BST.empty) (BST.empty))) (BST.node 218700 1 (BST.node 216000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 233280 2 (BST.node 230400 1 (BST.node 225000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 236196 1 (BST.node 234375 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 327680 26 (BST.node 281250 13 (BST.node 259200 6 (BST.node 250000 3 (BST.node 245760 1 (BST.node 243000 0 (BST.empty) (BST.empty)) (BST.node 248832 0 (BST.empty) (BST.empty))) (BST.node 256000 1 (BST.node 253125 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 273375 3 (BST.node 262440 1 (BST.node 262144 0 (BST.empty) (BST.empty)) (BST.node 270000 0 (BST.empty) (BST.empty))) (BST.node 279936 1 (BST.node 276480 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 307200 6 (BST.node 295245 3 (BST.node 291600 1 (BST.node 288000 0 (BST.empty) (BST.empty)) (BST.node 294912 0 (BST.empty) (BST.empty))) (BST.node 303750 1 (BST.node 300000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 314928 2 (BST.node 312500 1 (BST.node 311040 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 324000 1 (BST.node 320000 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 388800 12 (BST.node 360000 6 (BST.node 345600 3 (BST.node 331776 1 (BST.node 328050 0 (BST.empty) (BST.empty)) (BST.node 337500 0 (BST.empty) (BST.empty))) (BST.node 354294 1 (BST.node 349920 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 373248 2 (BST.node 368640 1 (BST.node 364500 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 384000 1 (BST.node 375000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 414720 6 (BST.node 400000 3 (BST.node 393216 1 (BST.node 390625 0 (BST.empty) (BST.empty)) (BST.node 393660 0 (BST.empty) (BST.empty))) (BST.node 409600 1 (BST.node 405000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 432000 2 (BST.node 421875 1 (BST.node 419904 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 442368 1 (BST.node 437400 0 (BST.empty) (BST.empty)) (BST.empty))))))))) (BST.node 3779136 215 (BST.node 1399680 107 (BST.node 800000 53 (BST.node 600000 26 (BST.node 518400 13 (BST.node 486000 6 (BST.node 468750 3 (BST.node 460800 1 (BST.node 455625 0 (BST.empty) (BST.empty)) (BST.node 466560 0 (BST.empty) (BST.empty))) (BST.node 480000 1 (BST.node 472392 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 500000 3 (BST.node 492075 1 (BST.node 491520 0 (BST.empty) (BST.empty)) (BST.node 497664 0 (BST.empty) (BST.empty))) (BST.node 512000 1 (BST.node 506250 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 559872 6 (BST.node 540000 3 (BST.node 524880 1 (BST.node 524288 0 (BST.empty) (BST.empty)) (BST.node 531441 0 (BST.empty) (BST.empty))) (BST.node 552960 1 (BST.node 546750 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 583200 2 (BST.node 576000 1 (BST.node 562500 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 590490 1 (BST.node 589824 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 703125 13 (BST.node 648000 6 (BST.node 625000 3 (BST.node 614400 1 (BST.node 607500 0 (BST.empty) (BST.empty)) (BST.node 622080 0 (BST.empty) (BST.empty))) (BST.node 640000 1 (BST.node 629856 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 675000 3 (BST.node 656100 1 (BST.node 655360 0 (BST.empty) (BST.empty)) (BST.node 663552 0 (BST.empty) (BST.empty))) (BST.node 699840 1 (BST.node 691200 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 759375 6 (BST.node 737280 3 (BST.node 720000 1 (BST.node 708588 0 (BST.empty) (BST.empty)) (BST.node 729000 0 (BST.empty) (BST.empty))) (BST.node 750000 1 (BST.node 746496 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 781250 2 (BST.node 777600 1 (BST.node 768000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 787320 1 (BST.node 786432 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 1049760 26 (BST.node 933120 13 (BST.node 864000 6 (BST.node 829440 3 (BST.node 819200 1 (BST.node 810000 0 (BST.empty) (BST.empty)) (BST.node 820125 0 (BST.empty) (BST.empty))) (BST.node 843750 1 (BST.node 839808 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 900000 3 (BST.node 884736 1 (BST.node 874800 0 (BST.empty) (BST.empty)) (BST.node 885735 0 (BST.empty) (BST.empty))) (BST.node 921600 1 (BST.node 911250 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 995328 6 (BST.node 972000 3 (BST.node 944784 1 (BST.node 937500 0 (BST.empty) (BST.empty)) (BST.node 960000 0 (BST.empty) (BST.empty))) (BST.node 984150 1 (BST.node 983040 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1024000 2 (BST.node 1012500 1 (BST.node 1000000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 1048576 1 (BST.node 1036800 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 1228800 13 (BST.node 1152000 6 (BST.node 1105920 3 (BST.node 1080000 1 (BST.node 1062882 0 (BST.empty) (BST.empty)) (BST.node 1093500 0 (BST.empty) (BST.empty))) (BST.node 1125000 1 (BST.node 1119744 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1180980 3 (BST.node 1171875 1 (BST.node 1166400 0 (BST.empty) (BST.empty)) (BST.node 1179648 0 (BST.empty) (BST.empty))) (BST.node 1215000 1 (BST.node 1200000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 1310720 6 (BST.node 1265625 3 (BST.node 1250000 1 (BST.node 1244160 0 (BST.empty) (BST.empty)) (BST.node 1259712 0 (BST.empty) (BST.empty))) (BST.node 1296000 1 (BST.node 1280000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1350000 2 (BST.node 1327104 1 (BST.node 1312200 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 1382400 1 (BST.node 1366875 0 (BST.empty) (BST.empty)) (BST.empty))))))) (BST.node 2332800 53 (BST.node 1800000 26 (BST.node 1574640 13 (BST.node 1492992 6 (BST.node 1458000 3 (BST.node 1417176 1 (BST.node 1406250 0 (BST.empty) (BST.empty)) (BST.node 1440000 0 (BST.empty) (BST.empty))) (BST.node 1476225 1 (BST.node 1474560 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1555200 3 (BST.node 1518750 1 (BST.node 1500000 0 (BST.empty) (BST.empty)) (BST.node 1536000 0 (BST.empty) (BST.empty))) (BST.node 1572864 1 (BST.node 1562500 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 1679616 6 (BST.node 1638400 3 (BST.node 1600000 1 (BST.node 1594323 0 (BST.empty) (BST.empty)) (BST.node 1620000 0 (BST.empty) (BST.empty))) (BST.node 1658880 1 (BST.node 1640250 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1749600 2 (BST.node 1728000 1 (BST.node 1687500 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 1771470 1 (BST.node 1769472 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 2048000 13 (BST.node 1944000 6 (BST.node 1875000 3 (BST.node 1843200 1 (BST.node 1822500 0 (BST.empty) (BST.empty)) (BST.node 1866240 0 (BST.empty) (BST.empty))) (BST.node 1920000 1 (BST.node 1889568 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 1990656 3 (BST.node 1966080 1 (BST.node 1953125 0 (BST.empty) (BST.empty)) (BST.node 1968300 0 (BST.empty) (BST.empty))) (BST.node 2025000 1 (BST.node 2000000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 2187000 6 (BST.node 2109375 3 (BST.node 2097152 1 (BST.node 2073600 0 (BST.empty) (BST.empty)) (BST.node 2099520 0 (BST.empty) (BST.empty))) (BST.node 2160000 1 (BST.node 2125764 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 2250000 2 (BST.node 2239488 1 (BST.node 2211840 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 2304000 1 (BST.node 2278125 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 2952450 26 (BST.node 2621440 13 (BST.node 2460375 6 (BST.node 2400000 3 (BST.node 2359296 1 (BST.node 2343750 0 (BST.empty) (BST.empty)) (BST.node 2361960 0 (BST.empty) (BST.empty))) (BST.node 2457600 1 (BST.node 2430000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 2531250 3 (BST.node 2500000 1 (BST.node 2488320 0 (BST.empty) (BST.empty)) (BST.node 2519424 0 (BST.empty) (BST.empty))) (BST.node 2592000 1 (BST.node 2560000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 2799360 6 (BST.node 2700000 3 (BST.node 2654208 1 (BST.node 2624400 0 (BST.empty) (BST.empty)) (BST.node 2657205 0 (BST.empty) (BST.empty))) (BST.node 2764800 1 (BST.node 2733750 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 2880000 2 (BST.node 2834352 1 (BST.node 2812500 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 2949120 1 (BST.node 2916000 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 3317760 13 (BST.node 3145728 6 (BST.node 3072000 3 (BST.node 3000000 1 (BST.node 2985984 0 (BST.empty) (BST.empty)) (BST.node 3037500 0 (BST.empty) (BST.empty))) (BST.node 3125000 1 (BST.node 3110400 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 3240000 3 (BST.node 3188646 1 (BST.node 3149280 0 (BST.empty) (BST.empty)) (BST.node 3200000 0 (BST.empty) (BST.empty))) (BST.node 3280500 1 (BST.node 3276800 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 3542940 6 (BST.node 3499200 3 (BST.node 3375000 1 (BST.node 3359232 0 (BST.empty) (BST.empty)) (BST.node 3456000 0 (BST.empty) (BST.empty))) (BST.node 3538944 1 (BST.node 3515625 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 3686400 2 (BST.node 3645000 1 (BST.node 3600000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 3750000 1 (BST.node 3732480 0 (BST.empty) (BST.empty)) (BST.empty)))))))) (BST.node 9112500 107 (BST.node 5904900 53 (BST.node 4718592 26 (BST.node 4199040 13 (BST.node 3981312 6 (BST.node 3906250 3 (BST.node 3840000 1 (BST.node 3796875 0 (BST.empty) (BST.empty)) (BST.node 3888000 0 (BST.empty) (BST.empty))) (BST.node 3936600 1 (BST.node 3932160 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 4100625 3 (BST.node 4050000 1 (BST.node 4000000 0 (BST.empty) (BST.empty)) (BST.node 4096000 0 (BST.empty) (BST.empty))) (BST.node 4194304 1 (BST.node 4147200 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 4478976 6 (BST.node 4374000 3 (BST.node 4251528 1 (BST.node 4218750 0 (BST.empty) (BST.empty)) (BST.node 4320000 0 (BST.empty) (BST.empty))) (BST.node 4428675 1 (BST.node 4423680 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 4608000 2 (BST.node 4556250 1 (BST.node 4500000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 4687500 1 (BST.node 4665600 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 5248800 13 (BST.node 4976640 6 (BST.node 4860000 3 (BST.node 4782969 1 (BST.node 4723920 0 (BST.empty) (BST.empty)) (BST.node 4800000 0 (BST.empty) (BST.empty))) (BST.node 4920750 1 (BST.node 4915200 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 5120000 3 (BST.node 5038848 1 (BST.node 5000000 0 (BST.empty) (BST.empty)) (BST.node 5062500 0 (BST.empty) (BST.empty))) (BST.node 5242880 1 (BST.node 5184000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 5625000 6 (BST.node 5467500 3 (BST.node 5314410 1 (BST.node 5308416 0 (BST.empty) (BST.empty)) (BST.node 5400000 0 (BST.empty) (BST.empty))) (BST.node 5598720 1 (BST.node 5529600 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 5832000 2 (BST.node 5760000 1 (BST.node 5668704 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 5898240 1 (BST.node 5859375 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 7381125 26 (BST.node 6561000 13 (BST.node 6291456 6 (BST.node 6144000 3 (BST.node 6000000 1 (BST.node 5971968 0 (BST.empty) (BST.empty)) (BST.node 6075000 0 (BST.empty) (BST.empty))) (BST.node 6250000 1 (BST.node 6220800 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 6400000 3 (BST.node 6328125 1 (BST.node 6298560 0 (BST.empty) (BST.empty)) (BST.node 6377292 0 (BST.empty) (BST.empty))) (BST.node 6553600 1 (BST.node 6480000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 7031250 6 (BST.node 6834375 3 (BST.node 6718464 1 (BST.node 6635520 0 (BST.empty) (BST.empty)) (BST.node 6750000 0 (BST.empty) (BST.empty))) (BST.node 6998400 1 (BST.node 6912000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 7200000 2 (BST.node 7085880 1 (BST.node 7077888 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 7372800 1 (BST.node 7290000 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 8192000 13 (BST.node 7812500 6 (BST.node 7593750 3 (BST.node 7500000 1 (BST.node 7464960 0 (BST.empty) (BST.empty)) (BST.node 7558272 0 (BST.empty) (BST.empty))) (BST.node 7776000 1 (BST.node 7680000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 7971615 3 (BST.node 7873200 1 (BST.node 7864320 0 (BST.empty) (BST.empty)) (BST.node 7962624 0 (BST.empty) (BST.empty))) (BST.node 8100000 1 (BST.node 8000000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 8640000 6 (BST.node 8398080 3 (BST.node 8294400 1 (BST.node 8201250 0 (BST.empty) (BST.empty)) (BST.node 8388608 0 (BST.empty) (BST.empty))) (BST.node 8503056 1 (BST.node 8437500 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 8857350 2 (BST.node 8847360 1 (BST.node 8748000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 9000000 1 (BST.node 8957952 0 (BST.empty) (BST.empty)) (BST.empty))))))) (BST.node 13668750 53 (BST.node 11250000 26 (BST.node 10077696 13 (BST.node 9600000 6 (BST.node 9437184 3 (BST.node 9331200 1 (BST.node 9216000 0 (BST.empty) (BST.empty)) (BST.node 9375000 0 (BST.empty) (BST.empty))) (BST.node 9565938 1 (BST.node 9447840 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 9841500 3 (BST.node 9765625 1 (BST.node 9720000 0 (BST.empty) (BST.empty)) (BST.node 9830400 0 (BST.empty) (BST.empty))) (BST.node 10000000 1 (BST.node 9953280 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 10616832 6 (BST.node 10485760 3 (BST.node 10240000 1 (BST.node 10125000 0 (BST.empty) (BST.empty)) (BST.node 10368000 0 (BST.empty) (BST.empty))) (BST.node 10546875 1 (BST.node 10497600 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 10935000 2 (BST.node 10800000 1 (BST.node 10628820 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 11197440 1 (BST.node 11059200 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 12500000 13 (BST.node 11809800 6 (BST.node 11664000 3 (BST.node 11390625 1 (BST.node 11337408 0 (BST.empty) (BST.empty)) (BST.node 11520000 0 (BST.empty) (BST.empty))) (BST.node 11796480 1 (BST.node 11718750 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 12288000 3 (BST.node 12000000 1 (BST.node 11943936 0 (BST.empty) (BST.empty)) (BST.node 12150000 0 (BST.empty) (BST.empty))) (BST.node 12441600 1 (BST.node 12301875 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 13107200 6 (BST.node 12754584 3 (BST.node 12597120 1 (BST.node 12582912 0 (BST.empty) (BST.empty)) (BST.node 12656250 0 (BST.empty) (BST.empty))) (BST.node 12960000 1 (BST.node 12800000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 13286025 2 (BST.node 13271040 1 (BST.node 13122000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 13500000 1 (BST.node 13436928 0 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 16777216 26 (BST.node 15187500 13 (BST.node 14400000 6 (BST.node 14155776 3 (BST.node 13996800 1 (BST.node 13824000 0 (BST.empty) (BST.empty)) (BST.node 14062500 0 (BST.empty) (BST.empty))) (BST.node 14348907 1 (BST.node 14171760 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 14929920 3 (BST.node 14745600 1 (BST.node 14580000 0 (BST.empty) (BST.empty)) (BST.node 14762250 0 (BST.empty) (BST.empty))) (BST.node 15116544 1 (BST.node 15000000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 15943230 6 (BST.node 15728640 3 (BST.node 15552000 1 (BST.node 15360000 0 (BST.empty) (BST.empty)) (BST.node 15625000 0 (BST.empty) (BST.empty))) (BST.node 15925248 1 (BST.node 15746400 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 16384000 2 (BST.node 16200000 1 (BST.node 16000000 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 16588800 1 (BST.node 16402500 0 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 18662400 12 (BST.node 17694720 6 (BST.node 17280000 3 (BST.node 16875000 1 (BST.node 16796160 0 (BST.empty) (BST.empty)) (BST.node 17006112 0 (BST.empty) (BST.empty))) (BST.node 17578125 1 (BST.node 17496000 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 18000000 2 (BST.node 17915904 1 (BST.node 17714700 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 18432000 1 (BST.node 18225000 0 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 19440000 6 (BST.node 18984375 3 (BST.node 18874368 1 (BST.node 18750000 0 (BST.empty) (BST.empty)) (BST.node 18895680 0 (BST.empty) (BST.empty))) (BST.node 19200000 1 (BST.node 19131876 0 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 19683000 2 (BST.node 19660800 1 (BST.node 19531250 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 20000000 1 (BST.node 19906560 0 (BST.empty) (BST.empty)) (BST.empty)))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem bst23_ok : checkSmoothBST [3, 2] 20000000 bst23 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem bst235_ok : checkSmoothBST [5, 3, 2] 20000000 bst235 = true := by decide +kernel

private theorem bst23_countLe_eq {k : ℕ} (hk : k ≤ 20000000) :
    bst23.countLe k = (row {2, 3} k).card := by
  have := checkSmoothBST_sound (by decide) bst23_ok k hk
  have hs : ([3, 2] : List ℕ).toFinset = {2, 3} := by decide +kernel
  rwa [hs] at this

private theorem bst235_countLe_eq {k : ℕ} (hk : k ≤ 20000000) :
    bst235.countLe k = (row {2, 3, 5} k).card := by
  have := checkSmoothBST_sound (by decide) bst235_ok k hk
  have hs : ([5, 3, 2] : List ℕ).toFinset = {2, 3, 5} := by decide +kernel
  rwa [hs] at this

private def cs2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n == 0 then 0 else 1 + cs2 f (n / 2)

private theorem cs2_eq (f n : ℕ) (h : n < 2 ^ f) : cs2 f n = (row {2} n).card := by
  induction f generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; simp [cs2, row_zero]
  | succ f ih =>
    by_cases hn : n = 0
    · subst hn; simp [cs2, row_zero]
    · have hdiv : n / 2 < 2 ^ f := by rw [pow_succ'] at h; omega
      have hbeq : (n == 0) = false := beq_false_of_ne hn
      rw [cs2, hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ih (n / 2) hdiv]
      have hr := row_insert (p := 2) (n := n) (s := ∅) Nat.prime_two (by simp)
      have hset : insert 2 (∅ : Finset ℕ) = {2} := rfl
      rw [hset] at hr
      rw [hr, row_empty (Nat.pos_of_ne_zero hn), Finset.card_singleton]

private def csGo (rec : ℕ → ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n == 0 then 0 else rec (f + 1) n + csGo rec p f (n / p)

private theorem csGo_eq {rec : ℕ → ℕ → ℕ} {s : Finset ℕ} {p : ℕ}
    (pp : p.Prime) (hp : p ∉ s)
    (hrec : ∀ f n, n < 2 ^ f → rec f n = (row s n).card) :
    ∀ f n, n < 2 ^ f → csGo rec p f n = (row (insert p s) n).card := by
  intro f
  induction f with
  | zero =>
    intro n h
    rw [show n = 0 by omega, csGo, row_zero, Finset.card_empty]
  | succ f ih =>
    intro n h
    by_cases hn : n = 0
    · subst hn; simp only [csGo, beq_self_eq_true, ↓reduceIte, row_zero, Finset.card_empty]
    · have hdiv : n / p < 2 ^ f := by
        have h2 : n / p ≤ n / 2 := Nat.div_le_div_left pp.two_le (by decide)
        rw [pow_succ'] at h; omega
      have hbeq : (n == 0) = false := beq_false_of_ne hn
      rw [csGo, hbeq, if_neg Bool.false_ne_true, hrec (f + 1) n h, ih (n / p) hdiv, ← row_insert pp hp]

private def csFast : List ℕ → ℕ → ℕ → ℕ
  | [], _, n => if n == 0 then 0 else 1
  | p :: ps, f, n =>
    if ps.isEmpty && (p == 2) then cs2 f n
    else if (p == 3) && (ps == [2]) && Nat.ble n 20000000 then bst23.countLe n
    else if (p == 5) && (ps == [3, 2]) && Nat.ble n 20000000 then bst235.countLe n
    else csGo (csFast ps) p f n

private theorem csFast_eq (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    ∀ f n, n < 2 ^ f → csFast ps f n = (row ps.toFinset n).card := by
  induction ps with
  | nil =>
    intro f n _
    by_cases hn : n = 0
    · subst hn; simp only [csFast, row_zero, Finset.card_empty, beq_self_eq_true, ↓reduceIte]
    · have hbeq : (n == 0) = false := beq_false_of_ne hn
      rw [csFast, hbeq, if_neg Bool.false_ne_true, List.toFinset_nil,
        row_empty (Nat.pos_of_ne_zero hn), Finset.card_singleton]
  | cons p ps ih =>
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.mp hnd
    have pp : p.Prime := hpr p (by simp)
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    intro f n hf
    rw [csFast]
    split_ifs with h1 h2 h3
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact cs2_eq f n hf
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, hle⟩
      have hs : ([3, 2] : List ℕ).toFinset = {2, 3} := by decide +kernel
      rw [hs]; exact bst23_countLe_eq hle
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h3
      rcases h3 with ⟨⟨rfl, rfl⟩, hle⟩
      have hs : ([5, 3, 2] : List ℕ).toFinset = {2, 3, 5} := by decide +kernel
      rw [hs]; exact bst235_countLe_eq hle
    · rw [List.toFinset_cons]
      exact csGo_eq pp (by simpa using hp_notin) (ih hpr' hnd') f n hf

private theorem row_self_eq (k : ℕ) : (row k.primeFactors k).card = A010846 k := rfl

/-! Section B: General smooth-dominance and obstruction theorems -/

private theorem card_primeFactors_ge_two {k : ℕ} (h1 : 1 < k)
    (hnp : ¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) : 2 ≤ k.primeFactors.card := by
  by_contra! hlt
  have hne : k.primeFactors.Nonempty :=
    ⟨k.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩⟩
  have hpos : 0 < k.primeFactors.card := Finset.card_pos.mpr hne
  have hcard1 : k.primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
  have hpm : p ∈ k.primeFactors := hp ▸ Finset.mem_singleton_self p
  have pp : p.Prime := (Nat.mem_primeFactors.mp hpm).1
  have huniq : ∀ d : ℕ, d.Prime → d ∣ k → d = p := fun d pd dk =>
    Finset.mem_singleton.mp (hp ▸ Nat.mem_primeFactors.mpr ⟨pd, dk, by omega⟩)
  exact hnp ⟨p, k.primeFactorsList.length, pp,
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {d} pd dk => huniq d pd dk)⟩

private theorem prod_pow_factorization_eq {k m : ℕ} (hm0 : m ≠ 0)
    (hsub : m.primeFactors ⊆ k.primeFactors) :
    ∏ p ∈ k.primeFactors, p ^ (m.factorization p) = m := by
  have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
  rw [← Finset.prod_subset hsub]
  · rw [← hsupp]
    exact Nat.prod_factorization_pow_eq_self hm0
  · intro p _ hnot
    have hz : m.factorization p = 0 := by
      by_contra hne
      exact hnot (hsupp ▸ Finsupp.mem_support_iff.mpr hne)
    simp [hz]

private theorem factorization_mapP {k : ℕ} {f : ℕ → ℕ}
    (hfp : ∀ p ∈ k.primeFactors, (f p).Prime)
    (hfj : Set.InjOn f k.primeFactors)
    (m : ℕ) {p : ℕ} (hp : p ∈ k.primeFactors) :
    (∏ q ∈ k.primeFactors, (f q) ^ (m.factorization q)).factorization (f p) = m.factorization p := by
  have hne : ∀ q ∈ k.primeFactors, (f q) ^ (m.factorization q) ≠ 0 :=
    fun q hq => pow_ne_zero _ (hfp q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · rw [(hfp p hp).factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    rw [(hfp q hq).factorization_pow]
    exact Finsupp.single_eq_of_ne (fun h => hqp (hfj hq hp h.symm))
  · intro hnot; exact False.elim (hnot hp)

private theorem mapP_primeFactors_sub {k : ℕ} {P : Finset ℕ} {f : ℕ → ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hfm : ∀ p ∈ k.primeFactors, f p ∈ P) (m : ℕ) :
    (∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p)).primeFactors ⊆ P := by
  intro q hq
  have qp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have qd : q ∣ ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p) := (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp qd
  have eq : q = f p := (Nat.prime_dvd_prime_iff_eq qp (hP _ (hfm p hp))).mp (qp.dvd_of_dvd_pow hqp)
  exact eq ▸ hfm p hp

private theorem mapP_pos {k : ℕ} {f : ℕ → ℕ} (hfp : ∀ p ∈ k.primeFactors, (f p).Prime) (m : ℕ) :
    0 < ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p) :=
  Finset.prod_pos fun p hp => pow_pos (hfp p hp).pos _

private theorem mapP_le_self {k m : ℕ} {f : ℕ → ℕ}
    (hm0 : m ≠ 0) (hsub : m.primeFactors ⊆ k.primeFactors)
    (hfl : ∀ p ∈ k.primeFactors, f p ≤ p) :
    ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p) ≤ m := by
  calc
    ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p)
      ≤ ∏ p ∈ k.primeFactors, p ^ (m.factorization p) :=
        Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (hfl p hp) _
    _ = m := prod_pow_factorization_eq hm0 hsub

private theorem mapP_injOn {k : ℕ} {f : ℕ → ℕ}
    (hfp : ∀ p ∈ k.primeFactors, (f p).Prime) (hfj : Set.InjOn f k.primeFactors) :
    Set.InjOn (fun (m : ℕ) => ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p))
      (row k.primeFactors k) := by
  intro m1 hm1 m2 hm2 heq
  obtain ⟨⟨h1p, _⟩, h1s⟩ := in_row.mp hm1
  obtain ⟨⟨h2p, _⟩, h2s⟩ := in_row.mp hm2
  have hfac : ∀ p ∈ k.primeFactors, m1.factorization p = m2.factorization p := by
    intro p hp
    have := congrArg (fun x => x.factorization (f p)) heq
    simpa [factorization_mapP hfp hfj _ hp] using this
  rw [← prod_pow_factorization_eq (by omega) h1s, ← prod_pow_factorization_eq (by omega) h2s]
  exact Finset.prod_congr rfl fun p hp => by rw [hfac p hp]

private theorem smooth_map_le {k : ℕ} {P : Finset ℕ} {f : ℕ → ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hfm : ∀ p ∈ k.primeFactors, f p ∈ P)
    (hfj : Set.InjOn f k.primeFactors) (hfl : ∀ p ∈ k.primeFactors, f p ≤ p) :
    A010846 k ≤ (row P k).card := by
  have hfp : ∀ p ∈ k.primeFactors, (f p).Prime := fun p hp => hP _ (hfm p hp)
  let g : ℕ → ℕ := fun m => ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p)
  rw [← row_self_eq, ← Finset.card_image_of_injOn (f := g) (mapP_injOn hfp hfj)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
  exact in_row.mpr ⟨⟨mapP_pos hfp m, (mapP_le_self (by omega) hs hfl).trans ml⟩,
    mapP_primeFactors_sub hP hfm m⟩

private theorem smooth_map_lt_of_drop {k : ℕ} {P : Finset ℕ} {f : ℕ → ℕ}
    (hk : 0 < k) (hP : ∀ q ∈ P, q.Prime) (hfm : ∀ p ∈ k.primeFactors, f p ∈ P)
    (hfj : Set.InjOn f k.primeFactors) (hfl : ∀ p ∈ k.primeFactors, f p ≤ p)
    (hdrop : ∃ p ∈ k.primeFactors, f p < p) :
    A010846 k ≤ (row P (k - 1)).card := by
  have hfp : ∀ p ∈ k.primeFactors, (f p).Prime := fun p hp => hP _ (hfm p hp)
  let g : ℕ → ℕ := fun m => ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p)
  rw [← row_self_eq, ← Finset.card_image_of_injOn (f := g) (mapP_injOn hfp hfj)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
  refine in_row.mpr ⟨⟨mapP_pos hfp m, ?_⟩, mapP_primeFactors_sub hP hfm m⟩
  by_cases hmk : m = k
  · rw [hmk]
    obtain ⟨p0, hp0, hlt0⟩ := hdrop
    have hepos : 1 ≤ k.factorization p0 := by
      have hne0 : k.factorization p0 ≠ 0 := by
        intro hz
        have hmem : p0 ∈ k.factorization.support := by simpa [Nat.support_factorization] using hp0
        exact Finsupp.mem_support_iff.mp hmem hz
      omega
    have hltp : (f p0) ^ (k.factorization p0) < p0 ^ (k.factorization p0) :=
      Nat.pow_lt_pow_left hlt0 (by omega)
    have hrest_le : ∏ p ∈ k.primeFactors.erase p0, (f p) ^ (k.factorization p) ≤
        ∏ p ∈ k.primeFactors.erase p0, p ^ (k.factorization p) :=
      Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (hfl p (Finset.mem_of_mem_erase hp)) _
    have hrest_pos : 0 < ∏ p ∈ k.primeFactors.erase p0, p ^ (k.factorization p) :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1.pos _
    have hprod_lt : g k < ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
      change ∏ p ∈ k.primeFactors, (f p) ^ (k.factorization p) < _
      rw [← Finset.mul_prod_erase k.primeFactors (fun p => (f p) ^ (k.factorization p)) hp0,
          ← Finset.mul_prod_erase k.primeFactors (fun p => p ^ (k.factorization p)) hp0]
      exact (Nat.mul_le_mul_left _ hrest_le).trans_lt (Nat.mul_lt_mul_of_pos_right hltp hrest_pos)
    rw [prod_pow_factorization_eq (by omega) (Finset.Subset.refl _)] at hprod_lt
    omega
  · have hle_m : g m ≤ m := mapP_le_self (by omega) hs hfl
    omega

private theorem smooth_map_lt_of_extra {k : ℕ} {P : Finset ℕ} {f : ℕ → ℕ}
    (hk : 0 < k) (hP : ∀ q ∈ P, q.Prime) (hfm : ∀ p ∈ k.primeFactors, f p ∈ P)
    (hfj : Set.InjOn f k.primeFactors) (hfl : ∀ p ∈ k.primeFactors, f p ≤ p)
    (hextra : ∃ q ∈ P, (∀ p ∈ k.primeFactors, f p ≠ q) ∧ q < k) :
    A010846 k ≤ (row P (k - 1)).card := by
  have hfp : ∀ p ∈ k.primeFactors, (f p).Prime := fun p hp => hP _ (hfm p hp)
  obtain ⟨q, hqP, hqne, hqlt⟩ := hextra
  have qp : q.Prime := hP q hqP
  let g : ℕ → ℕ := fun m => ∏ p ∈ k.primeFactors, (f p) ^ (m.factorization p)
  let S := (row k.primeFactors k).erase k
  have hk_mem : k ∈ row k.primeFactors k := in_row.mpr ⟨⟨hk, le_rfl⟩, Finset.Subset.refl _⟩
  have hcardS : S.card + 1 = A010846 k := by
    rw [← row_self_eq]; exact Finset.card_erase_add_one hk_mem
  have hsub : insert q (S.image g) ⊆ row P (k - 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact in_row.mpr ⟨⟨qp.pos, by omega⟩,
        by rw [qp.primeFactors]; exact Finset.singleton_subset_iff.mpr hqP⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
      obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm'
      have hle_m : g m ≤ m := mapP_le_self (by omega) hs hfl
      exact in_row.mpr ⟨⟨mapP_pos hfp m, by omega⟩, mapP_primeFactors_sub hP hfm m⟩
  have hq_not : q ∉ S.image g := by
    intro hmem
    obtain ⟨m, _, hgm⟩ := Finset.mem_image.mp hmem
    have hqd : q ∣ g m := hgm ▸ dvd_rfl
    obtain ⟨p, hp, hqpf⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp hqd
    have eq : q = f p := (Nat.prime_dvd_prime_iff_eq qp (hfp p hp)).mp (qp.dvd_of_dvd_pow hqpf)
    exact hqne p hp eq.symm
  have hcard_img : (S.image g).card = S.card :=
    Finset.card_image_of_injOn
      ((mapP_injOn hfp hfj).mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  calc
    A010846 k = S.card + 1 := hcardS.symm
    _ = (insert q (S.image g)).card := by rw [Finset.card_insert_of_notMem hq_not, hcard_img]
    _ ≤ (row P (k - 1)).card := Finset.card_le_card hsub

private theorem exists_row_eq {P : Finset ℕ} {K n : ℕ} (hn : 1 ≤ n) (hle : n ≤ (row P K).card) :
    ∃ t, 0 < t ∧ t ≤ K ∧ t.primeFactors ⊆ P ∧ (row P t).card = n := by
  induction K with
  | zero => rw [row_zero, Finset.card_empty] at hle; omega
  | succ K ih =>
    by_cases hsub : (K + 1).primeFactors ⊆ P
    · have hrow : row P (K + 1) = insert (K + 1) (row P K) := by
        ext m; simp only [in_row, Finset.mem_insert]
        constructor
        · rintro ⟨⟨mp, ml⟩, hs⟩
          by_cases he : m = K + 1
          · exact Or.inl he
          · exact Or.inr ⟨⟨mp, by omega⟩, hs⟩
        · rintro (rfl | ⟨⟨mp, ml⟩, hs⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hsub⟩
          · exact ⟨⟨mp, by omega⟩, hs⟩
      have hnot : K + 1 ∉ row P K := by simp [in_row]
      rw [hrow, Finset.card_insert_of_notMem hnot] at hle
      by_cases hprev : n ≤ (row P K).card
      · obtain ⟨t, tp, tl, ts, tc⟩ := ih hprev
        exact ⟨t, tp, by omega, ts, tc⟩
      · refine ⟨K + 1, by omega, le_rfl, hsub, ?_⟩
        rw [hrow, Finset.card_insert_of_notMem hnot]; omega
    · have hrow : row P (K + 1) = row P K := by
        ext m; simp only [in_row]
        constructor
        · rintro ⟨⟨mp, ml⟩, hs⟩
          refine ⟨⟨mp, ?_⟩, hs⟩
          by_contra! hgt
          have he : m = K + 1 := by omega
          exact hsub (he ▸ hs)
        · rintro ⟨⟨mp, ml⟩, hs⟩
          exact ⟨⟨mp, by omega⟩, hs⟩
      rw [hrow] at hle
      obtain ⟨t, tp, tl, ts, tc⟩ := ih hle
      exact ⟨t, tp, by omega, ts, tc⟩

private def smoothObstruct (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t, 0 < t → t.primeFactors ⊆ P →
    ((Finset.Icc 1 t).filter (fun m => m.primeFactors ⊆ P)).card = n → ∃ p ∈ P, ¬ p ∣ t

private theorem smooth_obstruct_of_le {k n : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hk : 0 < k) (hn : 1 ≤ n)
    (hle : n ≤ (row P (k - 1)).card)
    (hno : ∀ t, 0 < t → t < k → A010846 t ≠ n) :
    smoothObstruct P n := by
  obtain ⟨t0, ht0p, ht0l, ht0s, ht0c⟩ := exists_row_eq hn hle
  intro t htp hts htc
  change (row P t).card = n at htc
  have heq : t = t0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : row P t ⊂ row P t0 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨row_mono (by omega), fun he => ?_⟩
        have hmem : t0 ∈ row P t0 := in_row.mpr ⟨⟨ht0p, le_rfl⟩, ht0s⟩
        rw [← he, in_row] at hmem; omega
      have := Finset.card_lt_card hsub; omega
    · have hsub : row P t0 ⊂ row P t := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨row_mono (by omega), fun he => ?_⟩
        have hmem : t ∈ row P t := in_row.mpr ⟨⟨htp, le_rfl⟩, hts⟩
        rw [← he, in_row] at hmem; omega
      have := Finset.card_lt_card hsub; omega
  subst heq
  by_contra hall
  push Not at hall
  have hpeq : t.primeFactors = P := by
    apply Finset.Subset.antisymm hts
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp, hall p hp, by omega⟩
  have hrank : A010846 t = n := by
    rw [← row_self_eq, hpeq, ht0c]
  exact hno t ht0p (by omega) hrank

private noncomputable def domFn (s : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (s.filter (· < p)).card

private theorem domFn_injOn (s : Finset ℕ) : Set.InjOn (domFn s) s := by
  intro p hp q hq heq
  have hidx : (s.filter (· < p)).card = (s.filter (· < q)).card :=
    Nat.nth_injective Nat.infinite_setOfPred_prime heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : s.filter (· < p) ⊂ s.filter (· < q) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
      · have : p ∈ s.filter (· < q) := Finset.mem_filter.mpr ⟨hp, hlt⟩
        rw [← h, Finset.mem_filter] at this; omega
    have := Finset.card_lt_card hsub; omega
  · have hsub : s.filter (· < q) ⊂ s.filter (· < p) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hgt⟩
      · have : q ∈ s.filter (· < p) := Finset.mem_filter.mpr ⟨hq, hgt⟩
        rw [← h, Finset.mem_filter] at this; omega
    have := Finset.card_lt_card hsub; omega

private theorem domFn_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {p : ℕ} (hp : p ∈ s) :
    domFn s p ≤ p := by
  have hsub : s.filter (· < p) ⊆ (Finset.range p).filter Nat.Prime := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_range.mpr hq.2, hs q hq.1⟩
  have hcle : (s.filter (· < p)).card ≤ Nat.count Nat.Prime p := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  calc
    domFn s p = Nat.nth Nat.Prime (s.filter (· < p)).card := rfl
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hcle
    _ = p := Nat.nth_count (hs p hp)

private theorem domFn_mem_first {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    domFn s p ∈ (Finset.range s.card).image (Nat.nth Nat.Prime) := by
  refine Finset.mem_image.mpr ⟨(s.filter (· < p)).card, Finset.mem_range.mpr ?_, rfl⟩
  have hsub : s.filter (· < p) ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have : p ∈ s.filter (· < p) := by rw [h]; exact hp
    rw [Finset.mem_filter] at this; omega
  exact Finset.card_lt_card hsub

private theorem nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide +kernel
  rw [← h, Nat.nth_count (by decide : Nat.Prime 7)]

private theorem nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h : Nat.count Nat.Prime 11 = 4 := by rw [Nat.count_eq_card_filter_range]; decide +kernel
  rw [← h, Nat.nth_count (by decide : Nat.Prime 11)]

private theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by rw [Nat.count_eq_card_filter_range]; decide +kernel
  rw [← h, Nat.nth_count (by decide : Nat.Prime 13)]

private theorem firstPrimes_2 : (Finset.range 2).image (Nat.nth Nat.Prime) = {2, 3} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl Nat.nth_prime_zero_eq_two
    · exact Or.inr Nat.nth_prime_one_eq_three
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, Nat.nth_prime_zero_eq_two⟩
    · exact ⟨1, by decide, Nat.nth_prime_one_eq_three⟩

private theorem firstPrimes_3 : (Finset.range 3).image (Nat.nth Nat.Prime) = {2, 3, 5} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl Nat.nth_prime_zero_eq_two
    · exact Or.inr (Or.inl Nat.nth_prime_one_eq_three)
    · exact Or.inr (Or.inr Nat.nth_prime_two_eq_five)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, Nat.nth_prime_zero_eq_two⟩
    · exact ⟨1, by decide, Nat.nth_prime_one_eq_three⟩
    · exact ⟨2, by decide, Nat.nth_prime_two_eq_five⟩

private theorem firstPrimes_4 : (Finset.range 4).image (Nat.nth Nat.Prime) = {2, 3, 5, 7} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl Nat.nth_prime_zero_eq_two
    · exact Or.inr (Or.inl Nat.nth_prime_one_eq_three)
    · exact Or.inr (Or.inr (Or.inl Nat.nth_prime_two_eq_five))
    · exact Or.inr (Or.inr (Or.inr nth_prime_3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, Nat.nth_prime_zero_eq_two⟩
    · exact ⟨1, by decide, Nat.nth_prime_one_eq_three⟩
    · exact ⟨2, by decide, Nat.nth_prime_two_eq_five⟩
    · exact ⟨3, by decide, nth_prime_3⟩

private theorem rank_le_firstPrimes {k r : ℕ} {P : Finset ℕ}
    (hr : k.primeFactors.card = r)
    (hPeq : (Finset.range r).image (Nat.nth Nat.Prime) = P) :
    A010846 k ≤ (row P k).card := by
  apply smooth_map_le (f := domFn k.primeFactors)
  · intro q hq
    rw [← hPeq] at hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.prime_nth_prime i
  · intro p hp
    rw [← hPeq, ← hr]
    exact domFn_mem_first hp
  · exact domFn_injOn k.primeFactors
  · intro p hp
    exact domFn_le (fun q hq => (Nat.mem_primeFactors.mp hq).1) hp

/-! Section C: Elementary polynomial upper bounds for r = 2, 3, 4 -/

private def T2 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | R + 3 => T2 R + ((R + 3) / 2 + 1)

private theorem T2_bound (R : ℕ) : 12 * T2 R ≤ (R + 4) ^ 2 := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | R + 3 =>
      have h1 := ih R (by omega)
      have hdiv : 2 * ((R + 3) / 2) ≤ R + 3 := Nat.mul_div_le (R + 3) 2
      simp only [T2]
      nlinarith

private def T3 : ℕ → ℕ
  | 0 => T2 0
  | 1 => T2 1
  | 2 => T2 2
  | 3 => T2 3
  | R + 4 => T3 R + T2 (R + 4)

private theorem T3_bound (R : ℕ) : 144 * T3 R ≤ (R + 6) ^ 3 := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | R + 4 =>
      have h1 := ih R (by omega)
      have h2 := T2_bound (R + 4)
      have hpoly : (R + 4 + 6) ^ 3 = (R + 6) ^ 3 + 12 * (R + 4 + 4) ^ 2 + 16 := by ring
      simp only [T3]
      omega

private def T4 : ℕ → ℕ
  | 0 => T3 0
  | 1 => T3 1
  | 2 => T3 2
  | 3 => T3 3
  | 4 => T3 4
  | R + 5 => T4 R + T3 (R + 5)

private theorem T4_bound (R : ℕ) : 2880 * T4 R ≤ (R + 10) ^ 4 := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | 4 => decide +kernel
    | R + 5 =>
      have h1 := ih R (by omega)
      have h2 := T3_bound (R + 5)
      have hpoly : (R + 5 + 10) ^ 4 =
          (R + 10) ^ 4 + 20 * (R + 5 + 6) ^ 3 + (90 * R ^ 2 + 2240 * R + 14005) := by ring
      simp only [T4]
      omega

private def box2 (R : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun p => 2 * p.1 + 3 * p.2 ≤ R)

private theorem card_box2_eq (R : ℕ) : (box2 R).card = T2 R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | R + 3 =>
      let A := (box2 (R + 3)).filter (fun p => p.2 = 0)
      let B := (box2 (R + 3)).filter (fun p => p.2 ≠ 0)
      have hpart : (box2 (R + 3)).card = A.card + B.card :=
        (Finset.card_filter_add_card_filter_not (s := box2 (R + 3)) (p := fun p => p.2 = 0)).symm
      have hA : A.card = (R + 3) / 2 + 1 := by
        have hbij : A = (Finset.range ((R + 3) / 2 + 1)).image (fun a => (a, 0)) := by
          ext ⟨a, b⟩
          simp only [A, box2, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, _⟩, hl⟩, rfl⟩
            exact ⟨a, by omega, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_range]
      have hB : B.card = (box2 R).card := by
        have hbij : B = (box2 R).image (fun p => (p.1, p.2 + 1)) := by
          ext ⟨a, b⟩
          simp only [B, box2, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, _⟩, hl⟩, hb⟩
            exact ⟨(a, b - 1), ⟨⟨by omega, by omega⟩, by dsimp only; omega⟩, rfl, by omega⟩
          · rintro ⟨⟨x, y⟩, ⟨⟨_, _⟩, hl⟩, rfl, rfl⟩
            exact ⟨⟨⟨by omega, by omega⟩, by dsimp only at hl ⊢; omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective]
        intro ⟨_, _⟩ ⟨_, _⟩ h
        have := Prod.mk.inj h
        exact Prod.ext this.1 (by dsimp only at this; omega)
      rw [hpart, hA, hB, ih R (by omega), T2]; omega

private def box3 (R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (R + 1) ×ˢ (Finset.range (R + 1) ×ˢ Finset.range (R + 1))).filter
    (fun p => 2 * p.1 + 3 * p.2.1 + 4 * p.2.2 ≤ R)

private theorem card_box3_eq (R : ℕ) : (box3 R).card = T3 R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | R + 4 =>
      let A := (box3 (R + 4)).filter (fun p => p.2.2 = 0)
      let B := (box3 (R + 4)).filter (fun p => p.2.2 ≠ 0)
      have hpart : (box3 (R + 4)).card = A.card + B.card :=
        (Finset.card_filter_add_card_filter_not (s := box3 (R + 4)) (p := fun p => p.2.2 = 0)).symm
      have hA : A.card = (box2 (R + 4)).card := by
        have hbij : A = (box2 (R + 4)).image (fun p => (p.1, p.2, 0)) := by
          ext ⟨a, b, c⟩
          simp only [A, box3, box2, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, _, _⟩, hl⟩, rfl⟩
            exact ⟨(a, b), ⟨⟨by omega, by omega⟩, by dsimp only; omega⟩, rfl, rfl, rfl⟩
          · rintro ⟨⟨x, y⟩, ⟨⟨_, _⟩, hl⟩, rfl, rfl, rfl⟩
            exact ⟨⟨⟨by omega, by omega, by omega⟩, by dsimp only at hl ⊢; omega⟩, rfl⟩
        rw [hbij, Finset.card_image_of_injective]
        intro ⟨_, _⟩ ⟨_, _⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1
      have hB : B.card = (box3 R).card := by
        have hbij : B = (box3 R).image (fun p => (p.1, p.2.1, p.2.2 + 1)) := by
          ext ⟨a, b, c⟩
          simp only [B, box3, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, _, _⟩, hl⟩, hc⟩
            refine ⟨(a, b, c - 1), ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, rfl, ?_⟩ <;> dsimp only <;> omega
          · rintro ⟨⟨x, y, z⟩, ⟨⟨_, _, _⟩, hl⟩, rfl, rfl, rfl⟩
            exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective]
        intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Nat.succ.inj (show z1 + 1 = z2 + 1 from h.2.2)))
      rw [hpart, hA, hB, card_box2_eq, ih R (by omega), T3]; omega

private def box4 (R : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (R + 1) ×ˢ Finset.range (R + 1)) ×ˢ
   (Finset.range (R + 1) ×ˢ Finset.range (R + 1))).filter
    (fun p => 2 * p.1.1 + 3 * p.1.2 + 4 * p.2.1 + 5 * p.2.2 ≤ R)

private theorem card_box4_eq (R : ℕ) : (box4 R).card = T4 R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    match R with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | 4 => decide +kernel
    | R + 5 =>
      let A := (box4 (R + 5)).filter (fun p => p.2.2 = 0)
      let B := (box4 (R + 5)).filter (fun p => p.2.2 ≠ 0)
      have hpart : (box4 (R + 5)).card = A.card + B.card :=
        (Finset.card_filter_add_card_filter_not (s := box4 (R + 5)) (p := fun p => p.2.2 = 0)).symm
      have hA : A.card = (box3 (R + 5)).card := by
        have hbij : A = (box3 (R + 5)).image (fun p => ((p.1, p.2.1), (p.2.2, 0))) := by
          ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
          simp only [A, box4, box3, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hl⟩, rfl⟩
            exact ⟨(a, b, c), ⟨⟨by omega, by omega, by omega⟩, by dsimp only; omega⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨⟨x, y, z⟩, ⟨⟨_, _, _⟩, hl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
            exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, rfl⟩
        rw [hbij, Finset.card_image_of_injective]
        intro ⟨_, _, _⟩ ⟨_, _, _⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1)
      have hB : B.card = (box4 R).card := by
        have hbij : B = (box4 R).image (fun p => (p.1, (p.2.1, p.2.2 + 1))) := by
          ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
          simp only [B, box4, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hl⟩, hd⟩
            refine ⟨((a, b), (c, d - 1)), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, rfl, rfl, ?_⟩ <;> dsimp only <;> omega
          · rintro ⟨⟨⟨x, y⟩, ⟨z, w⟩⟩, ⟨⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩, hl⟩, h1, rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            have hx : x < R + 1 := h1l
            have hy : y < R + 1 := h1r
            have hz : z < R + 1 := h2l
            have hw : w < R + 1 := h2r
            have hs : 2 * x + 3 * y + 4 * z + 5 * w ≤ R := hl
            refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, ?_⟩
            · show 2 * x + 3 * y + 4 * z + 5 * (w + 1) ≤ R + 5; omega
            · show w + 1 ≠ 0; omega
        rw [hbij, Finset.card_image_of_injective]
        intro ⟨⟨x1, y1⟩, ⟨z1, w1⟩⟩ ⟨⟨x2, y2⟩, ⟨z2, w2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.1.2)
          (Prod.ext h.2.1 (Nat.succ.inj (show w1 + 1 = w2 + 1 from h.2.2)))
      rw [hpart, hA, hB, card_box3_eq, ih R (by omega), T4]; omega

private theorem row23_poly_bound {k : ℕ} :
    3 * (row {2, 3} k).card ≤ (Nat.log 2 k + 3) ^ 2 := by
  let L := Nat.log 2 k
  have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  have hsub : (row {2, 3} k).image (fun m => (m.factorization 2, m.factorization 3)) ⊆
      box2 (2 * L + 1) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
    have hmeq : 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) = m := by
      have hp := prod_pow_factorization_eq (k := 6) (m := m) (by omega) (h6.symm ▸ hs)
      rw [h6, Finset.prod_pair (by decide : 2 ≠ 3)] at hp
      exact hp
    have h2 : 2 ^ (2 * m.factorization 2 + 3 * m.factorization 3) < 2 ^ (2 * L + 2) := by
      calc
        2 ^ (2 * m.factorization 2 + 3 * m.factorization 3)
          = 2 ^ (2 * m.factorization 2) * (2 ^ 3) ^ (m.factorization 3) := by
              rw [pow_add, ← pow_mul]
        _ ≤ 2 ^ (2 * m.factorization 2) * (3 ^ 2) ^ (m.factorization 3) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3)) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ = m ^ 2 := by rw [hmeq]
        _ ≤ k ^ 2 := Nat.pow_le_pow_left ml 2
        _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
    have hlin : 2 * m.factorization 2 + 3 * m.factorization 3 ≤ 2 * L + 1 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, by dsimp only; omega⟩
  have hinj : Set.InjOn (fun (m : ℕ) => (m.factorization 2, m.factorization 3)) (row {2, 3} k) := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨⟨h1p, _⟩, h1s⟩ := in_row.mp hm1
    obtain ⟨⟨h2p, _⟩, h2s⟩ := in_row.mp hm2
    have hp1 := prod_pow_factorization_eq (k := 6) (m := m1) (by omega) (h6.symm ▸ h1s)
    have hp2 := prod_pow_factorization_eq (k := 6) (m := m2) (by omega) (h6.symm ▸ h2s)
    rw [h6, Finset.prod_pair (by decide : 2 ≠ 3)] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    rw [← hp1, ← hp2, heq.1, heq.2]
  have hc : (row {2, 3} k).card ≤ T2 (2 * L + 1) := by
    rw [← Finset.card_image_of_injOn hinj, ← card_box2_eq]
    exact Finset.card_le_card hsub
  have hb := T2_bound (2 * L + 1)
  have h4 : (2 * L + 1 + 4) ^ 2 ≤ (2 * L + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hpow : (2 * L + 6) ^ 2 = 4 * (L + 3) ^ 2 := by ring
  change 3 * (row {2, 3} k).card ≤ (L + 3) ^ 2
  omega

private theorem row235_poly_bound {k : ℕ} :
    18 * (row {2, 3, 5} k).card ≤ (Nat.log 2 k + 4) ^ 3 := by
  let L := Nat.log 2 k
  have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have h30 : (30 : ℕ).primeFactors = {2, 3, 5} := by decide +kernel
  have hprod30 (m : ℕ) (hm0 : m ≠ 0) (hs : m.primeFactors ⊆ {2, 3, 5}) :
      2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5) = m := by
    have hp := prod_pow_factorization_eq (k := 30) (m := m) hm0 (h30.symm ▸ hs)
    rw [h30, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hp
    simpa [Nat.mul_assoc] using hp
  have hsub : (row {2, 3, 5} k).image
      (fun m => (m.factorization 2, m.factorization 3, m.factorization 5)) ⊆
      box3 (2 * L + 1) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
    have hmeq := hprod30 m (by omega) hs
    have h2 : 2 ^ (2 * m.factorization 2 + 3 * m.factorization 3 + 4 * m.factorization 5) <
        2 ^ (2 * L + 2) := by
      calc
        2 ^ (2 * m.factorization 2 + 3 * m.factorization 3 + 4 * m.factorization 5)
          = 2 ^ (2 * m.factorization 2) * (2 ^ 3) ^ (m.factorization 3) *
              (2 ^ 4) ^ (m.factorization 5) := by
              rw [pow_add, pow_add, ← pow_mul, ← pow_mul]
        _ ≤ 2 ^ (2 * m.factorization 2) * (3 ^ 2) ^ (m.factorization 3) *
              (5 ^ 2) ^ (m.factorization 5) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
                (Nat.pow_le_pow_left (by decide) _)
        _ = (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5)) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ = m ^ 2 := by rw [hmeq]
        _ ≤ k ^ 2 := Nat.pow_le_pow_left ml 2
        _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
    have hlin : 2 * m.factorization 2 + 3 * m.factorization 3 + 4 * m.factorization 5 ≤ 2 * L + 1 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
      by dsimp only; omega⟩
  have hinj : Set.InjOn
      (fun (m : ℕ) => (m.factorization 2, m.factorization 3, m.factorization 5))
      (row {2, 3, 5} k) := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨⟨h1p, _⟩, h1s⟩ := in_row.mp hm1
    obtain ⟨⟨h2p, _⟩, h2s⟩ := in_row.mp hm2
    simp only [Prod.mk.injEq] at heq
    rw [← hprod30 m1 (by omega) h1s, ← hprod30 m2 (by omega) h2s, heq.1, heq.2.1, heq.2.2]
  have hc : (row {2, 3, 5} k).card ≤ T3 (2 * L + 1) := by
    rw [← Finset.card_image_of_injOn hinj, ← card_box3_eq]
    exact Finset.card_le_card hsub
  have hb := T3_bound (2 * L + 1)
  have h8 : (2 * L + 1 + 6) ^ 3 ≤ (2 * L + 8) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hpow : (2 * L + 8) ^ 3 = 8 * (L + 4) ^ 3 := by ring
  change 18 * (row {2, 3, 5} k).card ≤ (L + 4) ^ 3
  omega

private theorem row2357_poly_bound {k : ℕ} :
    180 * (row {2, 3, 5, 7} k).card ≤ (Nat.log 2 k + 6) ^ 4 := by
  let L := Nat.log 2 k
  have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have h210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by decide +kernel
  have hprod210 (m : ℕ) (hm0 : m ≠ 0) (hs : m.primeFactors ⊆ {2, 3, 5, 7}) :
      2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5) *
        7 ^ (m.factorization 7) = m := by
    have hp := prod_pow_factorization_eq (k := 210) (m := m) hm0 (h210.symm ▸ hs)
    rw [h210, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton] at hp
    simpa [Nat.mul_assoc] using hp
  have hsub : (row {2, 3, 5, 7} k).image
      (fun m => ((m.factorization 2, m.factorization 3),
        (m.factorization 5, m.factorization 7))) ⊆ box4 (2 * L + 1) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
    have hmeq := hprod210 m (by omega) hs
    have h2 : 2 ^ (2 * m.factorization 2 + 3 * m.factorization 3 +
        4 * m.factorization 5 + 5 * m.factorization 7) < 2 ^ (2 * L + 2) := by
      calc
        2 ^ (2 * m.factorization 2 + 3 * m.factorization 3 +
            4 * m.factorization 5 + 5 * m.factorization 7)
          = 2 ^ (2 * m.factorization 2) * (2 ^ 3) ^ (m.factorization 3) *
              (2 ^ 4) ^ (m.factorization 5) * (2 ^ 5) ^ (m.factorization 7) := by
              rw [pow_add, pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ 2 ^ (2 * m.factorization 2) * (3 ^ 2) ^ (m.factorization 3) *
              (5 ^ 2) ^ (m.factorization 5) * (7 ^ 2) ^ (m.factorization 7) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _))
                (Nat.pow_le_pow_left (by decide) _)
        _ = (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) *
              5 ^ (m.factorization 5) * 7 ^ (m.factorization 7)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ = m ^ 2 := by rw [hmeq]
        _ ≤ k ^ 2 := Nat.pow_le_pow_left ml 2
        _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
    have hlin : 2 * m.factorization 2 + 3 * m.factorization 3 +
        4 * m.factorization 5 + 5 * m.factorization 7 ≤ 2 * L + 1 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
      by dsimp only; omega⟩
  have hinj : Set.InjOn
      (fun (m : ℕ) => ((m.factorization 2, m.factorization 3),
        (m.factorization 5, m.factorization 7))) (row {2, 3, 5, 7} k) := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨⟨h1p, _⟩, h1s⟩ := in_row.mp hm1
    obtain ⟨⟨h2p, _⟩, h2s⟩ := in_row.mp hm2
    simp only [Prod.mk.injEq] at heq
    rw [← hprod210 m1 (by omega) h1s, ← hprod210 m2 (by omega) h2s,
      heq.1.1, heq.1.2, heq.2.1, heq.2.2]
  have hc : (row {2, 3, 5, 7} k).card ≤ T4 (2 * L + 1) := by
    rw [← Finset.card_image_of_injOn hinj, ← card_box4_eq]
    exact Finset.card_le_card hsub
  have hb := T4_bound (2 * L + 1)
  have h16 : (2 * L + 1 + 10) ^ 4 ≤ (2 * L + 12) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hpow : (2 * L + 12) ^ 4 = 16 * (L + 6) ^ 4 := by ring
  change 180 * (row {2, 3, 5, 7} k).card ≤ (L + 6) ^ 4
  omega

/-! Section D: Quantitative lower bounds for r = 2, 3, 4 and r >= 6 -/

private theorem csf23_cap : csFast [3, 2] 69 (2 ^ 68) = 1515 := by decide +kernel

private theorem csf235_cap : csFast [5, 3, 2] 30 955514879 = 1519 := by decide +kernel

private theorem csf2357_cap : csFast [7, 5, 3, 2] 22 2100874 = 1519 := by decide +kernel

private theorem card_two_gt {k : ℕ} (hr : k.primeFactors.card = 2) (hn : 1519 < A010846 k) :
    2 ^ 68 < k := by
  by_contra! hle
  have h1 : A010846 k ≤ (row {2, 3} k).card := rank_le_firstPrimes hr firstPrimes_2
  have h2 : (row {2, 3} k).card ≤ (row {2, 3} (2 ^ 68)).card := Finset.card_le_card (row_mono hle)
  have h3 : csFast [3, 2] 69 (2 ^ 68) = (row {2, 3} (2 ^ 68)).card := by
    have := csFast_eq [3, 2] (by decide) (by decide) 69 (2 ^ 68) (by norm_num)
    simpa [List.toFinset_cons, Finset.pair_comm] using this
  rw [csf23_cap] at h3
  omega

private theorem card_three_ge {k : ℕ} (hr : k.primeFactors.card = 3) (hn : 1519 < A010846 k) :
    955514880 ≤ k := by
  by_contra! hlt
  have h1 : A010846 k ≤ (row {2, 3, 5} k).card := rank_le_firstPrimes hr firstPrimes_3
  have h2 : (row {2, 3, 5} k).card ≤ (row {2, 3, 5} 955514879).card :=
    Finset.card_le_card (row_mono (by omega))
  have h3 : csFast [5, 3, 2] 30 955514879 = (row {2, 3, 5} 955514879).card := by
    have := csFast_eq [5, 3, 2] (by decide) (by decide) 30 955514879 (by norm_num)
    have hs : ([5, 3, 2] : List ℕ).toFinset = {2, 3, 5} := by decide +kernel
    rwa [hs] at this
  rw [csf235_cap] at h3
  omega

private theorem card_four_ge {k : ℕ} (hr : k.primeFactors.card = 4) (hn : 1519 < A010846 k) :
    2100875 ≤ k := by
  by_contra! hlt
  have h1 : A010846 k ≤ (row {2, 3, 5, 7} k).card := rank_le_firstPrimes hr firstPrimes_4
  have h2 : (row {2, 3, 5, 7} k).card ≤ (row {2, 3, 5, 7} 2100874).card :=
    Finset.card_le_card (row_mono (by omega))
  have h3 : csFast [7, 5, 3, 2] 22 2100874 = (row {2, 3, 5, 7} 2100874).card := by
    have := csFast_eq [7, 5, 3, 2] (by decide) (by decide) 22 2100874 (by norm_num)
    have hs : ([7, 5, 3, 2] : List ℕ).toFinset = {2, 3, 5, 7} := by decide +kernel
    rwa [hs] at this
  rw [csf2357_cap] at h3
  omega

private theorem rad_sq_dvd {k : ℕ} (hp : Powerful k) :
    (∏ p ∈ k.primeFactors, p) ^ 2 ∣ k := by
  rw [← Finset.prod_pow]
  have haux : ∀ s : Finset ℕ, s ⊆ k.primeFactors → (∏ p ∈ s, p ^ 2) ∣ k := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hsub
      have ham : a ∈ k.primeFactors := hsub (Finset.mem_insert_self a s)
      have hss : s ⊆ k.primeFactors := (Finset.subset_insert a s).trans hsub
      have pa : a.Prime := (Nat.mem_primeFactors.mp ham).1
      have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
        apply Nat.Coprime.prod_right
        intro q hqs
        have pq : q.Prime := (Nat.mem_primeFactors.mp (hss hqs)).1
        exact ((Nat.coprime_primes pa pq).mpr (fun he => ha (he ▸ hqs))).pow 2 2
      rw [Finset.prod_insert ha]
      exact hcop.mul_dvd_of_dvd_of_dvd (hp.2 a pa (Nat.mem_primeFactors.mp ham).2.1) (ih hss)
  exact haux k.primeFactors (Finset.Subset.refl _)

private theorem rad_sq_le {k : ℕ} (hp : Powerful k) :
    (∏ p ∈ k.primeFactors, p) ^ 2 ≤ k :=
  Nat.le_of_dvd hp.1 (rad_sq_dvd hp)

private theorem prod_primes_ge_first {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∏ i ∈ Finset.range s.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ s, p := by
  have himg : s.image (domFn s) = (Finset.range s.card).image (Nat.nth Nat.Prime) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact domFn_mem_first hp
    · rw [Finset.card_image_of_injOn (domFn_injOn s),
        Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
        Finset.card_range]
  calc
    ∏ i ∈ Finset.range s.card, Nat.nth Nat.Prime i
      = ∏ x ∈ (Finset.range s.card).image (Nat.nth Nat.Prime), x :=
          (Finset.prod_image (f := fun x => x)
            (fun _ _ _ _ h => Nat.nth_injective Nat.infinite_setOfPred_prime h)).symm
    _ = ∏ x ∈ s.image (domFn s), x := by rw [himg]
    _ = ∏ p ∈ s, domFn s p := Finset.prod_image (domFn_injOn s)
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' fun p hp => domFn_le hs hp

private theorem card_six_ge {k : ℕ} (hp : Powerful k) (hr : 6 ≤ k.primeFactors.card) :
    901800900 ≤ k := by
  have hrad := prod_primes_ge_first (s := k.primeFactors)
    (fun p h => (Nat.mem_primeFactors.mp h).1)
  have hsub : Finset.range 6 ⊆ Finset.range k.primeFactors.card := Finset.range_mono hr
  have h6 : ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i = 30030 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      nth_prime_3, nth_prime_4, nth_prime_5]
    norm_num
  have hle : 30030 ≤ ∏ p ∈ k.primeFactors, p := by
    calc
      30030 = ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i := h6.symm
      _ ≤ ∏ i ∈ Finset.range k.primeFactors.card, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub
            (fun i _ _ => (Nat.prime_nth_prime i).pos)
      _ ≤ ∏ p ∈ k.primeFactors, p := hrad
  have hsq : 901800900 ≤ (∏ p ∈ k.primeFactors, p) ^ 2 := by nlinarith
  exact hsq.trans (rad_sq_le hp)

private theorem prod_three_primes_ge {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (hc : 3 ≤ s.card) :
    30 ≤ ∏ p ∈ s, p := by
  have hrad := prod_primes_ge_first hs
  have h3 : ∏ i ∈ Finset.range 3, Nat.nth Nat.Prime i = 30 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    norm_num
  calc
    30 = ∏ i ∈ Finset.range 3, Nat.nth Nat.Prime i := h3.symm
    _ ≤ ∏ i ∈ Finset.range s.card, Nat.nth Nat.Prime i :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hc)
          (fun i _ _ => (Nat.prime_nth_prime i).pos)
    _ ≤ ∏ p ∈ s, p := hrad

/-! Section E: Certified exclusion of all powerful numbers in (1000000, 20000000] -/

private def nodupB : List ℕ → Bool
  | [] => true
  | a :: as => !(as.contains a) && nodupB as

private theorem nodupB_sound : ∀ {l : List ℕ}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodupB_sound h.2⟩
    have hc : as.contains a = true := List.contains_iff_mem.mpr hm
    rw [hc] at h; cases h.1

private theorem list_prod_toFinset : ∀ {l : List ℕ}, l.Nodup → ∏ p ∈ l.toFinset, p = l.prod
  | [], _ => by simp
  | a :: as, h => by
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hn), List.prod_cons,
      list_prod_toFinset ht]

private def noDiv (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | f + 1 =>
    if Nat.blt n (d * d) then true
    else if n % d == 0 then false
    else noDiv n (d + 1) f

private theorem noDiv_sound (n d fuel : ℕ) (h : noDiv n d fuel = true)
    (hd : 2 ≤ d) (hf : n ≤ d + fuel) :
    ∀ x, d ≤ x → x * x ≤ n → ¬ x ∣ n := by
  induction fuel generalizing d with
  | zero => intro x hdx hx; nlinarith
  | succ f ih =>
    unfold noDiv at h
    by_cases hgt : n < d * d
    · intro x hdx hx; nlinarith
    · have hblt : Nat.blt n (d * d) = false :=
        Bool.eq_false_iff.mpr fun ht => hgt (Nat.blt_eq.mp ht)
      rw [hblt, if_neg Bool.false_ne_true] at h
      by_cases hmod : (n % d == 0) = true
      · rw [hmod, if_pos rfl] at h; cases h
      · have hmf : (n % d == 0) = false := Bool.eq_false_iff.mpr hmod
        rw [hmf, if_neg Bool.false_ne_true] at h
        intro x hdx hx
        by_cases hxe : x = d
        · subst hxe
          intro hdvd
          exact hmod (by simp [Nat.dvd_iff_mod_eq_zero.mp hdvd])
        · exact ih (d + 1) h (by omega) (by omega) x (by omega) hx

private theorem noDiv_complete (n d fuel : ℕ) (hn : n.Prime) (hd : 2 ≤ d) :
    noDiv n d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDiv
    by_cases hgt : n < d * d
    · rw [Nat.blt_eq.mpr hgt]; rfl
    · have hblt : Nat.blt n (d * d) = false :=
        Bool.eq_false_iff.mpr fun ht => hgt (Nat.blt_eq.mp ht)
      rw [hblt, if_neg Bool.false_ne_true]
      by_cases hmod : (n % d == 0) = true
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · nlinarith
      · have hmf : (n % d == 0) = false := Bool.eq_false_iff.mpr hmod
        rw [hmf, if_neg Bool.false_ne_true]
        exact ih (d + 1) (by omega)

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && noDiv n 2 n

private theorem isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  have hnd := noDiv_sound n 2 n h.2 (by decide) (by omega)
  refine Nat.prime_def_lt'.mpr ⟨h.1, fun m hm2 hmlt hdvd => ?_⟩
  by_cases hsq : m * m ≤ n
  · exact hnd m hm2 hsq hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hnd q hq2 hqsq ⟨m, by rw [hq, Nat.mul_comm]⟩

private theorem isPrimeB_complete {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hn.two_le, noDiv_complete n 2 n hn (by decide)⟩

private def stripOne (p : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | f + 1, t => if t % p == 0 then stripOne p f (t / p) else t

private theorem stripOne_dvd_factor (p f t : ℕ) (hp : p.Prime) :
    ∀ q, q.Prime → q ∣ t → q = p ∨ q ∣ stripOne p f t := by
  induction f generalizing t with
  | zero => intro _ _ hd; exact Or.inr hd
  | succ f ih =>
    intro q pq hd
    unfold stripOne
    split_ifs with hm
    · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hm)
      rw [hu, Nat.mul_div_cancel_left _ hp.pos]
      rw [hu] at hd
      rcases pq.dvd_mul.mp hd with hqp | hqu
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pq hp).mp hqp)
      · exact ih u q pq hqu
    · exact Or.inr hd

private def stripAll (f : ℕ) : List ℕ → ℕ → ℕ
  | [], t => t
  | p :: ps, t => stripAll f ps (stripOne p f t)

private theorem stripAll_eq_one_sub {f : ℕ} {ps : List ℕ} {t : ℕ}
    (hpr : ∀ p ∈ ps, p.Prime) (ht : 0 < t) (h1 : stripAll f ps t = 1) :
    t.primeFactors ⊆ ps.toFinset := by
  induction ps generalizing t with
  | nil =>
    simp only [stripAll] at h1
    subst h1; simp
  | cons p ps ih =>
    have pp : p.Prime := hpr p (by simp)
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hs_pos : 0 < stripOne p f t := by
      clear ih h1 hpr'
      induction f generalizing t with
      | zero => exact ht
      | succ f ihf =>
        unfold stripOne
        split_ifs with hm
        · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hm)
          rw [hu, Nat.mul_div_cancel_left _ pp.pos]
          exact ihf (by nlinarith)
        · exact ht
    have hsub := ih hpr' hs_pos h1
    intro q hq
    obtain ⟨pq, qd, _⟩ := Nat.mem_primeFactors.mp hq
    rcases stripOne_dvd_factor p f t pp q pq qd with rfl | hqs
    · simp
    · have := hsub (Nat.mem_primeFactors.mpr ⟨pq, hqs, by omega⟩)
      simp only [List.toFinset_cons, Finset.mem_insert]
      exact Or.inr this

private theorem exact_factors_of_check {ps : List ℕ} {t : ℕ}
    (ht : 0 < t) (hpr : ps.all isPrimeB = true)
    (hdvd : ps.all (fun q => t % q == 0) = true)
    (hstrip : stripAll 25 ps t = 1) :
    (∀ p ∈ ps, p.Prime) ∧ t.primeFactors = ps.toFinset := by
  have hp : ∀ p ∈ ps, p.Prime := fun p hm => isPrimeB_sound (List.all_eq_true.mp hpr p hm)
  refine ⟨hp, Finset.Subset.antisymm (stripAll_eq_one_sub hp ht hstrip) ?_⟩
  intro p hmem
  have hm : p ∈ ps := List.mem_toFinset.mp hmem
  have hmod : (t % p == 0) = true := List.all_eq_true.mp hdvd p hm
  exact Nat.mem_primeFactors.mpr ⟨hp p hm, Nat.dvd_of_mod_eq_zero (by simpa using hmod), by omega⟩

private def checkWit (psDesc : List ℕ) (e : ℕ × ℕ × List ℕ) : Bool :=
  let k := e.1
  let t := e.2.1
  let qs := e.2.2
  Nat.blt 0 t && Nat.blt t k && Nat.ble k 20000000 && nodupB qs &&
  qs.all isPrimeB &&
  qs.all (fun q => t % q == 0) &&
  (stripAll 25 qs t == 1) &&
  (csFast qs 25 t == csFast psDesc 25 k)

private theorem checkWit_sound {psDesc : List ℕ} {e : ℕ × ℕ × List ℕ}
    (hpr : ∀ p ∈ psDesc, p.Prime) (hnd : psDesc.Nodup)
    (hpf : e.1.primeFactors = psDesc.toFinset)
    (h : checkWit psDesc e = true) :
    ∃ t, 0 < t ∧ t < e.1 ∧ A010846 t = A010846 e.1 := by
  unfold checkWit at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨htp, hlt⟩, hkhi⟩, hndb⟩, hqpr⟩, hdvd⟩, hstrip⟩, hcs⟩
  have hqnd := nodupB_sound hndb
  obtain ⟨hqprim, hqpf⟩ := exact_factors_of_check htp hqpr hdvd hstrip
  refine ⟨e.2.1, htp, hlt, ?_⟩
  rw [← row_self_eq, hqpf, ← csFast_eq e.2.2 hqprim hqnd 25 e.2.1 (by omega), hcs,
    csFast_eq psDesc hpr hnd 25 e.1 (by omega), ← hpf, row_self_eq]

private def mulPowLoop (next : ℕ → Bool) (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, val =>
    if Nat.blt 20000000 val then true
    else next val && mulPowLoop next p f (val * p)

private theorem mulPowLoop_sound {next : ℕ → Bool} {p : ℕ} (hp : 2 ≤ p) :
    ∀ f val e, val * p ^ e ≤ 20000000 → e < f →
    mulPowLoop next p f val = true → next (val * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ he; omega
  | succ f ih =>
    intro val e hle he hloop
    unfold mulPowLoop at hloop
    have hvn : Nat.blt 20000000 val = false := by
      have : val ≤ val * p ^ e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      exact Bool.eq_false_iff.mpr fun ht => by have := Nat.blt_eq.mp ht; omega
    rw [hvn, if_neg Bool.false_ne_true, Bool.and_eq_true] at hloop
    cases e with
    | zero => simpa using hloop.1
    | succ e =>
      have hmul : val * p * p ^ e = val * p ^ (e + 1) := by rw [pow_succ']; ring
      rw [← hmul] at hle ⊢
      exact ih (val * p) e hle (by omega) hloop.2

private def walkCover (kCap : ℕ) (wsKeys : List ℕ) : List ℕ → ℕ → Bool
  | [], val => Nat.ble val kCap || wsKeys.contains val
  | p :: rest, val => mulPowLoop (walkCover kCap wsKeys rest) p 25 val

private theorem walkCover_sound {kCap : ℕ} {wsKeys : List ℕ}
    {rest : List ℕ} (hrest : ∀ p ∈ rest, 2 ≤ p) :
    ∀ (f : ℕ → ℕ) (val : ℕ), 1 ≤ val →
    val * (∏ p ∈ rest.toFinset, p ^ f p) ≤ 20000000 →
    rest.Nodup →
    walkCover kCap wsKeys rest val = true →
    (val * ∏ p ∈ rest.toFinset, p ^ f p ≤ kCap) ∨
      (val * ∏ p ∈ rest.toFinset, p ^ f p ∈ wsKeys) := by
  induction rest with
  | nil =>
    intro f val _ _ _ h
    simp only [walkCover, List.toFinset_nil, Finset.prod_empty, mul_one,
      Bool.or_eq_true, Nat.ble_eq, List.contains_iff_mem] at h ⊢
    exact h
  | cons p rs ih =>
    intro f val hv1 hle hnd h
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    have hp2 : 2 ≤ p := hrest p (by simp)
    have hprod_eq : ∏ q ∈ (p :: rs).toFinset, q ^ f q =
        p ^ f p * ∏ q ∈ rs.toFinset, q ^ f q := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnotin)]
    rw [hprod_eq, ← Nat.mul_assoc] at hle ⊢
    have hpe_le : val * p ^ f p ≤ 20000000 :=
      (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq =>
        pow_pos (by have := hrest q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq)); omega) _)).trans hle
    have hfp_lt : f p < 25 := by
      by_contra! hge
      have hp25 : 2 ^ 25 ≤ p ^ f p :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans (Nat.pow_le_pow_left hp2 _)
      have : 2 ^ 25 ≤ val * p ^ f p := hp25.trans (Nat.le_mul_of_pos_left _ hv1)
      have : 2 ^ 25 = 33554432 := by norm_num
      omega
    have hstep := mulPowLoop_sound hp2 25 val (f p) hpe_le hfp_lt h
    exact ih (fun q hq => hrest q (List.mem_cons_of_mem _ hq)) f (val * p ^ f p)
      (Nat.mul_pos hv1 (pow_pos (by omega) _)) hle hnd' hstep

private def checkOneTuple (entry : List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) : Bool :=
  let ps := entry.1
  let kCap := entry.2.1
  let ws := entry.2.2
  let psDesc := ps.reverse
  nodupB ps && ps.all isPrimeB &&
  Nat.ble kCap 20000000 &&
  Nat.ble (csFast psDesc 25 kCap) 1519 &&
  (kCap == 20000000 || walkCover kCap (ws.map Prod.fst) ps ((ps.prod) ^ 2)) &&
  ws.all (checkWit psDesc)

private theorem checkOneTuple_sound {entry : List ℕ × ℕ × List (ℕ × ℕ × List ℕ)}
    (h : checkOneTuple entry = true) {k : ℕ}
    (hp : Powerful k) (hhi : k ≤ 20000000)
    (hpf : k.primeFactors = entry.1.toFinset) (hn : 1519 < A010846 k) :
    ∃ t, 0 < t ∧ t < k ∧ A010846 t = A010846 k := by
  unfold checkOneTuple at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hndb, hpr⟩, hcap_hi⟩, hcap_rank⟩, hcov⟩, hwok⟩
  have hnd := nodupB_sound hndb
  have hprim : ∀ p ∈ entry.1, p.Prime := fun p hm => isPrimeB_sound (List.all_eq_true.mp hpr p hm)
  have hrev_nd : entry.1.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hrev_pr : ∀ p ∈ entry.1.reverse, p.Prime := fun p hm => hprim p (List.mem_reverse.mp hm)
  have hrev_pf : k.primeFactors = entry.1.reverse.toFinset := by
    simpa [List.toFinset_reverse] using hpf
  have hcap_le_1519 : (row k.primeFactors entry.2.1).card ≤ 1519 := by
    have := csFast_eq entry.1.reverse hrev_pr hrev_nd 25 entry.2.1 (by omega)
    rw [← hrev_pf] at this; omega
  have hgt_cap : entry.2.1 < k := by
    by_contra! hle
    have : A010846 k ≤ (row k.primeFactors entry.2.1).card := by
      rw [← row_self_eq]; exact Finset.card_le_card (row_mono hle)
    omega
  rcases hcov with hfull | hwalk
  · omega
  · have hrad_eq : entry.1.prod = ∏ p ∈ k.primeFactors, p := by
      rw [hpf, list_prod_toFinset hnd]
    have hdvd : (entry.1.prod) ^ 2 ∣ k := hrad_eq ▸ rad_sq_dvd hp
    obtain ⟨w, hw⟩ := hdvd
    have hwpos : 0 < w := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hw; omega
    have hwsub : w.primeFactors ⊆ k.primeFactors :=
      Nat.primeFactors_mono ⟨(entry.1.prod) ^ 2, by rw [hw, Nat.mul_comm]⟩ (by omega)
    have hweq : ∏ p ∈ entry.1.toFinset, p ^ w.factorization p = w := by
      rw [← hpf]; exact prod_pow_factorization_eq (by omega) hwsub
    have hkeq : (entry.1.prod) ^ 2 * ∏ p ∈ entry.1.toFinset, p ^ w.factorization p = k := by
      rw [hweq, ← hw]
    have hpos_rad : 1 ≤ (entry.1.prod) ^ 2 :=
      pow_pos (List.prod_pos fun p hm => (hprim p hm).pos) 2
    rcases walkCover_sound (fun p hm => (hprim p hm).two_le)
      w.factorization ((entry.1.prod) ^ 2) hpos_rad (hkeq ▸ hhi) hnd hwalk with hle | hmem
    · rw [hkeq] at hle; omega
    · rw [hkeq] at hmem
      obtain ⟨e, hemem, hefst⟩ := List.mem_map.mp hmem
      have hchk := List.all_eq_true.mp hwok e hemem
      have hepf : e.1.primeFactors = entry.1.reverse.toFinset := by rw [hefst]; exact hrev_pf
      obtain ⟨t, tp, tl, tr⟩ := checkWit_sound hrev_pr hrev_nd hepf hchk
      rw [hefst] at tl tr
      exact ⟨t, tp, tl, tr⟩

private def primes149 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private theorem mem_primes149 {p : ℕ} (hp : p.Prime) (hle : p ≤ 149) : p ∈ primes149 := by
  have hcheck : (List.range 150).all (fun n => !(isPrimeB n) || (n ∈ primes149)) = true := by
    decide +kernel
  have hn := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  rw [isPrimeB_complete hp] at hn
  simpa using hn

private def enumTuples (maxProd : ℕ) : List ℕ → ℕ → List ℕ → List (List ℕ)
  | [], _, chosen => if 4 ≤ chosen.length then [chosen.reverse] else []
  | p :: ps, prod, chosen =>
    (if prod * p ≤ maxProd then enumTuples maxProd ps (prod * p) (p :: chosen) else []) ++
      enumTuples maxProd ps prod chosen

private theorem mem_enumTuples' (maxProd : ℕ) :
    ∀ (pool : List ℕ) (prod : ℕ) (chosen want : List ℕ),
    want.Sublist pool →
    (∀ q ∈ want, 1 ≤ q) →
    prod * want.prod ≤ maxProd →
    4 ≤ chosen.length + want.length →
    chosen.reverse ++ want ∈ enumTuples maxProd pool prod chosen := by
  intro pool
  induction pool with
  | nil =>
    intro prod chosen want hsub _ _ hlen
    cases hsub
    simp only [enumTuples, List.length_nil, add_zero] at hlen ⊢
    rw [if_pos hlen]; simp
  | cons p ps ih =>
    intro prod chosen want hsub hpos hprod hlen
    unfold enumTuples
    cases hsub with
    | cons _ hsub' =>
      exact List.mem_append_right _ (ih prod chosen want hsub' hpos hprod hlen)
    | cons_cons _ hsub' =>
      rename_i w
      apply List.mem_append_left
      have hwpos : 1 ≤ w.prod := List.prod_pos (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      simp only [List.prod_cons] at hprod
      have hpp : prod * p ≤ maxProd := by nlinarith
      rw [if_pos hpp]
      have hrec := ih (prod * p) (p :: chosen) w hsub'
        (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
        (by linarith)
        (by simp only [List.length_cons] at hlen ⊢; omega)
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem sublist_of_sorted_subset :
    ∀ (l1 l2 : List ℕ), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x ∈ l1, x ∈ l2) → l1.Sublist l2 := by
  intro l1 l2
  induction l2 generalizing l1 with
  | nil =>
    intro h1 _ hsub
    cases l1 with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact False.elim (List.not_mem_nil (hsub a (by simp)))
  | cons b bs ih =>
    intro h1 h2 hsub
    cases l1 with
    | nil => exact List.nil_sublist _
    | cons a as =>
      obtain ⟨hpa, h1'⟩ := List.pairwise_cons.mp h1
      obtain ⟨hpb, h2'⟩ := List.pairwise_cons.mp h2
      have ham : a ∈ b :: bs := hsub a (by simp)
      rcases List.mem_cons.mp ham with rfl | habs
      · refine List.Sublist.cons_cons a (ih as h1' h2' fun x hx => ?_)
        have hxmem := hsub x (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hxmem with rfl | hxb
        · exact False.elim (Nat.lt_irrefl _ (hpa x hx))
        · exact hxb
      · refine List.Sublist.cons b (ih (a :: as) h1 h2' fun x hx => ?_)
        have hxmem := hsub x hx
        rcases List.mem_cons.mp hxmem with hx_eq | hxb
        · have hba : b < a := hpb a habs
          rw [hx_eq] at hx
          rcases List.mem_cons.mp hx with hbeq | hxa
          · exact False.elim (Nat.lt_irrefl _ (hbeq ▸ hba))
          · exact False.elim (Nat.lt_asymm hba (hpa b hxa))
        · exact hxb

private def chunk0 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 7, 11], 0, [(5336100, 2109030, [83, 11, 7, 5, 3, 2]), (10672200, 6717480, [727, 11, 7, 5, 3, 2]), (16008300, 12748890, [5519, 11, 7, 5, 3, 2])]),
  ([2, 3, 5, 7, 13], 0, [(7452900, 4682370, [2027, 11, 7, 5, 3, 2]), (14905800, 12298440, [11, 7, 5, 3, 2])]),
  ([2, 3, 5, 7, 17], 0, [(12744900, 7308210, [2677, 13, 7, 5, 3, 2])]),
  ([2, 3, 5, 7, 19], 0, [(15920100, 6287820, [1361, 11, 7, 5, 3, 2])])]

private def chunk1 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 7], 1984500, [(2116800, 1609860, [3833, 7, 5, 3, 2]), (2160900, 1789410, [8521, 7, 5, 3, 2]), (2205000, 1820490, [8669, 7, 5, 3, 2]), (2381400, 231000, [11, 7, 5, 3, 2]), (2469600, 273000, [13, 7, 5, 3, 2]), (2646000, 2189670, [10427, 7, 5, 3, 2]), (2778300, 2322390, [11059, 7, 5, 3, 2]), (2822400, 2170140, [5167, 7, 5, 3, 2]), (3087000, 2376780, [5659, 7, 5, 3, 2]), (3175200, 2648310, [12611, 7, 5, 3, 2]), (3307500, 295680, [11, 7, 5, 3, 2]), (3528000, 2742180, [6529, 7, 5, 3, 2]), (3572100, 2771580, [6599, 7, 5, 3, 2]), (3704400, 3110730, [14813, 7, 5, 3, 2]), (3969000, 3330390, [15859, 7, 5, 3, 2]), (4233600, 3576090, [17029, 7, 5, 3, 2]), (4321800, 3674370, [17497, 7, 5, 3, 2]), (4410000, 3748710, [17851, 7, 5, 3, 2]), (4630500, 3659460, [8713, 7, 5, 3, 2]), (4762800, 4033470, [19207, 7, 5, 3, 2]), (4939200, 4195590, [19979, 7, 5, 3, 2]), (5292000, 4152540, [9887, 7, 5, 3, 2]), (5512500, 496860, [13, 7, 5, 3, 2]), (5556600, 4410420, [10501, 7, 5, 3, 2]), (5644800, 4800390, [22859, 7, 5, 3, 2]), (5953500, 452760, [11, 7, 5, 3, 2]), (6174000, 4913580, [11699, 7, 5, 3, 2]), (6350400, 5406870, [25747, 7, 5, 3, 2]), (6482700, 5545470, [26407, 7, 5, 3, 2]), (6615000, 5309220, [12641, 7, 5, 3, 2]), (7056000, 6041910, [28771, 7, 5, 3, 2]), (7144200, 6125070, [29167, 7, 5, 3, 2]), (7408800, 6314910, [30071, 7, 5, 3, 2]), (7717500, 6608490, [31469, 7, 5, 3, 2]), (7938000, 6806730, [32413, 7, 5, 3, 2]), (8334900, 7173390, [34159, 7, 5, 3, 2]), (8467200, 7342230, [34963, 7, 5, 3, 2]), (8643600, 7462770, [35537, 7, 5, 3, 2]), (8820000, 7562310, [36011, 7, 5, 3, 2]), (9261000, 7978530, [37993, 7, 5, 3, 2]), (9525600, 635250, [11, 7, 5, 3, 2]), (9878400, 8504790, [40499, 7, 5, 3, 2]), (9922500, 8585430, [40883, 7, 5, 3, 2]), (10584000, 9131010, [43481, 7, 5, 3, 2]), (10716300, 693000, [11, 7, 5, 3, 2]), (10804500, 9401910, [44771, 7, 5, 3, 2]), (11025000, 9566130, [45553, 7, 5, 3, 2]), (11113200, 711480, [11, 7, 5, 3, 2]), (11289600, 9730770, [46337, 7, 5, 3, 2]), (11907000, 10367490, [49369, 7, 5, 3, 2]), (12348000, 10035060, [23893, 7, 5, 3, 2]), (12700800, 10460940, [24907, 7, 5, 3, 2]), (12965400, 10628940, [25307, 7, 5, 3, 2]), (13230000, 808500, [11, 7, 5, 3, 2]), (13891500, 838530, [11, 7, 5, 3, 2]), (14112000, 993720, [13, 7, 5, 3, 2]), (14288400, 11697420, [27851, 7, 5, 3, 2]), (14817600, 11688390, [18553, 7, 5, 3, 2]), (15126300, 12481140, [29717, 7, 5, 3, 2]), (15435000, 905520, [11, 7, 5, 3, 2]), (15876000, 12960780, [30859, 7, 5, 3, 2]), (16537500, 13693260, [32603, 7, 5, 3, 2]), (16669800, 13768860, [32783, 7, 5, 3, 2]), (16934400, 1135680, [13, 7, 5, 3, 2]), (17287200, 14253540, [33937, 7, 5, 3, 2]), (17640000, 14648340, [34877, 7, 5, 3, 2]), (17860500, 14759220, [35141, 7, 5, 3, 2]), (18522000, 15216180, [36229, 7, 5, 3, 2]), (19051200, 15747060, [37493, 7, 5, 3, 2]), (19448100, 16107420, [38351, 7, 5, 3, 2]), (19756800, 16387980, [39019, 7, 5, 3, 2]), (19845000, 16467780, [39209, 7, 5, 3, 2])])]

private def chunk2 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 11, 13], 0, [(18404100, 8085000, [11, 7, 5, 3, 2])])]

private def chunk3 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 11], 3920400, [(4356000, 1778070, [8467, 7, 5, 3, 2]), (4791600, 228690, [11, 7, 5, 3, 2]), (4900500, 1994370, [9497, 7, 5, 3, 2]), (5227200, 2540160, [7, 5, 3, 2]), (5445000, 249480, [11, 7, 5, 3, 2]), (5880600, 2376570, [11317, 7, 5, 3, 2]), (5989500, 2434530, [11593, 7, 5, 3, 2]), (6534000, 2634870, [12547, 7, 5, 3, 2]), (6969600, 2791110, [13291, 7, 5, 3, 2]), (7187400, 2890230, [13763, 7, 5, 3, 2]), (7840800, 3763200, [7, 5, 3, 2]), (8167500, 3279990, [15619, 7, 5, 3, 2]), (8712000, 3507630, [16703, 7, 5, 3, 2]), (8820900, 4200000, [7, 5, 3, 2]), (9583200, 4537890, [7, 5, 3, 2]), (9801000, 3933510, [18731, 7, 5, 3, 2]), (10454400, 4149390, [19759, 7, 5, 3, 2]), (10781100, 4290510, [20431, 7, 5, 3, 2]), (10890000, 4339230, [20663, 7, 5, 3, 2]), (11761200, 5511240, [7, 5, 3, 2]), (11979000, 4789470, [22807, 7, 5, 3, 2]), (13068000, 5232990, [24919, 7, 5, 3, 2]), (13176900, 6174000, [7, 5, 3, 2]), (13612500, 5392590, [25679, 7, 5, 3, 2]), (13939200, 6431250, [7, 5, 3, 2]), (14374800, 5685330, [27073, 7, 5, 3, 2]), (14701500, 498960, [11, 7, 5, 3, 2]), (15681600, 519750, [11, 7, 5, 3, 2]), (16335000, 7526400, [7, 5, 3, 2]), (17424000, 559020, [11, 7, 5, 3, 2]), (17641800, 565950, [11, 7, 5, 3, 2]), (17968500, 668850, [13, 7, 5, 3, 2]), (19166400, 7528710, [35851, 7, 5, 3, 2]), (19602000, 609840, [11, 7, 5, 3, 2])])]

private def chunk4 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 13], 4867200, [(5475600, 245700, [13, 7, 5, 3, 2]), (5931900, 2315250, [7, 5, 3, 2]), (6084000, 1712970, [2719, 7, 5, 3, 2]), (6844500, 249480, [11, 7, 5, 3, 2]), (7300800, 2343390, [11159, 7, 5, 3, 2]), (7605000, 2940000, [7, 5, 3, 2]), (7909200, 3025260, [7, 5, 3, 2]), (8213400, 2444820, [5821, 7, 5, 3, 2]), (9126000, 3457440, [7, 5, 3, 2]), (9734400, 3675000, [7, 5, 3, 2]), (9886500, 3146430, [14983, 7, 5, 3, 2]), (10951200, 3476130, [16553, 7, 5, 3, 2]), (11407500, 4252500, [7, 5, 3, 2]), (11863800, 3760890, [17909, 7, 5, 3, 2]), (12168000, 9504000, [11, 5, 3, 2]), (12320100, 9622800, [11, 5, 3, 2]), (13689000, 5042100, [7, 5, 3, 2]), (14601600, 4582410, [21821, 7, 5, 3, 2]), (15210000, 4731510, [22531, 7, 5, 3, 2]), (15818400, 12375000, [11, 5, 3, 2]), (16426800, 5071710, [24151, 7, 5, 3, 2]), (17795700, 6431250, [7, 5, 3, 2]), (18252000, 6585600, [7, 5, 3, 2]), (19012500, 6881280, [7, 5, 3, 2]), (19468800, 6001590, [28579, 7, 5, 3, 2]), (19773000, 5457690, [8663, 7, 5, 3, 2])])]

private def chunk5 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 17], 7022700, [(7803000, 1785210, [8501, 7, 5, 3, 2]), (8323200, 1917930, [9133, 7, 5, 3, 2]), (8843400, 2449440, [7, 5, 3, 2]), (9363600, 242550, [11, 7, 5, 3, 2]), (10404000, 2822400, [7, 5, 3, 2]), (11704500, 8213400, [13, 5, 3, 2]), (12484800, 295680, [11, 7, 5, 3, 2]), (13005000, 304920, [11, 7, 5, 3, 2]), (13265100, 3528000, [7, 5, 3, 2]), (14045400, 9856080, [13, 5, 3, 2]), (15606000, 8553600, [11, 5, 3, 2]), (16646400, 3672690, [17489, 7, 5, 3, 2]), (17686800, 9663060, [11, 5, 3, 2]), (18727200, 10137600, [11, 5, 3, 2]), (19507500, 10585080, [11, 5, 3, 2])])]

private def chunk6 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 19], 8122500, [(8772300, 245700, [13, 7, 5, 3, 2]), (9747000, 6084000, [13, 5, 3, 2]), (10396800, 1930740, [4597, 7, 5, 3, 2]), (11696400, 258720, [11, 7, 5, 3, 2]), (12346200, 2940000, [7, 5, 3, 2]), (12996000, 277200, [11, 7, 5, 3, 2]), (14620500, 2861670, [13627, 7, 5, 3, 2]), (15595200, 3628800, [7, 5, 3, 2]), (16245000, 3153570, [15017, 7, 5, 3, 2]), (17544600, 3371970, [16057, 7, 5, 3, 2]), (18519300, 3293220, [7841, 7, 5, 3, 2]), (19494000, 4410000, [7, 5, 3, 2])])]

private def chunk7 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 23], 9522000, [(10950300, 248430, [13, 7, 5, 3, 2]), (11426400, 2257920, [7, 5, 3, 2]), (11902500, 4752000, [11, 5, 3, 2]), (12854700, 2500470, [7, 5, 3, 2]), (14283000, 2116380, [5039, 7, 5, 3, 2]), (15235200, 2940000, [7, 5, 3, 2]), (17139600, 6682500, [11, 5, 3, 2]), (19044000, 7425000, [11, 5, 3, 2])]),
  ([2, 3, 5, 29], 12110400, [(13624200, 4312440, [11, 5, 3, 2]), (15138000, 226380, [11, 7, 5, 3, 2]), (18165600, 2289630, [10903, 7, 5, 3, 2]), (18922500, 2360190, [11239, 7, 5, 3, 2])])]

private def chunk8 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 31], 13838400, [(15568200, 1875090, [8929, 7, 5, 3, 2]), (17298000, 6389760, [13, 5, 3, 2])]),
  ([2, 3, 5, 37], 14785200, [(18481500, 2268000, [7, 5, 3, 2]), (19713600, 4900500, [11, 5, 3, 2])]),
  ([2, 3, 5, 41], 18154800, []),
  ([2, 3, 5, 43], 16641000, [(19969200, 245700, [13, 7, 5, 3, 2])]),
  ([2, 3, 5, 47], 20000000, []),
  ([2, 3, 5, 53], 20000000, []),
  ([2, 3, 5, 59], 20000000, []),
  ([2, 3, 5, 61], 20000000, []),
  ([2, 3, 5, 67], 20000000, []),
  ([2, 3, 5, 71], 20000000, []),
  ([2, 3, 5, 73], 20000000, []),
  ([2, 3, 5, 79], 20000000, []),
  ([2, 3, 5, 83], 20000000, []),
  ([2, 3, 5, 89], 20000000, []),
  ([2, 3, 5, 97], 20000000, []),
  ([2, 3, 5, 101], 20000000, []),
  ([2, 3, 5, 103], 20000000, []),
  ([2, 3, 5, 107], 20000000, []),
  ([2, 3, 5, 109], 20000000, []),
  ([2, 3, 5, 113], 20000000, [])]

private def chunk9 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 5, 127], 20000000, []),
  ([2, 3, 5, 131], 20000000, []),
  ([2, 3, 5, 137], 20000000, []),
  ([2, 3, 5, 139], 20000000, []),
  ([2, 3, 5, 149], 20000000, [])]

private def chunk10 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 7, 11], 7683984, [(8964648, 4356000, [11, 5, 3, 2]), (9391536, 4537500, [11, 5, 3, 2]), (10245312, 4950000, [11, 5, 3, 2]), (10458756, 2064930, [9833, 7, 5, 3, 2]), (11525976, 2076060, [4943, 7, 5, 3, 2]), (11952864, 5773680, [11, 5, 3, 2]), (13446972, 2598330, [12373, 7, 5, 3, 2]), (13660416, 3175200, [7, 5, 3, 2]), (14087304, 288750, [11, 7, 5, 3, 2]), (15367968, 2946930, [14033, 7, 5, 3, 2]), (16435188, 9886500, [13, 5, 3, 2]), (17288964, 10383360, [13, 5, 3, 2]), (17929296, 339570, [11, 7, 5, 3, 2]), (18783072, 3534090, [16829, 7, 5, 3, 2])])]

private def chunk11 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 7, 13], 10732176, [(11626524, 1812090, [8629, 7, 5, 3, 2]), (12520872, 4752000, [11, 5, 3, 2]), (14309568, 2625000, [7, 5, 3, 2]), (14607684, 2079420, [4951, 7, 5, 3, 2]), (15502032, 2822400, [7, 5, 3, 2]), (16098264, 2940000, [7, 5, 3, 2]), (16694496, 3010560, [7, 5, 3, 2]), (18781308, 341250, [13, 7, 5, 3, 2]), (19079424, 343980, [13, 7, 5, 3, 2])]),
  ([2, 3, 7, 17], 14274288, [(16313472, 2143260, [7, 5, 3, 2]), (17333064, 5850000, [13, 5, 3, 2]), (18352656, 231000, [11, 7, 5, 3, 2])]),
  ([2, 3, 7, 19], 17830512, []),
  ([2, 3, 7, 23], 20000000, []),
  ([2, 3, 7, 29], 20000000, []),
  ([2, 3, 7, 31], 20000000, [])]

private def chunk12 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 7, 37], 20000000, []),
  ([2, 3, 7, 41], 20000000, []),
  ([2, 3, 7, 43], 20000000, []),
  ([2, 3, 7, 47], 20000000, []),
  ([2, 3, 7, 53], 20000000, []),
  ([2, 3, 7, 59], 20000000, []),
  ([2, 3, 7, 61], 20000000, []),
  ([2, 3, 7, 67], 20000000, []),
  ([2, 3, 7, 71], 20000000, []),
  ([2, 3, 7, 73], 20000000, []),
  ([2, 3, 7, 79], 20000000, []),
  ([2, 3, 7, 83], 20000000, []),
  ([2, 3, 7, 89], 20000000, []),
  ([2, 3, 7, 97], 20000000, []),
  ([2, 3, 7, 101], 20000000, []),
  ([2, 3, 7, 103], 20000000, []),
  ([2, 3, 11, 13], 20000000, []),
  ([2, 3, 11, 17], 20000000, []),
  ([2, 3, 11, 19], 20000000, []),
  ([2, 3, 11, 23], 20000000, []),
  ([2, 3, 11, 29], 20000000, []),
  ([2, 3, 11, 31], 20000000, []),
  ([2, 3, 11, 37], 20000000, []),
  ([2, 3, 11, 41], 20000000, []),
  ([2, 3, 11, 43], 20000000, []),
  ([2, 3, 11, 47], 20000000, []),
  ([2, 3, 11, 53], 20000000, []),
  ([2, 3, 11, 59], 20000000, []),
  ([2, 3, 11, 61], 20000000, []),
  ([2, 3, 11, 67], 20000000, [])]

private def chunk13 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 3, 13, 17], 20000000, []),
  ([2, 3, 13, 19], 20000000, []),
  ([2, 3, 13, 23], 20000000, []),
  ([2, 3, 13, 29], 20000000, []),
  ([2, 3, 13, 31], 20000000, []),
  ([2, 3, 13, 37], 20000000, []),
  ([2, 3, 13, 41], 20000000, []),
  ([2, 3, 13, 43], 20000000, []),
  ([2, 3, 13, 47], 20000000, []),
  ([2, 3, 13, 53], 20000000, []),
  ([2, 3, 17, 19], 20000000, []),
  ([2, 3, 17, 23], 20000000, []),
  ([2, 3, 17, 29], 20000000, []),
  ([2, 3, 17, 31], 20000000, []),
  ([2, 3, 17, 37], 20000000, []),
  ([2, 3, 17, 41], 20000000, []),
  ([2, 3, 17, 43], 20000000, []),
  ([2, 3, 19, 23], 20000000, []),
  ([2, 3, 19, 29], 20000000, []),
  ([2, 3, 19, 31], 20000000, []),
  ([2, 3, 19, 37], 20000000, []),
  ([2, 3, 23, 29], 20000000, []),
  ([2, 3, 23, 31], 20000000, []),
  ([2, 5, 7, 11], 20000000, []),
  ([2, 5, 7, 13], 20000000, []),
  ([2, 5, 7, 17], 20000000, []),
  ([2, 5, 7, 19], 20000000, []),
  ([2, 5, 7, 23], 20000000, []),
  ([2, 5, 7, 29], 20000000, []),
  ([2, 5, 7, 31], 20000000, [])]

private def chunk14 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([2, 5, 7, 37], 20000000, []),
  ([2, 5, 7, 41], 20000000, []),
  ([2, 5, 7, 43], 20000000, []),
  ([2, 5, 7, 47], 20000000, []),
  ([2, 5, 7, 53], 20000000, []),
  ([2, 5, 7, 59], 20000000, []),
  ([2, 5, 7, 61], 20000000, []),
  ([2, 5, 11, 13], 20000000, []),
  ([2, 5, 11, 17], 20000000, []),
  ([2, 5, 11, 19], 20000000, []),
  ([2, 5, 11, 23], 20000000, []),
  ([2, 5, 11, 29], 20000000, []),
  ([2, 5, 11, 31], 20000000, []),
  ([2, 5, 11, 37], 20000000, []),
  ([2, 5, 13, 17], 20000000, []),
  ([2, 5, 13, 19], 20000000, []),
  ([2, 5, 13, 23], 20000000, []),
  ([2, 5, 13, 29], 20000000, []),
  ([2, 5, 13, 31], 20000000, []),
  ([2, 5, 17, 19], 20000000, []),
  ([2, 5, 17, 23], 20000000, []),
  ([2, 5, 19, 23], 20000000, []),
  ([2, 7, 11, 13], 20000000, []),
  ([2, 7, 11, 17], 20000000, []),
  ([2, 7, 11, 19], 20000000, []),
  ([2, 7, 11, 23], 20000000, []),
  ([2, 7, 11, 29], 20000000, []),
  ([2, 7, 13, 17], 20000000, []),
  ([2, 7, 13, 19], 20000000, []),
  ([2, 7, 13, 23], 20000000, [])]

private def chunk15 : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) := [
  ([3, 5, 7, 11], 20000000, []),
  ([3, 5, 7, 13], 20000000, []),
  ([3, 5, 7, 17], 20000000, []),
  ([3, 5, 7, 19], 20000000, []),
  ([3, 5, 7, 23], 20000000, []),
  ([3, 5, 7, 29], 20000000, []),
  ([3, 5, 7, 31], 20000000, []),
  ([3, 5, 7, 37], 20000000, []),
  ([3, 5, 7, 41], 20000000, []),
  ([3, 5, 11, 13], 20000000, []),
  ([3, 5, 11, 17], 20000000, []),
  ([3, 5, 11, 19], 20000000, []),
  ([3, 5, 11, 23], 20000000, []),
  ([3, 5, 13, 17], 20000000, []),
  ([3, 5, 13, 19], 20000000, []),
  ([3, 7, 11, 13], 20000000, []),
  ([3, 7, 11, 17], 20000000, []),
  ([3, 7, 11, 19], 20000000, [])]

private def allTuples : List (List ℕ × ℕ × List (ℕ × ℕ × List ℕ)) :=
  chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7 ++ (chunk8 ++ (chunk9 ++ (chunk10 ++ (chunk11 ++ (chunk12 ++ (chunk13 ++ (chunk14 ++ (chunk15)))))))))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem enumTuples_eq_allTuples :
    enumTuples 4472 primes149 1 [] = allTuples.map Prod.fst := by decide +kernel

private theorem all_app {α : Type*} {p : α → Bool} {l1 l2 : List α}
    (h1 : l1.all p = true) (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  rw [List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk0 : chunk0.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk1 : chunk1.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk2 : chunk2.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk3 : chunk3.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk4 : chunk4.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk5 : chunk5.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk6 : chunk6.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk7 : chunk7.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk8 : chunk8.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk9 : chunk9.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk10 : chunk10.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk11 : chunk11.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk12 : chunk12.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk13 : chunk13.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk14 : chunk14.all checkOneTuple = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem chunkOk15 : chunk15.all checkOneTuple = true := by decide +kernel

private theorem allTuples_ok : allTuples.all checkOneTuple = true := by
  unfold allTuples
  exact all_app chunkOk0 (all_app chunkOk1 (all_app chunkOk2 (all_app chunkOk3 (all_app chunkOk4 (all_app chunkOk5 (all_app chunkOk6 (all_app chunkOk7 (all_app chunkOk8 (all_app chunkOk9 (all_app chunkOk10 (all_app chunkOk11 (all_app chunkOk12 (all_app chunkOk13 (all_app chunkOk14 (chunkOk15)))))))))))))))

private theorem card_ge_four_gt_20m {k : ℕ} (hp : Powerful k)
    (hhi : k ≤ 20000000)
    (hr : 4 ≤ k.primeFactors.card) (hn : 1519 < A010846 k) :
    ∃ t, 0 < t ∧ t < k ∧ A010846 t = A010846 k := by
  have hrad_sq : (∏ p ∈ k.primeFactors, p) ^ 2 ≤ 20000000 := (rad_sq_le hp).trans hhi
  have hrad_le : ∏ p ∈ k.primeFactors, p ≤ 4472 := by
    by_contra! hgt
    have : 4473 * 4473 ≤ (∏ p ∈ k.primeFactors, p) ^ 2 := by nlinarith
    omega
  have hprime_le : ∀ p ∈ k.primeFactors, p ≤ 149 := by
    intro p hpm
    have hcard_er : 3 ≤ (k.primeFactors.erase p).card := by
      have := Finset.card_erase_add_one hpm; omega
    have h30 : 30 ≤ ∏ q ∈ k.primeFactors.erase p, q :=
      prod_three_primes_ge (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1)
        hcard_er
    have hmul : p * (∏ q ∈ k.primeFactors.erase p, q) = ∏ q ∈ k.primeFactors, q :=
      Finset.mul_prod_erase k.primeFactors (fun q => q) hpm
    nlinarith
  let want := k.primeFactors.sort (· ≤ ·)
  have hwant_mem : ∀ p, p ∈ want ↔ p ∈ k.primeFactors := fun p => Finset.mem_sort (· ≤ ·)
  have hwant_nd : want.Nodup := Finset.sort_nodup (r := (· ≤ ·)) k.primeFactors
  have hwant_pw : want.Pairwise (· < ·) :=
    ((Finset.pairwise_sort k.primeFactors (· ≤ ·)).and hwant_nd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hprimes_pw : primes149.Pairwise (· < ·) := by decide +kernel
  have hsub : want.Sublist primes149 :=
    sublist_of_sorted_subset want primes149 hwant_pw hprimes_pw fun p hp =>
      mem_primes149 (Nat.mem_primeFactors.mp ((hwant_mem p).mp hp)).1
        (hprime_le p ((hwant_mem p).mp hp))
  have hwant_prod : want.prod = ∏ p ∈ k.primeFactors, p := by
    rw [← list_prod_toFinset hwant_nd]
    congr 1; ext p; exact List.mem_toFinset.trans (hwant_mem p)
  have hwant_len : 4 ≤ want.length := by
    rw [Finset.length_sort]; exact hr
  have hmem_enum : want ∈ enumTuples 4472 primes149 1 [] := by
    simpa using mem_enumTuples' 4472 primes149 1 [] want hsub
      (fun q hq => (Nat.mem_primeFactors.mp ((hwant_mem q).mp hq)).1.pos)
      (by rw [one_mul, hwant_prod]; exact hrad_le)
      (by simpa using hwant_len)
  rw [enumTuples_eq_allTuples] at hmem_enum
  obtain ⟨entry, hentry, hfst⟩ := List.mem_map.mp hmem_enum
  have hok : checkOneTuple entry = true := List.all_eq_true.mp allTuples_ok entry hentry
  have hpf_eq : k.primeFactors = entry.1.toFinset := by
    rw [hfst]; ext p; exact (hwant_mem p).symm.trans List.mem_toFinset.symm
  exact checkOneTuple_sound hok hp hhi hpf_eq hn

/-! Section F: Tightened eligibility, 4-way split, and reduction theorem -/

private def elig (n k : ℕ) : Prop :=
  1519 < n ∧ 20000000 < k ∧ Powerful k ∧ (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) ∧ A010846 k = n ∧
  (k.primeFactors.card = 2 → 2 ^ 68 < k ∧ 3 * n ≤ (Nat.log 2 k + 3) ^ 2) ∧
  (k.primeFactors.card = 3 → 955514880 ≤ k ∧ 18 * n ≤ (Nat.log 2 k + 4) ^ 3) ∧
  (k.primeFactors.card = 4 → 180 * n ≤ (Nat.log 2 k + 6) ^ 4) ∧
  (6 ≤ k.primeFactors.card → 901800900 ≤ k) ∧
  (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ f : ℕ → ℕ,
    (∀ p ∈ k.primeFactors, f p ∈ P) → Set.InjOn f k.primeFactors →
    (∀ p ∈ k.primeFactors, f p ≤ p) →
    ((∃ p ∈ k.primeFactors, f p < p) ∨ ∃ q ∈ P, (∀ p ∈ k.primeFactors, f p ≠ q) ∧ q < k) →
    smoothObstruct P n)

private theorem elig_or_beaten {n k : ℕ}
    (hn : 1519 < n) (hk : 1000000 < k) (hp : Powerful k)
    (hnp : ¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) (hr : A010846 k = n) :
    (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ elig n k := by
  by_cases hbeat : ∃ t, 0 < t ∧ t < k ∧ A010846 t = n
  · exact Or.inl hbeat
  right
  push Not at hbeat
  have hrc : 2 ≤ k.primeFactors.card := card_primeFactors_ge_two (by omega) hnp
  have hgt20m : 20000000 < k := by
    by_contra! hle
    by_cases h2 : k.primeFactors.card = 2
    · have := card_two_gt h2 (hr.symm ▸ hn)
      have : (2 : ℕ) ^ 68 > 20000000 := by norm_num
      omega
    · by_cases h3 : k.primeFactors.card = 3
      · have := card_three_ge h3 (hr.symm ▸ hn); omega
      · obtain ⟨t, tp, tl, tr⟩ := card_ge_four_gt_20m hp hle (by omega) (hr.symm ▸ hn)
        exact hbeat t tp tl (tr.trans hr)
  refine ⟨hn, hgt20m, hp, hnp, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    refine ⟨card_two_gt h2 (hr.symm ▸ hn), ?_⟩
    rw [← hr]
    exact (Nat.mul_le_mul_left 3 (rank_le_firstPrimes h2 firstPrimes_2)).trans row23_poly_bound
  · intro h3
    refine ⟨card_three_ge h3 (hr.symm ▸ hn), ?_⟩
    rw [← hr]
    exact (Nat.mul_le_mul_left 18 (rank_le_firstPrimes h3 firstPrimes_3)).trans row235_poly_bound
  · intro h4
    rw [← hr]
    exact (Nat.mul_le_mul_left 180 (rank_le_firstPrimes h4 firstPrimes_4)).trans row2357_poly_bound
  · intro h6
    exact card_six_ge hp h6
  · intro P hP f hfm hfj hfl hstrict
    have hle : n ≤ (row P (k - 1)).card := by
      rw [← hr]
      rcases hstrict with hdrop | hextra
      · exact smooth_map_lt_of_drop (by omega) hP hfm hfj hfl hdrop
      · exact smooth_map_lt_of_extra (by omega) hP hfm hfj hfl hextra
    exact smooth_obstruct_of_le hP (by omega) (by omega) hle hbeat

/-- Two eligible powerful numbers both having exactly 2 distinct prime factors (hence > 2^68). -/
def H1 : Prop := ∀ n k m l, elig n k → elig m l → n ≠ m →
  k.primeFactors.card = 2 → l.primeFactors.card = 2 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- An eligible powerful number with 2 prime factors paired with one having at least 3. -/
def H2 : Prop := ∀ n k m l, elig n k → elig m l → n ≠ m →
  k.primeFactors.card = 2 → 3 ≤ l.primeFactors.card →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- An eligible powerful number with 3 prime factors (hence >= 955514880) paired with one having at least 3. -/
def H3 : Prop := ∀ n k m l, elig n k → elig m l → n ≠ m →
  k.primeFactors.card = 3 → 3 ≤ l.primeFactors.card →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Two eligible powerful numbers both having at least 4 distinct prime factors (both > 20000000). -/
def H4 : Prop := ∀ n k m l, elig n k → elig m l → n ≠ m →
  4 ≤ k.primeFactors.card → 4 ≤ l.primeFactors.card →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a384004_R1.H2 := by
  intro h1 h2 h3 h4 n k m l hk hl hne
  obtain ⟨hn, hkbig, hkp, hknp, hkr⟩ := hk
  obtain ⟨hm, hlbig, hlp, hlnp, hlr⟩ := hl
  rcases elig_or_beaten hn hkbig hkp hknp hkr with hb | hek
  · exact Or.inl hb
  rcases elig_or_beaten hm hlbig hlp hlnp hlr with hb | hel
  · exact Or.inr hb
  have hck : 2 ≤ k.primeFactors.card := card_primeFactors_ge_two (by omega) hknp
  have hcl : 2 ≤ l.primeFactors.card := card_primeFactors_ge_two (by omega) hlnp
  by_cases hk2 : k.primeFactors.card = 2
  · by_cases hl2 : l.primeFactors.card = 2
    · exact h1 n k m l hek hel hne hk2 hl2
    · exact h2 n k m l hek hel hne hk2 (by omega)
  · by_cases hl2 : l.primeFactors.card = 2
    · exact (h2 m l n k hel hek hne.symm hl2 (by omega)).symm
    · by_cases hk3 : k.primeFactors.card = 3
      · exact h3 n k m l hek hel hne hk3 (by omega)
      · by_cases hl3 : l.primeFactors.card = 3
        · exact (h3 m l n k hel hek hne.symm hl3 (by omega)).symm
        · exact h4 n k m l hek hel hne (by omega) (by omega)

end OMA.R_oeis_a384004_R1_H2_R1
