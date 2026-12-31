import OMAStatements.S_oeis_a383730_c2

-- Reduction of oeis-a383730-c2
-- Credit: @PythonProgrammer77
/-!
A finite estimate for the bidirectional Recamán walk. Among the first M rows,
if the oriented prefix maximum is B then at most 4D+4 rows reach B-D.
A long row that does so must contain a first visit in [B-3D-1,B].
This first visit pays for that row only. No assumption on the walk after M rows
is needed. Rows consist of the positions just before the steps in a row.

This quantifies the escape argument of @doncan-orozco in R1. The preliminary
lemmas on pre, step, fallback and row arithmetic follow R1 and its sources
@Qwert-ly and @Zihanbubu.
-/

namespace OMA.R_oeis_a383730_c2_R2

open OMA.S_oeis_a383730_c2
open Finset

lemma extend (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre, a]

lemma step (n : ℕ) :
    a (n+1) = if a n + (t (n+1) : ℤ) * (-1)^n ∉ pre n
      then a n + (t (n+1) : ℤ) * (-1)^n
      else a n - (t (n+1) : ℤ) * (-1)^n := by
  simp [a, pre]

lemma fallback (n : ℕ) (h : a (n+1) ∈ pre n) :
    a (n+1) = a n - (t (n+1) : ℤ) * (-1)^n := by
  rw [step] at h ⊢
  split
  · rename_i hf
    rw [if_pos hf] at h
    exact (hf h).elim
  · rfl

lemma mem_pre (n : ℕ) (z : ℤ) : z ∈ pre n ↔ ∃ i ≤ n, a i = z := by
  induction n with
  | zero => simp [pre, a, eq_comm]
  | succ n ih =>
    rw [extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n+1, le_rfl, h.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n+1
      · subst e; exact Or.inr h.symm
      · exact Or.inl ⟨i, by omega, h⟩

lemma tri_step (m : ℕ) : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
  rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
  omega

lemma tri_inc : StrictMono (fun m : ℕ => m*(m+1)/2) :=
  strictMono_nat_of_lt_succ (fun m => by rw [tri_step]; omega)

lemma in_row (m r : ℕ) (h : r ≤ m) : t (m*(m+1)/2+r+1) = r+1 := by
  let T := fun m : ℕ => m*(m+1)/2
  have inc : StrictMono T := tri_inc
  have tstep (k : ℕ) : T (k+1) = T k + (k+1) := tri_step k
  have e : Nat.findGreatest (fun k => k*(k+1)/2 < T m+r+1) (T m+r+1) = m := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨le_trans (inc.id_le m) (by omega), fun _ => ?_, ?_⟩
    · change T m < _
      omega
    intro k hk _ bad
    change T k < _ at bad
    have u := inc.monotone (show m+1 ≤ k by omega)
    rw [tstep] at u
    omega
  unfold t
  rw [e]
  change T m+r+1-T m = r+1
  omega

lemma prev_size (m r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    t (m*(m+1)/2+r) = if r = 0 then m else r := by
  cases r with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_zero, if_true, tri_step]
    rw [← Nat.add_assoc]
    exact in_row l l le_rfl
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero _), ← Nat.add_assoc]
    exact in_row m k (by omega)

lemma move (e : ℤ) (n : ℕ) :
    e * a (n+1) = e * a n + t (n+1) * (e * (-1)^n) ∨
    e * a (n+1) = e * a n - t (n+1) * (e * (-1)^n) := by
  rw [step]
  split
  · left; ring
  · right; ring

/-- The most elevated point of a long row forces a first visit nearby. -/
lemma charge (e : ℤ) (he : e = 1 ∨ e = -1) (B : ℤ) (D m : ℕ) (hm : D+2 ≤ m)
    (hb : ∀ i ≤ m*(m+1)/2+m+1, e * a i ≤ B)
    (hit : ∃ r ∈ range (m+1), B - D ≤ e * a (m*(m+1)/2+r)) :
    ∃ i : ℕ, m*(m+1)/2 ≤ i+1 ∧ i+1 ≤ m*(m+1)/2+m ∧
      B - 3*D - 1 ≤ e * a (i+1) ∧ a (i+1) ∉ pre i := by
  let u := m*(m+1)/2
  have hu : m ≤ u := tri_inc.id_le m
  obtain ⟨s,hs,h⟩ := hit
  obtain ⟨r,hr,hmax⟩ := exists_max_image (range (m+1)) (fun r => e * a (u+r)) ⟨s,hs⟩
  have h₀ : B - D ≤ e * a (u+r) := h.trans (hmax s hs)
  rw [mem_range] at hr
  have below (j : ℕ) (hj : j ≤ m) : e * a (u+j) ≤ e * a (u+r) :=
    hmax j (mem_range.mpr (by omega))
  change ∀ i ≤ u+m+1, _ at hb
  change ∃ i : ℕ, u ≤ i+1 ∧ i+1 ≤ u+m ∧ _
  by_contra! bad
  have back (i : ℕ) (h1 : u ≤ i+1) (h2 : i+1 ≤ u+m) (h3 : B-3*D-1 ≤ e * a (i+1)) :
      e * a (i+1) = e * a i - t (i+1) * (e * (-1)^i) := by
    rw [fallback i (bad i h1 h2 h3)]; ring
  have st : t (u+r+1) = r+1 := in_row m r (by omega)
  have sign : e * (-1)^(u+r) = 1 ∨ e * (-1)^(u+r) = -1 := by
    rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (u+r) with h | h <;> rw [h] <;> simp
  rcases sign with hp|hp
  · -- An outward proposal is either attained now or was attained earlier.
    have room : e * a (u+r) + t (u+r+1) ≤ B := by
      have eq : e * (a (u+r) + (t (u+r+1) : ℤ) * (-1)^(u+r)) =
          e * a (u+r) + t (u+r+1) := by
        linear_combination (t (u+r+1) : ℤ) * hp
      rw [← eq]
      by_cases ho : a (u+r) + (t (u+r+1) : ℤ) * (-1)^(u+r) ∈ pre (u+r)
      · obtain ⟨i,hi,hi'⟩ := (mem_pre _ _).mp ho
        rw [← hi']; exact hb i (by omega)
      · have hs' := step (u+r)
        rw [if_pos ho] at hs'
        rw [← hs']; exact hb _ (by omega)
    have h1 := move e (u+r)
    rw [hp, mul_one] at h1
    have b1 := back (u+r) (by omega) (by omega) (by omega)
    rw [hp, mul_one] at b1
    have hp' : e * (-1)^(u+r+1) = -1 := by rw [pow_succ]; linear_combination -hp
    have st' : t (u+r+1+1) = r+1+1 := by
      rw [Nat.add_assoc u r 1]; exact in_row m _ (by omega)
    have h2 := move e (u+r+1)
    rw [hp'] at h2
    have b2 := back (u+r+1) (by omega) (by omega) (by omega)
    rw [hp'] at b2
    have top := below (r+1+1) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at top
    omega
  · -- Before an inward proposal, a repeat had to arrive by an outward fallback.
    obtain ⟨j,hj⟩ : ∃ j, u+r = j+1 := ⟨u+r-1, by omega⟩
    have hp' : e * (-1)^j = 1 := by rw [hj, pow_succ] at hp; linear_combination -hp
    have hprev : t (u+r) = if r = 0 then m else r := prev_size m r (by omega) (by omega)
    have b0 := back j (by omega) (by omega) (by rw [← hj]; omega)
    rw [hp', mul_one, ← hj, hprev] at b0
    have hb' := hb j (by omega)
    have small : r ≤ D := by split at b0 <;> omega
    have h1 := move e (u+r)
    rw [hp] at h1
    have b1 := back (u+r) (by omega) (by omega) (by omega)
    rw [hp] at b1
    have top := below (r+1) (by omega)
    rw [← Nat.add_assoc] at top
    omega


/-- Finite estimate. D is the width of the band immediately below B. -/
lemma row_bound (e : ℤ) (he : e = 1 ∨ e = -1) (B : ℤ) (D M : ℕ)
    (hb : ∀ i ≤ M*(M+1)/2, e * a i ≤ B) :
    #((range M).filter (fun m =>
      ∃ r : Fin (m+1), B - D ≤ e * a (m*(m+1)/2+r))) ≤ 4*D+4 := by
  let S := (range M).filter (fun m =>
    ∃ r : Fin (m+1), B - D ≤ e * a (m*(m+1)/2+r))
  let L := S.filter (fun m => D+2 ≤ m)
  let T := fun m : ℕ => m*(m+1)/2
  have inc : StrictMono T := tri_inc
  have hs (m : ℕ) : T (m+1) = T m + m + 1 := by
    unfold T; rw [tri_step]; omega
  have hits : ∀ m ∈ L, ∃ i : ℕ, T m ≤ i+1 ∧ i+1 < T (m+1) ∧
      e * a (i+1) ∈ Icc (B-3*D-1) B ∧ a (i+1) ∉ pre i := by
    intro m hm
    obtain ⟨h,hl⟩ := mem_filter.mp hm
    obtain ⟨hr,hex⟩ := mem_filter.mp h
    have hle := inc.monotone (show m+1 ≤ M from mem_range.mp hr)
    rw [hs] at hle
    change ∀ i ≤ T M, _ at hb
    have hbm : ∀ i ≤ T m + m + 1, e * a i ≤ B := fun i hi => hb i (hi.trans hle)
    obtain ⟨r,hr⟩ := hex
    obtain ⟨i,hi,hj,hval,fresh⟩ := charge e he B D m hl hbm ⟨r.val,mem_range.mpr r.isLt,hr⟩
    change i+1 ≤ T m+m at hj
    exact ⟨i,hi,by rw [hs]; omega,mem_Icc.mpr ⟨hval,hbm _ (by omega)⟩,fresh⟩
  choose! j hj using hits
  have neq (m : ℕ) (hm : m ∈ L) (n : ℕ) (hn : n ∈ L) (hlt : m < n) :
      e * a (j m+1) ≠ e * a (j n+1) := by
    intro h
    have h' : a (j m+1) = a (j n+1) := by rcases he with rfl|rfl <;> simpa using h
    have hmn : j m + 1 < j n + 1 :=
      (hj m hm).2.1.trans_le ((inc.monotone hlt).trans (hj n hn).1)
    exact (hj n hn).2.2.2 ((mem_pre _ _).mpr ⟨j m+1,by omega,h'⟩)
  have hcard : #L ≤ #(Icc (B-3*D-1) B) := by
    apply card_le_card_of_injOn (fun m => e * a (j m+1)) (fun m hm => (hj m hm).2.2.1)
    intro m hm n hn heq
    exact le_antisymm (le_of_not_gt fun h => neq n hn m hm h heq.symm)
      (le_of_not_gt fun h => neq m hm n hn h heq)
  rw [Int.card_Icc] at hcard
  have sub : S ⊆ range (D+2) ∪ L := by
    intro m hm
    by_cases h : D+2 ≤ m
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,h⟩))
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  change #S ≤ _
  omega

/-- Arbitrarily large excess over four times the depth for rows reaching -d. -/
def H1 : Prop := ∀ C : ℕ, ∃ d M : ℕ,
  4*d+C < #((range M).filter fun m => ∃ r : Fin (m+1), -(d : ℤ) ≤ a (m*(m+1)/2+r))

/-- The analogous row counts from the other side. -/
def H2 : Prop := ∀ C : ℕ, ∃ d M : ℕ,
  4*d+C < #((range M).filter fun m => ∃ r : Fin (m+1), a (m*(m+1)/2+r) ≤ (d : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383730_c2.main := by
  intro h1 h2
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨d,M,h⟩ := h1 (4*B.toNat+4)
    have hb (i : ℕ) : a i ≤ B := hB (Set.mem_range_self i)
    have z := hb 0
    have hz : a 0 = 0 := rfl
    have hh := row_bound 1 (.inl rfl) B (B.toNat+d) M (by intros i _; simpa using hb i)
    rw [show B - ((B.toNat+d : ℕ) : ℤ) = -(d : ℤ) by omega] at hh
    simp only [one_mul] at hh
    omega
  · rintro ⟨B,hB⟩
    obtain ⟨d,M,h⟩ := h2 (4*(-B).toNat+4)
    have hb (i : ℕ) : B ≤ a i := hB (Set.mem_range_self i)
    have z := hb 0
    have hz : a 0 = 0 := rfl
    have hh := row_bound (-1) (.inr rfl) (-B) ((-B).toNat+d) M
      (by intros i _; simpa using hb i)
    rw [show -B - (((-B).toNat+d : ℕ) : ℤ) = -(d : ℤ) by omega] at hh
    simp only [neg_one_mul, neg_le_neg_iff] at hh
    omega

end OMA.R_oeis_a383730_c2_R2
