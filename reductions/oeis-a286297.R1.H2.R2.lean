import OMAReductions.R_oeis_a286297_R1

-- Reduction oeis-a286297.R1.H2.R2 of the column-and-diagonal surjectivity core
-- Credit: @Magicalliuning (with parent lemmas from R1.H2.R1)
-- Liuning Peng with Antigravity (Gemini)

/-!
# Unified least-omission reduction for all column coverings (`v >= 1`)

This reduction unifies the `v = 1` and `v >= 2` column-covering branches of
`OMA.R_oeis_a286297_R1.H2` via a single least-omission and zero-cut flux
non-integrality framework, while incorporating the proved diagonals and
unconditional column exclusions:

1. `v = 0` covers every column (`all_zero_columns_Q`).
2. `v = 1` covers every nonpositive column (`nonpositive_one_Y`),
   forcing any omitted column for `v = 1` to satisfy `1 <= c`.
3. `v = 2` covers at least one of any two nonpositive columns `c < e <= 0`
   (`two_nonpositive`), forcing `1 <= e` in any two-omission pair for `v = 2`;
   and a strictly negative omission for `v = 2` forces `F(n)/n -> 2`.
4. For every `v >= 1`, any two omitted columns `c < e` (`d = (e - c).toNat > 0`)
   force the balanced residue-rigid signature `s` (`10 * #{s = 0} < 3 * d`),
   even-gap parity balance (`2 ∣ d -> #{even, s = 0} = #{even, s = 2}`),
   bounded tilt `|T(n)| <= K`, positive integer flux `|F(n) - q0 * n| <= K`
   (`1 <= q0`), and our unified residue-density exclusion criterion
   `two_omissions_residue_exclusion`. In particular, `two_omissions_gap_le6_s_eq_one`
   proves `s ≡ 1` and `¬(¬U x ∧ ¬U (x + d))` past `H` for ALL spacings `d in {1..6}`
   with no monotonicity assumption on `r i - i`.
5. For any single omitted column `c`, `tilt r n = o(n)` and `F(n)/n -> q` for
   some integer `1 <= q` (with `q = 2` when `v = 2` and `c < 0`).

Both open hypotheses `H1` and `H2` remain OPEN. No pending PR is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R2
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1
open scoped Classical

section Sec_Parent

/- The following two auxiliary namespaces adapt the diagonal and blank-row
proofs of @simondev-yt-bot, reductions/oeis-a286297.R2.lean, Git blob
8f53d05d678d1aa64e331113168bd90cf7677f84, Apache License 2.0.
Changes: nested namespaces, unused declarations omitted. The source is
included because a step reduction can import only its own parent and Mathlib. -/

namespace Diag


private theorem common_bound (P : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ j < n, ∃ b, ∀ r, P j r → r < b) :
    ∃ b, ∀ j < n, ∀ r, P j r → r < b := by
  induction n with
  | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨C,hC⟩ := h n (by omega)
    refine ⟨max B C, fun j hj r hp => ?_⟩
    by_cases hjn : j=n
    · subst j
      exact (hC r hp).trans_le (le_max_right _ _)
    · exact (hB j (by omega) r hp).trans_le (le_max_left _ _)

/-- Greedy coloring of the growing triangle covers every color on each ray
parallel to its left edge. The argument allows any previously used values
as long as the greedy blocking property holds. -/
theorem left_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t s}, s ≤ 2*r → s ≤ 2*t → f r s = f t s → r=t)
    (blocks : ∀ {r s k}, s ≤ 2*r → k < f r s →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ u<s) ∧ f t u = k ∧
        (t=r ∨ u=s ∨ u+r=s+t ∨ u+2*r=s+2*t)) :
    ∀ s k, ∃ r, s ≤ 2*r ∧ f r s=k := by
  intro s k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    have hlower : ∀ v < k, ∃ t, s ≤ 2*t ∧ f t s=v := ih
    let lowRow (v : ℕ) : ℕ := if h : v < k then (hlower v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : s ≤ 2*(lowRow v) ∧ f (lowRow v) s = v := by
      simpa [lowRow,hv] using (hlower v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r = lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) s (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    let r := B+L+s+1
    have hv : s ≤ 2*r := by dsimp [r]; omega
    have hge : k ≤ f r s := by
      by_contra! h
      have hp := lowRow_spec (f r s) h
      have he := unique_ray hp.1 hv hp.2
      have hs := hL (f r s) h (lowRow (f r s)) rfl
      rw [he] at hs
      dsimp [r] at hs
      omega
    rcases eq_or_lt_of_le hge with he | hlt
    · exact ⟨r,hv,he.symm⟩
    · obtain ⟨t,u,ht,hord,hk,hconf⟩ := blocks hv hlt
      by_cases hu : u=s
      · subst u
        exact ⟨t,ht,hk⟩
      · have hsmall : u < s := by
          rcases hconf with hr | huc | hcol | hray
          · omega
          · contradiction
          · omega
          · omega
        have htB := hB u hsmall t ⟨ht,hk⟩
        dsimp [r] at *
        omega

/-- In the coordinates measured from the right edge, a row with no copy of
the desired color eliminates the possible same-row blocker to the left. -/
theorem right_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t q}, q ≤ 2*r → q ≤ 2*t → f r q=f t q → r=t)
    (blocks : ∀ {r q k}, q ≤ 2*r → k < f r q →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ f t u=k ∧
        (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t))
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → f r u ≠ k) :
    ∀ q k, ∃ r, q ≤ 2*r ∧ f r q=k := by
  intro q k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    let lowRow (v : ℕ) : ℕ := if h : v < k then (ih v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : q ≤ 2*(lowRow v) ∧ f (lowRow v) q=v := by
      simpa [lowRow,hv] using (ih v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r=lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) q (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    obtain ⟨r,hr,hblank⟩ := blank k (B+L+q+1)
    have hrq : q ≤ 2*r := by omega
    have hge : k ≤ f r q := by
      by_contra! h
      have hp := lowRow_spec (f r q) h
      have he := unique_ray hp.1 hrq hp.2
      have ht := hL (f r q) h (lowRow (f r q)) rfl
      rw [he] at ht
      omega
    have hlt : k < f r q := lt_of_le_of_ne hge (hblank q hrq).symm
    obtain ⟨t,u,htu,hord,hk,hconf⟩ := blocks hrq hlt
    have htr : t < r := by
      rcases hord with ht | ⟨rfl,_⟩
      · exact ht
      · exact (hblank u htu hk).elim
    by_cases he : u=q
    · subst u
      exact ⟨t,htu,hk⟩
    · have huq : u<q := by
        rcases hconf with h | h | h | h <;> omega
      have ht := hB u huq t ⟨htu,hk⟩
      rcases hconf with h | h | h | h <;> omega

end Diag


namespace Diag

open OMA.S_oeis_a286297


theorem sqrt_flat {r s : ℕ} (h : s ≤ 2*r) : Nat.sqrt ((r*r+s : ℕ)) = r := by
  exact Nat.sqrt_add_eq r (by omega)

theorem cell_flat {r s : ℕ} (h : s ≤ 2*r) : cell ((r*r+s : ℕ)) = (r,(s:ℤ)-r) := by
  rw [cell, sqrt_flat h]
  simp only [ Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, true_and]
  ring

theorem unflat (i : ℕ) : ∃ r s, s ≤ 2*r ∧ (r*r+s : ℕ)=i := by
  let r := Nat.sqrt i
  have h₁ : r*r ≤ i := Nat.sqrt_le _
  have h₂ : i < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  let s := i-r*r
  have hi : (r*r+s : ℕ)=i := by dsimp [s]; omega
  refine ⟨r,s,?_,hi⟩
  nlinarith

theorem fill_entries (n : ℕ) (e : (ℕ × ℤ) × ℕ) :
    e ∈ fill n ↔ ∃ i < n, e=(cell i,a i) := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    simp only [fill, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨n,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i=n
      · left; simpa [h,a] using he
      · exact Or.inr ⟨i,by omega,he⟩

theorem greedy_allowed (i : ℕ) :
    ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ a i := by
  classical
  change a i ∈ {v : ℕ | ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ v}
  apply Nat.sInf_mem
  let maximum := (fill i).toFinset.sup Prod.snd
  refine ⟨maximum+1,?_⟩
  intro e he _
  have h : e.2 ≤ maximum := Finset.le_sup (f:=Prod.snd) (List.mem_toFinset.mpr he)
  omega

theorem previous_blocks {i k : ℕ} (h : k < a i) :
    ∃ j < i, a j=k ∧ Conflict (cell i) (cell j) := by
  have hn : ¬ (∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ k) := by
    intro ha
    have hle : a i ≤ k := Nat.sInf_le ha
    omega
  push Not at hn
  obtain ⟨e,he,hc,hk⟩ := hn
  obtain ⟨j,hj,rfl⟩ := (fill_entries i e).mp he
  exact ⟨j,hj,hk,hc⟩

theorem flat_before {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (h : (t*t+u : ℕ) < (r*r+s : ℕ)) :
    t < r ∨ t=r ∧ u<s := by
  by_cases ht' : t=r
  · subst t
    right
    exact ⟨rfl,by omega⟩
  · left
    by_contra! hn
    have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem flat_lt_of_row {r s t u : ℕ} (hr : s ≤ 2*r) (h : r<t) : (r*r+s : ℕ) < (t*t+u : ℕ) := by
  have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem distinct_on_conflict {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hne : r≠t)
    (hc : Conflict (r,(s:ℤ)-r) (t,(u:ℤ)-t)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
  have earlier {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hlt : r<t)
      (hc : Conflict (t,(u:ℤ)-t) (r,(s:ℤ)-r)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+u : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr hlt,rfl⟩
    apply greedy_allowed ((t*t+u : ℕ)) _ hprev
    simpa only [cell_flat hr, cell_flat ht] using hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply earlier hr ht hlt
    simpa only [Conflict,eq_comm] using hc
  · exact (earlier ht hr hgt hc).symm

theorem actual_left_injective {r t s : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t)
    (he : a ((r*r+s : ℕ)) = a ((t*t+s : ℕ))) : r=t := by
  have hneq {r t : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t) (h : r<t) :
      a ((r*r+s : ℕ)) ≠ a ((t*t+s : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+s : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr h,rfl⟩
    apply greedy_allowed ((t*t+s : ℕ)) _ hprev
    rw [cell_flat hr, cell_flat ht]
    unfold Conflict
    right; right; right
    dsimp
    ring
  rcases lt_trichotomy r t with h | h | h
  · exact (hneq hr ht h he).elim
  · exact h
  · exact (hneq ht hr h he.symm).elim

theorem actual_left_rays (s : ℕ) (k : ℕ) : ∃ r, s ≤ 2*r ∧ a ((r*r+s : ℕ))=k := by
  apply left_ray_surjective (fun r s => a ((r*r+s : ℕ))) actual_left_injective ?_
  intro r s k hr h
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,u,ht,he⟩ := unflat j
  subst j
  refine ⟨t,u,ht,flat_before hr ht hj,hk,?_⟩
  rw [cell_flat hr, cell_flat ht] at hconf
  unfold Conflict at hconf
  rcases hconf with he | he | he | he
  · exact Or.inl he.symm
  · right; right; left; dsimp at he; omega
  · right; right; right; dsimp at he; omega
  · right; left; dsimp at he; omega

theorem actual_left_diagonals (s : ℤ) (hs : 0 ≤ s) :
    Set.BijOn (fun r : ℕ => V r (s-r)) {r : ℕ | |s-(r:ℤ)| ≤ r} Set.univ := by
  let u := s.toNat
  have hu : (u : ℤ) = s := Int.toNat_of_nonneg hs
  have hset (r : ℕ) : u ≤ 2*r ↔ |s-(r:ℤ)| ≤ r := by
    rw [abs_le,← hu]
    omega
  have hvalue (r : ℕ) : V r (s-r) = a ((r*r+u : ℕ)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2 + r + (s-r) = ((r*r+u : ℕ) : ℤ) := by
      rw [← hu]
      simp only [ Nat.cast_add, Nat.cast_mul]
      ring
    rw [he, Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht h
    simp only [hvalue] at h
    exact actual_left_injective ((hset r).mpr hr) ((hset t).mpr ht) h
  · intro k _
    obtain ⟨r,hr,hk⟩ := actual_left_rays u k
    exact ⟨r,(hset r).mp hr,(hvalue r).trans hk⟩


theorem right_unique {r t q : ℕ} (hr : q ≤ 2*r) (ht : q ≤ 2*t)
    (he : a (r*r+(2*r-q)) = a (t*t+(2*t-q))) : r=t := by
  by_contra hne
  apply distinct_on_conflict (r:=r) (s:=2*r-q) (t:=t) (u:=2*t-q) ?_ ?_ hne ?_ he
  · omega
  · omega
  · right; right; left
    dsimp
    omega

theorem right_previous {r q k : ℕ} (hr : q ≤ 2*r) (h : k < a (r*r+(2*r-q))) :
    ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ a (t*t+(2*t-u))=k ∧
      (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t) := by
  let s := 2*r-q
  have hs : s ≤ 2*r := by dsimp [s]; omega
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,b,hb,he⟩ := unflat j
  subst j
  let u := 2*t-b
  have hvu : u ≤ 2*t := by dsimp [u]; omega
  have hu : 2*t-u=b := by dsimp [u]; omega
  have he : a (t*t+(2*t-u))=k := by simpa [hu] using hk
  have hord := flat_before hs (show b ≤ 2*t from hb) hj
  refine ⟨t,u,hvu,?_,he,?_⟩
  · dsimp [s,u] at *
    omega
  · rw [cell_flat hs,cell_flat (show b ≤ 2*t from hb)] at hconf
    unfold Conflict at hconf
    have hrb : (s:ℤ)-r = (r:ℤ)-q := by dsimp [s]; omega
    have htb : (b:ℤ)-t = (t:ℤ)-u := by dsimp [u]; omega
    rcases hconf with hn | hc | hd | ha
    · exact Or.inl hn.symm
    · right; right; left; dsimp at hc; rw [hrb,htb] at hc; omega
    · right; left; dsimp at hd; rw [hrb,htb] at hd; omega
    · right; right; right; dsimp at ha; rw [hrb,htb] at ha; omega

theorem actual_right_diagonals
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k)
    (d : ℤ) (hd : d ≤ 0) :
    Set.BijOn (fun r : ℕ => V r (r+d)) {r : ℕ | |(r:ℤ)+d| ≤ r} Set.univ := by
  let q := (-d).toNat
  have hq : (q:ℤ) = -d := Int.toNat_of_nonneg (by omega)
  have hset (r : ℕ) : q ≤ 2*r ↔ |(r:ℤ)+d| ≤ r := by
    rw [abs_le]
    omega
  have hvalue (r : ℕ) (hr : q ≤ 2*r) : V r (r+d) = a (r*r+(2*r-q)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2+r+(r+d) = ((r*r+(2*r-q) : ℕ):ℤ) := by
      have hb : (↑(2*r-q : ℕ) : ℤ) = 2*(r:ℤ)-q := by omega
      simp only [Nat.cast_add,Nat.cast_mul,hb]
      rw [hq]
      ring
    rw [he,Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht he
    have hr' := (hset r).mpr hr
    have ht' := (hset t).mpr ht
    change V r (r+d) = V t (t+d) at he
    rw [hvalue r hr',hvalue t ht'] at he
    exact right_unique hr' ht' he
  · intro k _
    obtain ⟨r,hr,hk⟩ := right_ray_surjective (fun r q => a (r*r+(2*r-q))) right_unique right_previous blank q k
    exact ⟨r,(hset r).mp hr,(hvalue r hr).trans hk⟩

end Diag


namespace DiagPacking

open Finset

private theorem strictMono_above_index {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (j : Fin n) : j.val ≤ f j := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := hf (show i.castSucc < i.succ from i.castSucc_lt_succ)
      simpa using Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem prefix_sum_with_excess (x : ℕ → ℕ) (hx : Function.Injective x) (n : ℕ) :
    (∑ i ∈ range n, i) + (∑ i ∈ range n, (x i - n)) ≤ ∑ i ∈ range n, x i := by
  let s := (range n).image x
  have hcard : s.card = n := by
    simp [s, Finset.card_image_of_injective _ hx]
  let e := s.orderEmbOfFin hcard
  have hsum (f : ℕ → ℕ) : (∑ j : Fin n, f (e j)) = ∑ i ∈ range n, f (x i) := by
    calc
      (∑ j : Fin n, f (e j)) = ∑ j ∈ Finset.univ.image e, f j := by
        rw [Finset.sum_image]
        exact e.injective.injOn
      _ = ∑ j ∈ s, f j := by rw [Finset.image_orderEmbOfFin_univ]
      _ = ∑ i ∈ range n, f (x i) := Finset.sum_image hx.injOn
  have hidx : (∑ j : Fin n, j.val) = ∑ i ∈ range n, i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n)
  have hId : (∑ j : Fin n, e j) = ∑ i ∈ range n, x i := hsum (fun j => j)
  rw [← hidx, ← hsum (fun j => j-n), ← hId, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hj := strictMono_above_index e.strictMono j
  have hjn := j.isLt
  change j.val + (e j-n) ≤ e j
  omega

theorem prefix_excess_bound (B : ℕ) (u v : ℕ → ℕ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hrow : ∀ i, u i + v i = 2*(B+i)) (n : ℕ) :
    (∑ i ∈ range n, ((u i-n)+(v i-n))) ≤ 2*B*n := by
  have hU := prefix_sum_with_excess u hu n
  have hV := prefix_sum_with_excess v hv n
  have hsum : (∑ i ∈ range n, u i) + (∑ i ∈ range n, v i) =
      2*B*n + 2*(∑ i ∈ range n, i) := by
    rw [← sum_add_distrib]
    simp only [hrow, mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    rw [← mul_sum]
    ring
  rw [sum_add_distrib]
  omega

theorem no_full_rows (B : ℕ) (c : ℕ → ℤ) (u v : ℕ → ℕ)
    (hc : Function.Injective c) (hu : Function.Injective u) (hv : Function.Injective v)
    (hU : ∀ i, (u i : ℤ) = (B : ℤ)+i+c i)
    (hV : ∀ i, (v i : ℤ) = (B : ℤ)+i-c i) : False := by
  let L := 64*(B+1)
  have hL : 0 < L := by omega
  let inside (i : ℕ) : Prop := -(2*(L:ℤ)) < c i ∧ c i < 2*(L:ℤ)
  classical
  let good := (range (16*L)).filter inside
  let bad := (range (16*L)).filter (fun i => ¬ inside i)
  let block (k : ℕ) := (Ico (k*L) ((k+1)*L)).filter (fun i => ¬ inside i)
  have hrow (i : ℕ) : u i + v i = 2*(B+i) := by
    have hu' := hU i
    have hv' := hV i
    omega
  have hblock (k : ℕ) (hk : k < 16) : (block k).card ≤ 32*B := by
    let n := (k+1)*L
    have hbsub : block k ⊆ range n := by
      intro i hi
      have hip := (mem_Ico.mp (mem_filter.mp hi).1).2
      exact mem_range.mpr hip
    have hlarge (i : ℕ) (hi : i ∈ block k) : L ≤ (u i-n)+(v i-n) := by
      have hp := (mem_Ico.mp (mem_filter.mp hi).1).1
      have hc' : ¬ inside i := (mem_filter.mp hi).2
      have hu' := hU i
      have hv' := hV i
      dsimp only [inside] at hc'
      have hn : n = k*L+L := by simp [n, add_mul]
      omega
    have hex := prefix_excess_bound B u v hu hv hrow n
    have hcount : (block k).card*L ≤ 2*B*n := by
      calc
        (block k).card*L = ∑ _ ∈ block k, L := by simp
        _ ≤ ∑ i ∈ block k, ((u i-n)+(v i-n)) := sum_le_sum hlarge
        _ ≤ ∑ i ∈ range n, ((u i-n)+(v i-n)) :=
          sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := hex
    have hb := (Nat.le_of_mul_le_mul_right (by simpa [n, mul_assoc] using hcount) hL :
      (block k).card ≤ 2*B*(k+1))
    exact hb.trans (by
      have hh : k+1 ≤ 16 := by omega
      calc
        2*B*(k+1) ≤ 2*B*16 := Nat.mul_le_mul_left _ hh
        _ = 32*B := by ring)
  have hbadsub : bad ⊆ (range 16).biUnion block := by
    intro i hi
    have him : i < 16*L := mem_range.mp (mem_filter.mp hi).1
    have hin : ¬ inside i := (mem_filter.mp hi).2
    have hik : i/L < 16 := (Nat.div_lt_iff_lt_mul hL).mpr him
    apply mem_biUnion.mpr
    refine ⟨i/L, mem_range.mpr hik, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩, hin⟩⟩
    · exact Nat.div_mul_le_self _ _
    · have hd := Nat.mod_add_div i L
      have hr := Nat.mod_lt i hL
      rw [add_mul]
      rw [mul_comm L (i/L)] at hd
      omega
  have hbad : bad.card ≤ 512*B := by
    calc
      bad.card ≤ ((range 16).biUnion block).card := card_le_card hbadsub
      _ ≤ ∑ k ∈ range 16, (block k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range 16, 32*B := sum_le_sum (fun k hk => hblock k (mem_range.mp hk))
      _ = 512*B := by simp; ring
  have hgoodim : good.image c ⊆ Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hin : inside i := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hgood : good.card ≤ 4*L := by
    rw [← card_image_of_injective _ hc]
    calc
      (good.image c).card ≤ (Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1)).card := card_le_card hgoodim
      _ = 4*L := by rw [Int.card_Icc]; omega
  have hsplit : good.card + bad.card = 16*L := by
    simpa only [good,bad,card_range] using
      ((range (16*L)).card_filter_add_card_filter_not inside)
  dsimp only [L] at *
  omega

end DiagPacking


namespace Diag

open OMA.S_oeis_a286297

theorem blank_rows (k B : ℕ) : ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k := by
  classical
  by_contra! hn
  choose v hvalid hcolor using fun i : ℕ => hn (B+i) (by omega)
  let u (i : ℕ) : ℕ := 2*(B+i)-v i
  let c (i : ℕ) : ℤ := (u i : ℤ)-(B+i : ℕ)
  have hv (i : ℕ) : v i ≤ 2*(B+i) := hvalid i
  have hu (i : ℕ) : (u i) ≤ 2*(B+i) := by dsimp [u]; omega
  have ha (i : ℕ) : a (((B+i)*(B+i)+(u i) : ℕ))=k := hcolor i
  have hu_eq (i : ℕ) : (u i:ℤ) = (B:ℤ)+i+c i := by
    simp only [c,Nat.cast_add]
    omega
  have hv_eq (i : ℕ) : (v i:ℤ) = (B:ℤ)+i-c i := by
    have hv' := hv i
    simp only [c,u,Nat.cast_add,Nat.cast_sub hv',Nat.cast_mul,Nat.cast_ofNat]
    omega
  have unique_of_conflict {i j : ℕ}
      (hc : Conflict (B+i,c i) (B+j,c j)) : i=j := by
    by_contra hne
    exact distinct_on_conflict (hu i) (hu j) (by omega) hc ((ha i).trans (ha j).symm)
  apply DiagPacking.no_full_rows B c u v ?_ ?_ ?_ hu_eq hv_eq
  · intro i j he
    exact unique_of_conflict (Or.inr (Or.inl he))
  · intro i j he
    apply unique_of_conflict
    right; right; right
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hu_eq,hu_eq] at h
    omega
  · intro i j he
    apply unique_of_conflict
    right; right; left
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hv_eq,hv_eq] at h
    omega

end Diag

/- The zero stream and the finite prefix obstruction. -/
open Finset OMA.S_oeis_a286297 Diag

lemma row_inj_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) :
    Function.Injective r := by
  have h (s t : ℕ) (he : r s=r t) (hl : s < t) : False := by
    have hm := (fill_entries (r t*r t+t) (cell (r s*r s+s),a (r s*r s+s))).mpr
      ⟨r s*r s+s,by rw [he]; omega,rfl⟩
    apply greedy_allowed _ _ hm _ ((hr s).2.trans (hr t).2.symm)
    rw [cell_flat (hr s).1,cell_flat (hr t).1]
    exact Or.inl he.symm
  intro s t he
  rcases lt_trichotomy s t with hl|hl|hl
  · exact (h s t he hl).elim
  · exact hl
  · exact (h t s he.symm hl).elim

lemma projection_inj_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (s t : ℕ)
    (h : s+r t=t+r s ∨ s+2*r t=t+2*r s) : s=t := by
  by_contra hn
  have he := (hr s).2.trans (hr t).2.symm
  apply distinct_on_conflict (hr s).1 (hr t).1 (by omega) _ he
  unfold Conflict
  dsimp
  omega

lemma earlier_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (n s : ℕ) (hs : s ≤ 2*n) (hne : n < r s) (hlo : v ≤ a (n*n+s)) :
    ∃ t, (r t < n ∨ r t=n ∧ t < s) ∧
      (r t=n ∨ t+n=s+r t ∨ t+2*n=s+2*r t) := by
  have h : v < a (n*n+s) := by
    by_contra! hn
    have he := actual_left_injective (hr s).1 hs
      ((hr s).2.trans (show v=a (n*n+s) by omega))
    exact hne.ne' he
  obtain ⟨i,hi,hz,hconf⟩ := previous_blocks h
  obtain ⟨m,t,hmt,he⟩ := unflat i
  subst i
  have he' := actual_left_injective (hr t).1 hmt ((hr t).2.trans hz.symm)
  subst m
  refine ⟨t,flat_before hs hmt hi,?_⟩
  rw [cell_flat hs,cell_flat hmt] at hconf
  unfold Conflict at hconf
  dsimp at hconf
  have hst : t ≠ s := by
    intro hts
    subst t
    have := flat_before hs hmt hi
    omega
  omega


open scoped Classical

lemma earlier_zero_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (n s : ℕ) (hs : s ≤ 2*n) (hne : n < r s) :
    ∃ t, (r t < n ∨ r t=n ∧ t < s) ∧
      (r t=n ∨ t+n=s+r t ∨ t+2*n=s+2*r t) := by
  exact earlier_Y r hr n s hs hne (Nat.zero_le _)

lemma unbounded_drop_Q {r : ℕ → ℕ} (ri : Function.Injective r)
    (gaps : ∀ B, ∃ m ≥ B, ∀ s, r s ≠ m) (j : ℕ) : ∃ s, s+j < r s := by
  have gaps' (n : ℕ) :
      ∃ S : Finset ℕ, S.card=n ∧ ∀ m ∈ S, ∀ s, r s ≠ m := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨S,hs,hS⟩ := ih
      obtain ⟨m,hm,h⟩ := gaps (S.sup id + 1)
      have hm' : m ∉ S := by
        intro he
        have h' : m ≤ S.sup id := le_sup (f:=id) he
        omega
      refine ⟨insert m S,by rw [card_insert_of_notMem hm',hs],?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact h
      · exact hS t ht
  obtain ⟨S,hs,hS⟩ := gaps' (j+1)
  let N := S.sup id+1
  by_contra! h
  have dis : Disjoint ((range N).image r) S := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact hS _ ht' s rfl
  have sub : (range N).image r ∪ S ⊆ range (N+j) := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with h₁|h₂
    · obtain ⟨s,hs',rfl⟩ := mem_image.mp h₁
      have := h s
      have := mem_range.mp hs'
      omega
    · have h' : t ≤ S.sup id := le_sup (f:=id) h₂
      dsimp [N]
      omega
  have hcard := card_le_card sub
  rw [card_range, card_union_of_disjoint dis,card_image_of_injective _ ri,
    card_range,hs] at hcard
  omega

/-- A zero strictly to the left of column -j forces an earlier zero in
column -j. Consider the previous cell on the same diagonal. A blocker of
that cell must already be in column -j or farther left. -/
lemma earlier_column_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (j s : ℕ) (hs : s+j < r s) : ∃ t, r t < r s ∧ r t=t+j := by
  suffices ∀ m s, r s=m → s+j < m → ∃ t, r t < m ∧ r t=t+j by
    exact this _ s rfl hs
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hk h
    obtain ⟨t,ht,ht'⟩ := earlier_zero_Q r hr (m-1) k (by omega) (by omega)
    have hlt : r t < m := by omega
    have hle : t+j ≤ r t := by omega
    rcases hle.eq_or_lt with he|he
    · exact ⟨t,hlt,he.symm⟩
    obtain ⟨w,hw,hw'⟩ := ih _ hlt t rfl he
    exact ⟨w,hw.trans hlt,hw'⟩

lemma nonpositive_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j, r (u j)=u j+j := by
  have gaps (B : ℕ) : ∃ m ≥ B, ∀ s, r s ≠ m := by
    obtain ⟨m,hm,h⟩ := blank_rows 0 B
    refine ⟨m,hm,?_⟩
    intro s he
    subst m
    have hh := (hr s).1
    have hn := h (2*r s-s) (by omega)
    rw [show 2*r s-(2*r s-s)=s by omega] at hn
    exact hn (hr s).2
  have h (j : ℕ) : ∃ t, r t=t+j := by
    obtain ⟨s,hs⟩ := unbounded_drop_Q (row_inj_Y r hr) gaps j
    obtain ⟨t,_,ht⟩ := earlier_column_Q r hr j s hs
    exact ⟨t,ht⟩
  choose u hu using h
  refine ⟨u,strictMono_nat_of_lt_succ ?_,hu⟩
  intro j
  obtain ⟨t,ht,he⟩ := earlier_column_Q r hr j (u (j+1)) (by rw [hu]; omega)
  have h₁ := hu j
  have h₂ := hu (j+1)
  have h₃ := projection_inj_Y r hr t (u j) (Or.inl (by omega))
  subst t
  by_contra! h₄
  have h₅ : u j=u (j+1) := by omega
  rw [h₅] at h₁
  omega

/-- The number of entries of a strictly increasing stream below a cutoff. -/
lemma count_stream_Q (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ U : ℕ → ℕ, ∀ n i, i < U n ↔ f i < n := by
  have h (n : ℕ) : ∃ j, n ≤ f j := ⟨n,hf.id_le n⟩
  refine ⟨fun n => Nat.find (h n),fun n i => ?_⟩
  constructor
  · intro hi
    exact Nat.lt_of_not_ge (Nat.find_min (h n) hi)
  · intro hi
    by_contra! hle
    exact (hi.not_ge ((Nat.find_spec (h n)).trans (hf.monotone hle)))

lemma count_unit_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
    (hf : StrictMono f) (n : ℕ) :
    U n ≤ U (n+1) ∧ U (n+1) ≤ U n+1 ∧
    (U n < U (n+1) ↔ ∃ i, f i=n) := by
  have lo : n ≤ f (U n) := by have := h n (U n); omega
  have lo' : n+1 ≤ f (U (n+1)) := by have := h (n+1) (U (n+1)); omega
  have hi := h (n+1) (U n)
  have h₀ := h n (U (n+1))
  have h₁ := h (n+1) (U n + 1)
  have h₂ : f (U n) < f (U n + 1) := hf (by omega)
  refine ⟨by omega,by omega,?_⟩
  constructor
  · intro hlt
    exact ⟨U n,by omega⟩
  · rintro ⟨i,hi'⟩
    have := h n i
    have := h (n+1) i
    omega

lemma prefix_indicator_Q (B k : ℕ) (hk : k ≤ B) :
    (∑ t ∈ range B, if k < t+1 then (1:ℕ) else 0) + k = B := by
  induction B, hk using Nat.le_induction with
  | base =>
    have hz : ∑ t ∈ range k, (if k < t+1 then (1:ℕ) else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [if_neg (by have := mem_range.mp ht; omega)]
    omega
  | succ B h ih =>
    rw [sum_range_succ, if_pos (by omega)]
    omega

lemma layers_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
    (hf : StrictMono f) (B n : ℕ) (hb : f n ≤ B) :
    (∑ t ∈ range B, min n (U (t+1))) + (∑ i ∈ range n, f i) = n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := (hf.monotone (by omega : n ≤ n+1)).trans hb
    have he (t : ℕ) : min (n+1) (U (t+1)) =
        min n (U (t+1)) + if f n < t+1 then 1 else 0 := by
      have := h (t+1) n
      split <;> omega
    simp_rw [he]
    rw [sum_add_distrib, sum_range_succ (f:=f), Nat.succ_mul]
    have := prefix_indicator_Q B (f n) hn
    have := ih hn
    omega

/-- Choose the lengths of the two prefixes constituting the first n terms of
a sorted merge, without committing to a tie-breaking order in the merge. -/
lemma cut_merge_Q {l v L V : ℕ → ℕ}
    (hl : ∀ n i, i < L n ↔ l i < n) (hv : ∀ n i, i < V n ↔ v i < n)
    (n : ℕ) : ∃ b d : ℕ, b+d=n ∧ ∀ t,
      min n (L t + V t) = min b (L t) + min d (V t) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,d,he,h⟩ := ih
    rcases le_total (l b) (v d) with hlt|hlt
    · refine ⟨b+1,d,by omega,fun t => ?_⟩
      have h₀ := h t
      have h₁ := hl t b
      have h₂ := hv t d
      omega
    · refine ⟨b,d+1,by omega,fun t => ?_⟩
      have h₀ := h t
      have h₁ := hl t b
      have h₂ := hv t d
      omega

lemma sum_bounded_head_Q (f g : ℕ → ℕ) (H B : ℕ) (hh : H ≤ B)
    (h : ∀ t, H ≤ t → f t ≤ g t) :
    (∑ t ∈ range B, f t) ≤ (∑ t ∈ range B, g t) + ∑ t ∈ range H, f t := by
  induction B,hh using Nat.le_induction with
  | base => omega
  | succ B hb ih =>
    rw [sum_range_succ, sum_range_succ g]
    have := h B hb
    omega

lemma crowded_sum_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n)
    (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ) (hh : ∀ t, H ≤ t → U t ≤ L t + V t) (n : ℕ) :
    ∃ b d, b+d=n ∧
      (∑ i ∈ range b, l i) + (∑ i ∈ range d, v i) ≤
        (∑ i ∈ range n, u i) + ∑ t ∈ range H, U (t+1) := by
  obtain ⟨b,d,he,h⟩ := cut_merge_Q hl hv n
  let B := H+u n+l b+v d
  have ha := sum_bounded_head_Q (fun t => min n (U (t+1)))
      (fun t => min b (L (t+1)) + min d (V (t+1))) H B
      (by dsimp [B]; omega) (by
        intro t ht
        rw [← h]
        exact min_le_min le_rfl (hh (t+1) (by omega)))
  rw [sum_add_distrib] at ha
  have h₀ := layers_Q hu u' B n (by dsimp [B]; omega)
  have h₁ := layers_Q hl l' B b (by dsimp [B]; omega)
  have h₂ := layers_Q hv v' B d (by dsimp [B]; omega)
  have h₃ : b*B+d*B=n*B := by rw [← Nat.add_mul,he]
  have h₄ : (∑ t ∈ range H, min n (U (t+1))) ≤ ∑ t ∈ range H, U (t+1) :=
    sum_le_sum fun _ _ => min_le_right _ _
  exact ⟨b,d,he,by omega⟩

lemma sparse_sum_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n)
    (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ) (hh : ∀ t, H ≤ t → L t + V t < U t) (b d : ℕ) :
    (∑ i ∈ range (b+d+1), u i) ≤
      (∑ i ∈ range b, l i) + (∑ i ∈ range d, v i) +
      ∑ t ∈ range H, (L (t+1)+V (t+1)+1) := by
  let B := H+u (b+d+1)+l b+v d
  have ha := sum_bounded_head_Q
      (fun t => min b (L (t+1)) + min d (V (t+1)) + 1)
      (fun t => min (b+d+1) (U (t+1))) H B (by dsimp [B]; omega) (by
        intro t ht
        have := hh (t+1) (by omega)
        omega)
  rw [sum_add_distrib, sum_add_distrib] at ha
  have h₀ := layers_Q hu u' B (b+d+1) (by dsimp [B]; omega)
  have h₁ := layers_Q hl l' B b (by dsimp [B]; omega)
  have h₂ := layers_Q hv v' B d (by dsimp [B]; omega)
  have h₃ : b*B+d*B+B=(b+d+1)*B := by ring
  have h₄ : (∑ t ∈ range H, (min b (L (t+1)) + min d (V (t+1)) + 1)) ≤
      ∑ t ∈ range H, (L (t+1)+V (t+1)+1) := sum_le_sum fun _ _ => by omega
  have : (∑ _t ∈ range B, (1:ℕ)) = B := by simp
  omega

lemma twice_tri_Q (n : ℕ) : 2*(∑ i ∈ range n, i)+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

lemma stream_cost_Q (u : ℕ → ℕ) (n k : ℕ) :
    2*(∑ i ∈ range n, (u i+k*(i+1))) =
      2*(∑ i ∈ range n, u i) + k*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ u]
    nlinarith

/-- Once all but a bounded initial part is covered, the difference of the
counts is monotone. Either the merge is eventually crowded or the two streams
must eventually be disjoint. -/
lemma stream_cases_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n) (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ)
    (cover : ∀ t, H ≤ t → (∃ i, u i=t) → (∃ i, l i=t) ∨ ∃ i, v i=t) :
    (∃ B, ∀ t, B ≤ t → U t ≤ L t+V t) ∨
    (∃ B, (∀ t, B ≤ t → L t+V t < U t) ∧ ∀ i j, B ≤ i → v i ≠ l j) := by
  have h (n : ℕ) (hn : H ≤ n) :
      U (n+1)+L n+V n ≤ U n+L (n+1)+V (n+1) := by
    obtain ⟨h₁,h₂,h₃⟩ := count_unit_Q hu u' n
    obtain ⟨h₄,_,h₅⟩ := count_unit_Q hl l' n
    obtain ⟨h₆,_,h₇⟩ := count_unit_Q hv v' n
    by_cases he : U n < U (n+1)
    · rcases cover n hn (h₃.mp he) with hm|hm
      · have := h₅.mpr hm
        omega
      · have := h₇.mpr hm
        omega
    omega
  have mono (n t : ℕ) (hn : H ≤ n) (ht : n ≤ t) :
      U t + L n + V n ≤ U n + L t + V t := by
    induction t,ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      have := h t (by omega)
      omega
  by_cases big : ∃ n, H ≤ n ∧ U n ≤ L n + V n
  · obtain ⟨n,hn,he⟩ := big
    exact Or.inl ⟨n,fun t ht => by have := mono n t hn ht; omega⟩
  have pos (t : ℕ) (ht : H ≤ t) : L t+V t < U t :=
    Nat.lt_of_not_ge fun he => big ⟨t,ht,he⟩
  classical
  have hex : ∃ k, ∃ t, H ≤ t ∧ U t = L t + V t + k :=
    ⟨U H - (L H + V H), H,le_rfl,by have := pos H le_rfl; omega⟩
  obtain ⟨B,hB,hb⟩ := Nat.find_spec hex
  refine Or.inr ⟨B,fun t ht => pos t (by omega),?_⟩
  intro i j hi he
  have ht : B ≤ v i := hi.trans (v'.id_le i)
  have ha := mono B (v i) hB ht
  have h₁ := (count_unit_Q hu u' (v i)).2.1
  have h₂ := (count_unit_Q hl l' (v i)).2.2.mpr ⟨j,he.symm⟩
  have h₃ := (count_unit_Q hv v' (v i)).2.2.mpr ⟨i,rfl⟩
  have h₄ := pos (v i+1) (by omega)
  let k := U (v i+1)-(L (v i+1)+V (v i+1))
  have he' : U (v i+1) = L (v i+1)+V (v i+1)+k := by dsimp [k]; omega
  have h₅ : Nat.find hex ≤ k := Nat.find_min' hex ⟨v i+1,by omega,he'⟩
  omega

lemma stream_gap_Q {u : ℕ → ℕ} (u' : StrictMono u)
    {a b : ℕ} (h : a ≤ b) : u a+b ≤ u b+a := by
  induction b,h using Nat.le_induction with
  | base => omega
  | succ b h ih => have := u' (by omega : b < b+1); omega

/-- B in the previous lemma rules out coincidences between v and l late
enough. The gap from v(i) to v(i+1) is h+2 with h=u(i+1)-u(i) ≥ 1.
At most h terms of l fit strictly between them, since their spacing is two
or more. -/
lemma disjoint_bound_Q (u L : ℕ → ℕ) (u' : StrictMono u)
    (hl : ∀ n i, i < L n ↔ u i+1*(i+1) < n)
    (B : ℕ) (dis : ∀ i j, B ≤ i → u i+2*(i+1) ≠ u j+1*(j+1)) :
    ∃ C : ℕ, ∀ i j, j < u i+C ∨ 2*i < u j+C := by
  let v (i : ℕ) := u i+2*(i+1)
  let A (i : ℕ) := L (v i)
  have h (i : ℕ) (hi : B ≤ i) : A (i+1)+u i ≤ A i+u (i+1) := by
    let k := A i + u (i+1) - u i
    have h₀ : u i < u (i+1) := u' (by omega)
    have hk : A i ≤ k := by dsimp [k]; omega
    have h₁ : ¬ A i < L (v i) := lt_irrefl _
    have h₂ := (hl _ _).not.mp h₁
    have h₃ := dis i (A i) hi
    have h₄ := stream_gap_Q u' hk
    have h₅ : ¬ k < L (v (i+1)) := by
      rw [hl]
      dsimp [v,k] at *
      omega
    change L (v (i+1))+u i ≤ A i+u (i+1)
    dsimp [k] at h₅
    omega
  have h' (i : ℕ) : A i ≤ u i+A B := by
    rcases le_total B i with hi|hi
    · induction i,hi using Nat.le_induction with
      | base => omega
      | succ i hi ih => have := h i hi; omega
    · by_contra! hn
      have h₁ : A B < L (v i) := by change A B < A i; omega
      have h₂ := (hl _ _).mp h₁
      have h₃ : ¬ A B < L (v B) := lt_irrefl _
      have h₄ := (hl _ _).not.mp h₃
      have h₅ := u'.monotone hi
      dsimp [v] at h₂ h₄
      omega
  refine ⟨A B+1,fun i j => ?_⟩
  by_cases hj : j < u i + A B + 1
  · exact Or.inl hj
  right
  have h₁ := h' i
  have h₂ : ¬ u i+A B < L (v i) := by change ¬ u i+A B < A i; omega
  have h₃ := (hl _ _).not.mp h₂
  have h₄ := u'.monotone (by omega : u i+A B ≤ j)
  dsimp [v] at h₃
  omega

lemma count_below_Q (m n : ℕ) : (∑ i ∈ range n, if i < m then (1:ℕ) else 0) ≤ m := by
  have h : (range n).filter (fun i => i < m) ⊆ range m :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_filter]
  simpa using card_le_card h

lemma rectangle_Q (u : ℕ → ℕ) (C : ℕ)
    (h : ∀ i j, j < u i+C ∨ 2*i < u j+C) (n m : ℕ) :
    4*n*m ≤ 2*(2*∑ i ∈ range n, u i) + (2*∑ j ∈ range m, u j)
      + 4*(C+1)*(n+m) := by
  let a (i j : ℕ) := if j < u i+C then (1:ℕ) else 0
  let b (j i : ℕ) := if i < (u j+C+1)/2 then (1:ℕ) else 0
  have ha : (∑ i ∈ range n, ∑ j ∈ range m, a i j) ≤
      (∑ i ∈ range n, u i)+n*C := by
    have := sum_le_sum (s:=range n) (fun i _ => count_below_Q (u i+C) m)
    simpa [a,sum_add_distrib] using this
  have hb : 2*(∑ j ∈ range m, ∑ i ∈ range n, b j i) ≤
      (∑ j ∈ range m, u j) + m*(C+1) := by
    have h₁ (j : ℕ) : 2*(∑ i ∈ range n, b j i) ≤ u j+(C+1) := by
      have h₂ := count_below_Q ((u j+C+1)/2) n
      dsimp [b]
      omega
    have := sum_le_sum (s:=range m) (fun j _ => h₁ j)
    rw [mul_sum]
    simpa [sum_add_distrib] using this
  have hc : (∑ _i ∈ range n, ∑ _j ∈ range m, (1:ℕ)) ≤
      ∑ i ∈ range n, ∑ j ∈ range m, (a i j+b j i) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have := h i j
    dsimp [a,b]
    split <;> split <;> omega
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hc
  rw [sum_comm (s:=range n) (t:=range m) (f:=fun i j => b j i)] at hc
  nlinarith

/-- Lower bound for the sum of distinct natural numbers. -/
lemma set_low_Q (S : Finset ℕ) (N : ℕ) (hN : S.card=N) :
    (∑ i ∈ range N, i) ≤ ∑ i ∈ S, i := by
  let A := range N
  have h : (A \ S).card = (S \ A).card := by
    rw [card_sdiff_comm]
    simp [A,hN]
  have h₁ : (∑ i ∈ A \ S, i) ≤ ∑ _i ∈ A \ S, N := by
    apply sum_le_sum
    intro i hi
    exact (mem_range.mp (mem_sdiff.mp hi).1).le
  have h₂ : (∑ _i ∈ S \ A, N) ≤ ∑ i ∈ S \ A, i := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun hl => (mem_sdiff.mp hi).2 (mem_range.mpr hl)
  simp only [sum_const,smul_eq_mul,h] at h₁ h₂
  have h₃ := sum_sdiff (inter_subset_left (s₁:=A) (s₂:=S)) (f:=fun i => i)
  have h₄ := sum_sdiff (inter_subset_right (s₁:=A) (s₂:=S)) (f:=fun i => i)
  have ha : A \ (A ∩ S) = A \ S := by ext; simp
  have hb : S \ (A ∩ S) = S \ A := by ext; simp
  rw [ha] at h₃
  rw [hb] at h₄
  change (∑ i ∈ A, i) ≤ _
  omega

/-- Every position outside the u-stream is the larger endpoint of a pair
of positive even difference. Its partner is g s, and all partners and all
positive differences are separately distinct. -/
lemma packing_Q (u g : ℕ → ℕ) (u' : StrictMono u) (gi : Function.Injective g)
    (hg : ∀ i, g (u i) ≤ u i+2*i)
    (hpos : ∀ s, (¬ ∃ i, u i=s) → ∃ d : ℕ, g s+2*(d+1)=s)
    (huniq : ∀ s t, s+g t=t+g s → g s < s → s=t)
    (M K : ℕ) : ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i) := by
  let A (k : ℕ) := (range k).image u
  have hA (k : ℕ) : (A k).card=k := by simp [A,card_image_of_injective _ u'.injective]
  have hsub : A M ⊆ range (u M) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (u' (mem_range.mp hi))
  let R := range (u M) \ A M
  let N := R.card
  have hcut : N+M=u M := by
    dsimp [N,R]
    rw [card_sdiff_of_subset hsub,card_range,hA]
    exact Nat.sub_add_cancel (u'.id_le M)
  have hout (s : ℕ) (hs : s ∈ R) : ¬ ∃ i, u i=s := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hs
    rintro ⟨i,rfl⟩
    exact hn (mem_image.mpr ⟨i,mem_range.mpr ((u'.lt_iff_lt).mp (mem_range.mp hi)),rfl⟩)
  let d (s : ℕ) := (s-g s)/2-1
  have hd (s : ℕ) (hs : s ∈ R) : g s + 2*(d s+1)=s := by
    obtain ⟨e,he⟩ := hpos s (hout s hs)
    dsimp [d]
    omega
  have hd' : Set.InjOn d ↑R := by
    intro s hs t ht he
    have := hd s hs
    have := hd t ht
    exact huniq s t (by omega) (by omega)
  have hsmall := set_low_Q (R.image d) N (card_image_iff.mpr hd')
  rw [sum_image hd'] at hsmall
  have hsum₁ : (∑ s ∈ R, g s) + N*(N+1) ≤ ∑ s ∈ R, s := by
    have he := sum_congr (s₁:=R) rfl (fun s hs => hd s hs)
    rw [sum_add_distrib,← mul_sum,sum_add_distrib] at he
    simp only [sum_const,smul_eq_mul,mul_one] at he
    have := twice_tri_Q N
    change (∑ s ∈ R, g s) + 2*((∑ s ∈ R, d s)+N) = _ at he
    nlinarith
  have dis : Disjoint R (A K) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨i,_,he⟩ := mem_image.mp ht
    exact hout s hs ⟨i,he⟩
  have hsmall' := set_low_Q ((R ∪ A K).image g) (N+K) (by
    rw [card_image_of_injective _ gi,card_union_of_disjoint dis,hA])
  rw [sum_image gi.injOn, sum_union dis, show A K = (range K).image u from rfl,
      sum_image u'.injective.injOn] at hsmall'
  have hsum₂ : (∑ i ∈ range K, g (u i)) ≤ (∑ i ∈ range K, u i)+2*(∑ i ∈ range K, i) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => hg _
  have hsum₃ := sum_sdiff hsub (f:=fun i => i)
  change (∑ s ∈ R, s) + (∑ i ∈ (range M).image u, i) = _ at hsum₃
  rw [sum_image u'.injective.injOn,← hcut] at hsum₃
  refine ⟨N,?_⟩
  rw [Nat.mul_assoc 2 N]
  omega

/-- Prepending C artificial terms translates both real coordinates by C.
This removes the offset in the shifts induced by the missing column C+1. -/
lemma shifted_Q (r a₀ : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (ha : StrictMono a₀) (he : ∀ i, r (a₀ i)=a₀ i+i) (C : ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      (∀ j, u (j+C)=a₀ j+C) ∧ (∀ i, i < C → u i=i) ∧
      ∀ M K, ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i) := by
  let u (i : ℕ) := if i < C then i else a₀ (i-C)+C
  let g (s : ℕ) := if s < C then s else 2*r (s-C)-(s-C)+C
  have hu (i : ℕ) : u (i+C)=a₀ i+C := by simp [u]
  have hu' (i : ℕ) (hi : i < C) : u i=i := by simp [u,hi]
  have u' : StrictMono u := by
    intro i j h
    by_cases hi : i < C
    · rw [hu' i hi]
      dsimp [u]
      split <;> omega
    dsimp [u]
    rw [if_neg hi, if_neg (by omega)]
    exact Nat.add_lt_add_right (ha (by omega : i-C < j-C)) _
  have g' (s : ℕ) : g (s+C) + s = 2*r s + C := by
    have := (hr s).1
    simp [g]
    omega
  have gi : Function.Injective g := by
    intro s t h
    by_cases hs : s < C
    · dsimp [g] at h
      split_ifs at h <;> omega
    by_cases ht : t < C
    · dsimp [g] at h
      split_ifs at h
      omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hs)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt ht)
    have := g' x
    have := g' y
    have he' := projection_inj_Y r hr x y (Or.inr (by omega))
    omega
  refine ⟨u,u',hu,hu',packing_Q u g u' gi ?_ ?_ ?_⟩
  · intro i
    rcases lt_or_ge i C with hi|hi
    · rw [hu' i hi]
      simp [g,hi]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [hu]
    have := g' (a₀ j)
    have := he j
    omega
  · intro s hs
    have hsc : C ≤ s := by
      by_contra! h
      exact hs ⟨s,hu' s h⟩
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hsc
    have hxr : r x < x := by
      by_contra! h
      let j := r x-x
      have h₁ := he j
      have h₂ := projection_inj_Y r hr x (a₀ j) (Or.inl (by dsimp [j] at *; omega))
      exact hs ⟨j+C,by rw [hu,h₂]⟩
    have := g' x
    exact ⟨x-r x-1,by omega⟩
  · intro s t h hs
    have hsc : C ≤ s := by
      by_contra! h₀
      simp [g,h₀] at hs
    have htc : C ≤ t := by
      by_contra! h₀
      have h₁ : g t=t := by simp [g,h₀]
      omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hsc
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' htc
    have := g' x
    have := g' y
    have he' := projection_inj_Y r hr x y (Or.inl (by omega))
    omega

/- The constants are real only to keep the elementary quadratic identities legible.
   No convergence or density assumptions are involved. P will stand for twice a
   prefix sum. -/

lemma sqrt_bounds_Q : (7:ℝ)/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma lower_quadratic_Q (s b d : ℝ) (hs : s^2 = 2) :
    s*(b+d)^2 ≤ s*b^2+s*d^2+b^2+2*d^2 := by
  have h := sq_nonneg (b-s*d)
  linear_combination h + d^2 * hs

lemma rounded_quadratic_Q (s : ℝ) (hs : s^2 = 2)
    (hs₁ : 7/5 < s) (hs₂ : s < 3/2) (N : ℕ) :
    ∃ b d : ℕ, b+d=N ∧
      s*b^2+s*d^2+(b:ℝ)^2+2*(d:ℝ)^2 ≤ s*N^2+9 := by
  let d := ⌊(s-1)*N⌋₊
  have hN : (0:ℝ) ≤ N := by positivity
  have hd : (d:ℝ) ≤ (s-1)*N := Nat.floor_le (by nlinarith)
  have hd' : (s-1)*N < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdN : d ≤ N := by exact_mod_cast (by nlinarith : (d:ℝ) ≤ N)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hdN
  have he : (b:ℝ)+d = N := by exact_mod_cast (by omega : b+d=N)
  refine ⟨b,d,by omega,?_⟩
  have hr : (0:ℝ) ≤ b-s*d ∧ (b:ℝ)-s*d ≤ 3 := by
    have hx : (b:ℝ)-s*d = (s+1)*((s-1)*N-d) := by
      linear_combination he - (N:ℝ) * hs
    rw [hx]
    constructor <;> nlinarith
  have h : ((b:ℝ)-s*d)^2 ≤ 9 := by nlinarith [hr.1,hr.2]
  rw [← he]
  linear_combination h - (d:ℝ)^2 * hs

lemma upper_quadratic_Q (s : ℝ) (hs : s^2=2)
    (hs₁ : 7/5 < s) (hs₂ : s < 3/2) (M : ℕ) (hM : 0 < M) :
    ∃ K : ℕ, K < M ∧
      (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2 + s*K^2 ≤ s*M^2+4 := by
  let K := ⌊(3-2*s)*M⌋₊
  have hm : (0:ℝ) < M := by positivity
  have hK : (K:ℝ) ≤ (3-2*s)*M := Nat.floor_le (by nlinarith)
  have hK' : (3-2*s)*M < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hlt : K < M := by exact_mod_cast (by nlinarith : (K:ℝ) < M)
  refine ⟨K,hlt,?_⟩
  have h₀ : ((K:ℝ)-(3-2*s)*M)^2 ≤ 1 := by
    have ha : (K:ℝ)-(3-2*s)*M ≤ 0 := by linarith
    have hb : -1 < (K:ℝ)-(3-2*s)*M := by linarith
    nlinarith
  have h : (3+2*s) * ((K:ℝ)-(3-2*s)*M)^2 ≤ 8 := by nlinarith
  linear_combination h/2 + (2*((3:ℝ)-2*s)*(M:ℝ)^2 - 4*M*K) * hs

lemma prefix_upper_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
    (pack : ∀ M K : ℕ, P M ≤ P K + (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2)
    (M : ℕ) : P M ≤ Real.sqrt 2 * M^2 + 4*M := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M = 0
    · simp [hM,h0]
    obtain ⟨K,hK,h⟩ := upper_quadratic_Q s hs sqrt_bounds_Q.1 sqrt_bounds_Q.2 M
      (Nat.pos_of_ne_zero hM)
    have h₁ : (K:ℝ)+1 ≤ M := by exact_mod_cast hK
    change P M ≤ s * M^2 + 4*M
    have hk : P K ≤ s*K^2+4*K := ih K hK
    linarith [pack M K]

/-- If the two streams were numerous enough to cover the entire initial
sequence up to bounded cost, every application of the inequality would
improve a linear lower bound on the error term. -/
lemma crowded_Q (P : ℕ → ℝ) (h0 : P 0 = 0) (hP : ∀ n, 0 ≤ P n)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (C : ℝ) (_hc : 0 ≤ C)
    (cover : ∀ n : ℕ, ∃ b d : ℕ, b+d=n ∧
      P b+P d+(b:ℝ)*(b+1)+2*d*(d+1) ≤ P n+C) : False := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  have rec' (n : ℕ) : ∃ b d : ℕ, b+d=n ∧
      (P b - s*b^2) + (P d - s*d^2) + n ≤ P n - s*n^2 + C := by
    obtain ⟨b,d,h,h₁⟩ := cover n
    refine ⟨b,d,h,?_⟩
    subst n
    push_cast at *
    linarith [lower_quadratic_Q s b d hs, Nat.cast_nonneg (α:=ℝ) d]
  have base (n : ℕ) : -(2*C)*n ≤ P n - s*n^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ C
      · have h : s*n^2 ≤ 2*C*n := by
          have : (0:ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hn this,
            mul_le_mul_of_nonneg_right hs₂.le (sq_nonneg (n:ℝ))]
        linarith [hP n]
      obtain ⟨b,d,h,h₁⟩ := rec' n
      have hb : b < n := by
        by_contra! h₂
        have eb : b=n := by omega
        have ed : d=0 := by omega
        rw [eb,ed,h0] at h₁
        norm_num at h₁
        linarith
      have hd : d < n := by
        by_contra! h₂
        have eb : b=0 := by omega
        have ed : d=n := by omega
        rw [eb,ed,h0] at h₁
        norm_num at h₁
        linarith
      have he : (b:ℝ)+d=n := by exact_mod_cast h
      linarith [ih b hb, ih d hd, congrArg (fun t => 2*C*t) he]
  have step (k : ℕ) : ∃ D : ℝ, ∀ n : ℕ, ((k:ℝ)-2*C)*n-D ≤ P n - s*n^2 := by
    induction k with
    | zero => exact ⟨0, fun n => by simpa using base n⟩
    | succ k ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨2*D+C,fun n => ?_⟩
      obtain ⟨b,d,h,h₁⟩ := rec' n
      subst n
      push_cast at *
      linarith [hD b,hD d]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C+5)
  obtain ⟨D,hD⟩ := step k
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have h : P n ≤ s*n^2+4*n := upper n
  nlinarith [hD n,Nat.cast_nonneg (α:=ℝ) n]

lemma rect_lower_Q (P : ℕ → ℝ)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (B : ℝ) (hb : 0 ≤ B)
    (rect : ∀ n m : ℕ, 4*(n:ℝ)*m ≤ 2*P n+P m+B*(n+m)) (n : ℕ) :
    Real.sqrt 2 * n^2-(3*B+8)*n-2 ≤ P n := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  let m := ⌊s*n⌋₊
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hm : (m:ℝ) ≤ s*n := Nat.floor_le (by nlinarith)
  have hm' : s*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : (s*n-m)^2 ≤ 1 := by nlinarith
  have h : s*((n:ℝ)^2) ≤ 2*(n:ℝ)*m - (s/2)*m^2 + 1 := by
    have hh : s/2*(s*n-m)^2 ≤ 1 := by nlinarith
    linear_combination hh + ((n:ℝ)*m-s/2*n^2) * hs
  have hu : P m ≤ s*m^2+4*m := upper m
  have hm₂ : (m:ℝ) ≤ 2*n := by nlinarith
  have hh₁ := rect n m
  change s*n^2 - _ - _ ≤ P n
  nlinarith [mul_le_mul_of_nonneg_left hm₂ hb]

/-- In the opposite case the extra term in the prefix length improves a
linear upper bound at every iteration. -/
lemma sparse_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (B : ℝ) (hb : 0 ≤ B)
    (rect : ∀ n m : ℕ, 4*(n:ℝ)*m ≤ 2*P n+P m+B*(n+m))
    (C : ℝ) (hc : 0 ≤ C)
    (split : ∀ b d : ℕ, P (b+d+1) ≤ P b+P d+(b:ℝ)*(b+1)+2*d*(d+1)+C) :
    False := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  have step (k : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, P n ≤ s*n^2+(4-k/2:ℝ)*n+D := by
    induction k with
    | zero => exact ⟨0,le_rfl,fun n => by simpa using upper n⟩
    | succ k ih =>
      obtain ⟨D,hD,h⟩ := ih
      have hk := Nat.cast_nonneg (α:=ℝ) k
      refine ⟨2*D+C+15+k,by linarith,?_⟩
      rintro (_|n)
      · simp only [h0,Nat.cast_zero]
        linarith
      obtain ⟨b,d,hbd,hq⟩ := rounded_quadratic_Q s hs hs₁ hs₂ n
      subst n
      have hl := split b d
      push_cast at *
      have h₁ := Nat.cast_nonneg (α:=ℝ) b
      have h₂ := Nat.cast_nonneg (α:=ℝ) d
      linarith [h b,h d, mul_le_mul_of_nonneg_right hs₁.le h₁,
        mul_le_mul_of_nonneg_right hs₁.le h₂]
  obtain ⟨k,hk⟩ := exists_nat_gt (6*B+26)
  obtain ⟨D,_,hD⟩ := step k
  obtain ⟨n,hn⟩ := exists_nat_gt (D+2)
  have hl : s*n^2-(3*B+8)*n-2 ≤ P n := rect_lower_Q P upper B hb rect n
  nlinarith [hD n,Nat.cast_nonneg (α:=ℝ) n]

/-- A packing inequality and a tail covering are incompatible. All shifts in
this lemma are integral. The +1 in the two shifts is essential. -/
lemma impossible_stream_Q (u : ℕ → ℕ) (u' : StrictMono u)
    (pack : ∀ M K, ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i))
    (H : ℕ)
    (cover : ∀ t, H ≤ t → (∃ i, u i=t) →
      (∃ i, u i+1*(i+1)=t) ∨ ∃ i, u i+2*(i+1)=t) : False := by
  let l (i : ℕ) := u i + 1*(i+1)
  let v (i : ℕ) := u i + 2*(i+1)
  have l' : StrictMono l := by
    intro a b hab
    have := u' hab
    dsimp [l]
    omega
  have v' : StrictMono v := by
    intro a b hab
    have := u' hab
    dsimp [v]
    omega
  obtain ⟨U,hu⟩ := count_stream_Q u u'
  obtain ⟨L,hl⟩ := count_stream_Q l l'
  obtain ⟨V,hv⟩ := count_stream_Q v v'
  let p (n : ℕ) := 2*(∑ i ∈ range n, u i)
  let P (n : ℕ) := (p n : ℝ)
  have hz : P 0 = 0 := by simp [P,p]
  have bound (M K : ℕ) :
      P M ≤ P K + (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2 := by
    obtain ⟨N,hn⟩ := pack M K
    have h₁ := twice_tri_Q (N+K)
    have h₂ := twice_tri_Q (N+M)
    have h₃ := twice_tri_Q K
    have h₄ : p M + 2*N*N + 2*N*K ≤ p K + M*M + K*K + 2*N*M := by
      dsimp [p]
      nlinarith
    have hc : P M + 2*(N:ℝ)*N + 2*N*K ≤ P K + M*M+ K*K+2*N*M := by
      dsimp [P]
      exact_mod_cast h₄
    nlinarith [sq_nonneg ((M:ℝ)-K-2*N)]
  have upper := prefix_upper_Q P hz bound
  have hc (b d : ℕ) :
      2*((∑ i ∈ range b, l i)+(∑ i ∈ range d, v i)) =
      p b+p d+b*(b+1)+2*d*(d+1) := by
    dsimp [p,l,v]
    rw [Nat.mul_add,stream_cost_Q,stream_cost_Q]
    ring
  rcases stream_cases_Q hu hl hv u' l' v' H cover with ⟨B,h⟩|⟨B,h,dis⟩
  · let K := 2*(∑ t ∈ range B, U (t+1))
    refine crowded_Q P hz (fun n => Nat.cast_nonneg _) upper K (by positivity) ?_
    intro n
    obtain ⟨b,d,he,h₁⟩ := crowded_sum_Q hu hl hv u' l' v' B h n
    refine ⟨b,d,he,?_⟩
    have h₂ : p b+p d+b*(b+1)+2*d*(d+1) ≤ p n+K := by
      rw [← hc]
      dsimp [p,K]
      omega
    dsimp [P]
    exact_mod_cast h₂
  · obtain ⟨C,hC⟩ := disjoint_bound_Q u L u' hl B dis
    let K := 2*(∑ t ∈ range B, (L (t+1)+V (t+1)+1))
    refine sparse_Q P hz upper (4*((C:ℝ)+1)) (by positivity) ?_ K (by positivity) ?_
    · intro n m
      dsimp [P,p]
      exact_mod_cast rectangle_Q u C hC n m
    · intro b d
      have h₁ := sparse_sum_Q hu hl hv u' l' v' B h b d
      have h₂ : p (b+d+1) ≤ p b+p d+b*(b+1)+2*d*(d+1)+K := by
        rw [← hc]
        dsimp [p,K]
        omega
      dsimp [P]
      exact_mod_cast h₂

lemma finite_band_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (D : ℕ) : ∃ K : ℕ, ∀ t, r t < t → t ≤ r t+D → r t ≤ K := by
  induction D with
  | zero => exact ⟨0,fun t ht ht' => by omega⟩
  | succ D ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hex : ∃ s, s=r s+(D+1)
    · obtain ⟨s,hs⟩ := hex
      refine ⟨K+r s,fun t ht ht' => ?_⟩
      by_cases h : t ≤ r t+D
      · have := hK t ht h
        omega
      have := projection_inj_Y r hr t s (Or.inl (by omega))
      subst t
      omega
    exact ⟨K,fun t ht ht' => hK t ht (by
      by_contra! h
      exact hex ⟨t,by omega⟩)⟩

/-- A missing positive column induces a tail covering. At row s-(C+1)
the cell in that column has first diagonal s. For s=a₀(j) it has no earlier
blocker on that diagonal. A blocker on the row or on the other diagonal
must be to the left, and sufficiently late it is in a nonpositive column. -/
lemma missing_cover_Q (r a₀ u : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (he : ∀ i, r (a₀ i)=a₀ i+i) (C : ℕ)
    (hu : ∀ i, u (i+C)=a₀ i+C) (hu' : ∀ i, i < C → u i=i)
    (miss : ∀ t, t ≠ r t+(C+1)) :
    ∃ H, ∀ x, H ≤ x → (∃ i, u i=x) →
      (∃ i, u i+1*(i+1)=x) ∨ ∃ i, u i+2*(i+1)=x := by
  obtain ⟨K,hK⟩ := finite_band_Q r hr C
  refine ⟨K+3*C+3,?_⟩
  rintro x hx ⟨i,rfl⟩
  have hi : C ≤ i := by
    by_contra! hi
    rw [hu' i hi] at hx
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [hu] at hx ⊢
  let s := a₀ j
  let n := s-(C+1)
  have hsn : n+(C+1)=s := by dsimp [n,s]; omega
  have hsn' : s ≤ 2*n := by dsimp [n,s]; omega
  have h₀ : n < r s := by
    have h := he j
    dsimp [n,s]
    omega
  obtain ⟨t,ht,h⟩ := earlier_zero_Q r hr n s hsn' h₀
  have h₁ := miss t
  have h₂ : t ≤ r t+C := by omega
  have h₃ : t ≤ r t := by
    by_contra! h₃
    have := hK t h₃ h₂
    dsimp [s] at *
    omega
  let b := r t-t
  have hb : r t=t+b := by dsimp [b]; omega
  have h₄ := he b
  have h₅ := projection_inj_Y r hr t (a₀ b) (Or.inl (by omega))
  have h₆ : u (b+C)=t+C := by rw [hu,h₅]
  by_cases h' : r t=n
  · exact Or.inl ⟨b+C,by rw [h₆]; dsimp [s] at *; omega⟩
  exact Or.inr ⟨b+C,by rw [h₆]; dsimp [s] at *; omega⟩

lemma all_zero_columns_Q (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=0 := by
  choose r hr using (fun s => actual_left_rays s 0)
  obtain ⟨a₀,ha,he⟩ := nonpositive_Q r hr
  have hex : ∃ s : ℕ, (s:ℤ)-r s=c := by
    rcases le_or_gt c 0 with hc|hc
    · exact ⟨a₀ (-c).toNat,by rw [he]; omega⟩
    let C := c.toNat-1
    have hC : c=(C:ℤ)+1 := by dsimp [C]; omega
    by_contra! hno
    obtain ⟨u,u',hu,hu',pack⟩ := shifted_Q r a₀ hr ha he C
    have miss (t : ℕ) : t ≠ r t+(C+1) := by
      have := hno t
      omega
    obtain ⟨H,cover⟩ := missing_cover_Q r a₀ u hr he C hu hu' miss
    exact impossible_stream_Q u u' pack H cover
  obtain ⟨s,rfl⟩ := hex
  obtain ⟨hs,h₁⟩ := hr s
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+((s:ℤ)-r s) = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    ring
  rw [hi,Int.toNat_natCast]
  exact h₁

/- Finite moments for a value whose column distances need not be ordered. -/

/-- An integer split with bounded quadratic error. -/
lemma rounding_Y (n : ℕ) :
    ∃ a d : ℕ, n=a+2*d ∧ 0 ≤ (a:ℝ)-Real.sqrt 2*d ∧
      (a:ℝ)-Real.sqrt 2*d ≤ 4 ∧ d ≤ a ∧ a ≤ 2*d+4 := by
  let s := Real.sqrt 2
  let d := ⌊(1-s/2)*n⌋₊
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hd : (d:ℝ) ≤ (1-s/2)*n := Nat.floor_le (by nlinarith)
  have hd' : (1-s/2)*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd₀ := Nat.cast_nonneg (α:=ℝ) d
  have hdn : 2*d ≤ n := by exact_mod_cast (by nlinarith : 2*(d:ℝ) ≤ n)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le' hdn
  have hA : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast ha
  have he : (a:ℝ)-s*d=(2+s)*((1-s/2)*n-d) := by
    linear_combination -hA + (n:ℝ)/2 * hs
  have hr : (0:ℝ) ≤ a-s*d ∧ (a:ℝ)-s*d ≤ 4 := by
    rw [he]
    constructor <;> nlinarith
  refine ⟨a,d,ha,hr.1,hr.2,?_,?_⟩
  · exact_mod_cast (by nlinarith [hr.1] : (d:ℝ) ≤ a)
  · exact_mod_cast (by nlinarith [hr.2] : (a:ℝ) ≤ 2*d+4)

/-- The two competing recursions for the centered moment cannot both hold.
The upper one forces arbitrarily negative linear slopes. Inserting one
such slope in the lower one bounds the moment from below by a constant. -/
lemma contradictory_Y (F : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ n : ℕ, -(n:ℝ)^2 ≤ F n ∧ F n ≤ (n:ℝ)^2+n)
    (h : ∀ n : ℕ, ∃ p a w : ℕ, n=p+a ∧ p ≤ 2*a ∧ a ≤ p+4 ∧ n ≤ 10*w+20 ∧
      F n ≤ F p+F a-n+B ∧ F a-F w-B*(n+1) ≤ F n) : False := by
  have hz := hf 0
  norm_num at hz
  have hbase (n : ℕ) : F n ≤ (B+1)*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ B
      · have := Nat.cast_nonneg (α:=ℝ) n
        nlinarith [(hf n).2]
      obtain ⟨p,a,_,he,_,_,_,h₁,_⟩ := h n
      have hp : p < n := by
        by_contra! hn'
        have hp : p=n := by omega
        have ha : a=0 := by omega
        rw [hp,ha] at h₁
        linarith
      have ha : a < n := by
        by_contra! hn'
        have hp : p=0 := by omega
        have ha : a=n := by omega
        rw [hp,ha] at h₁
        linarith
      have hₑ : (n:ℝ)=p+(a:ℝ) := by exact_mod_cast he
      linarith [ih p hp,ih a ha,congrArg (fun t => (B+1)*t) hₑ]
  have step (k : ℕ) : ∃ D : ℝ, ∀ n : ℕ, F n ≤ (B+1-k)*n+D := by
    induction k with
    | zero => exact ⟨0,fun n => by simpa using hbase n⟩
    | succ k ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨2*D+B,fun n => ?_⟩
      obtain ⟨p,a,_,he,_,_,_,h₁,_⟩ := h n
      subst n
      push_cast at *
      linarith [hD p,hD a]
  obtain ⟨k,hk⟩ := exists_nat_gt (12*B+15)
  obtain ⟨D,hD⟩ := step k
  let T := 30*(B+1)+D+20
  have hd : 0 ≤ D := by have := hD 0; norm_num at this; linarith
  have ht : 20 ≤ T := by dsimp [T]; linarith
  have lower (n : ℕ) : -T^2 ≤ F n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ T
      · nlinarith [(hf n).1,Nat.cast_nonneg (α:=ℝ) n]
      obtain ⟨p,a,w,he,_,ha,hw,_,h₂⟩ := h n
      have hn' : 20 < n := by exact_mod_cast (show (20:ℝ)<n by linarith)
      have hₐ : a<n := by omega
      have h₀ : (n:ℝ) ≤ 10*w+20 := by exact_mod_cast hw
      have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ B+1 by linarith)
      have h₃ := hD w
      have h₄ : (B+1-k)*(w:ℝ) ≤ -10*(B+1)*w := by
        nlinarith [Nat.cast_nonneg (α:=ℝ) w]
      have hnT : 30*(B+1)+D+20 < n := lt_of_not_ge hn
      linarith [ih a hₐ]
  obtain ⟨n,hn⟩ := exists_nat_gt (D+T^2)
  nlinarith [hD n,lower n,Nat.cast_nonneg (α:=ℝ) n]

lemma moment_Y (P Q R : ℕ → ℕ) (J M C : ℕ)
    (pbound : ∀ n, P n ≤ n*n+n)
    (center : ∀ p a, Q (p+a)+a+M*a ≤ P p+a*a+C)
    (far : ∀ a d, R (a+2*d)+2*d+M*(2*d) ≤ P a+2*d*d+C)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+J)*(a+J)+2*d*d+J)
    (crowded : ∀ n, P n ≤ Q n+R n+M*n+C) : False := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  let F (n : ℕ) := (P n:ℝ)-s/2*n^2
  let B := (100:ℝ)+3*C+(J:ℝ)^2+3*J+M
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hc (n : ℕ) : (P n:ℝ) ≤ Q n+(R n:ℝ)+M*n+C := by exact_mod_cast crowded n
  have hq (p a : ℕ) :
      (Q (p+a):ℝ)+a+M*a ≤ P p+(a:ℝ)*a+C := by exact_mod_cast center p a
  have hr (a d : ℕ) :
      (R (a+2*d):ℝ)+2*d+M*(2*(d:ℝ)) ≤ P a+2*(d:ℝ)*d+C := by exact_mod_cast far a d
  have hright (a d : ℕ) :
      ((a:ℝ)+2*d)*((a:ℝ)+2*d)+R a ≤
        (P (a+2*d):ℝ)+((a:ℝ)+J)*((a:ℝ)+J)+2*d*d+J := by exact_mod_cast right a d
  refine contradictory_Y F B hb ?_ ?_
  · intro n
    have hp : (P n:ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast pbound n
    dsimp [F]
    constructor <;> nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) (P n)]
  intro n
  obtain ⟨a,d,h₀,h₃,h₄,h₅,h₆⟩ := rounding_Y n
  obtain ⟨b,e,h₇,h₈,h₉,_,h₁₀⟩ := rounding_Y a
  change (0:ℝ) ≤ a-s*d at h₃
  change (a:ℝ)-s*d ≤ 4 at h₄
  change (0:ℝ) ≤ b-s*e at h₈
  change (b:ℝ)-s*e ≤ 4 at h₉
  have h₁₁ : ((a:ℝ)-s*d)^2 ≤ 16 := by nlinarith
  have h₁₂ : ((b:ℝ)-s*e)^2 ≤ 16 := by nlinarith
  refine ⟨2*d,a,2*e,by omega,by omega,by omega,by omega,?_,?_⟩
  · have hc₁ := hc n
    have hq₁ := hq (2*d) a
    have hr₁ := hr a d
    rw [show 2*d+a=n by omega] at hq₁
    rw [← h₀] at hr₁
    have hp : s/2*(2*(d:ℝ))^2+s/2*a^2+(a:ℝ)^2+2*d^2 ≤
        s/2*((a:ℝ)+2*d)^2+16 := by
      linear_combination h₁₁ - (d:ℝ)^2*hs
    dsimp [F,B]
    push_cast at *
    have hn : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast h₀
    rw [hn] at hc₁ ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) M,sq_nonneg (J:ℝ)]
  · have hp : (1-s/2)*((a:ℝ)+2*d)^2 - s/2*a^2 - 2*d^2 ≥ -16 := by
      have hm : (s-1)*((a:ℝ)-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg ((a:ℝ)-s*d)]
      linear_combination hm + (2*(a:ℝ)*d-(s-1)*d^2)*hs
    have hp' : s/2*(2*(e:ℝ))^2+(b:ℝ)^2 - (s-1)*((b:ℝ)+2*e)^2 ≤ 16 := by
      have hm : (2-s)*((b:ℝ)-s*e)^2 ≤ 16 := by nlinarith [sq_nonneg ((b:ℝ)-s*e)]
      linear_combination hm + (-2*(b:ℝ)*e-(2-s)*e^2)*hs
    have hc₁ := hc a
    have hq₁ := hq (2*e) b
    have hr₁ := hright a d
    rw [show 2*e+b=a by omega] at hq₁
    rw [← h₀] at hr₁
    dsimp [F,B]
    push_cast at *
    have hn : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast h₀
    have ha : (a:ℝ)=b+2*(e:ℝ) := by exact_mod_cast h₇
    rw [← ha] at hp'
    rw [hn]
    have hj := Nat.cast_nonneg (α:=ℝ) J
    have hₐ := Nat.cast_nonneg (α:=ℝ) a
    have hd := Nat.cast_nonneg (α:=ℝ) d
    have hc' := Nat.cast_nonneg (α:=ℝ) C
    have hm := Nat.cast_nonneg (α:=ℝ) M
    have hb' := Nat.cast_nonneg (α:=ℝ) b
    linarith [mul_nonneg hm hb',mul_nonneg hj hₐ,mul_nonneg hj hd,mul_nonneg hm hd,
      mul_nonneg (sq_nonneg (J:ℝ)) hₐ,mul_nonneg (sq_nonneg (J:ℝ)) hd,
      mul_nonneg hc' hₐ,mul_nonneg hc' hd]

lemma weight_full_Y (N : ℕ) : 2*(∑ s ∈ range N, (N-s)) = N*N+N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (∑ s ∈ range N, (N+1-s)) = ∑ s ∈ range N, (N-s+1) := by
      apply sum_congr rfl
      intro s hs
      have := mem_range.mp hs
      omega
    rw [sum_range_succ, h, sum_add_distrib]
    simp only [sum_const,card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
    nlinarith

lemma weight_cap_Y (S : Finset ℕ) (N : ℕ) :
    2*(∑ s ∈ S, (N-s)) ≤ N*N+N := by
  have h₀ := weight_full_Y N
  have h₁ : (∑ s ∈ S, (N-s)) ≤ ∑ s ∈ range N, (N-s) := by
    calc
      _ ≤ ∑ s ∈ S ∪ range N, (N-s) :=
        sum_le_sum_of_subset (subset_union_left)
      _ = _ := by
        symm
        refine sum_subset subset_union_right ?_
        intro i _ hi
        have := mem_range.not.mp hi
        omega
  omega

lemma positive_cap_Y (S D : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (fi : Set.InjOn f ↑S) (hp : ∀ s ∈ S, 0 < f s ∧ f s ∉ D)
    (hd : 0 ∉ D) :
    2*(∑ s ∈ S, (N-f s)) + N + 2*D.card*N ≤ N*N+2*(∑ i ∈ D, i) := by
  have dis : Disjoint (S.image f) D := by
    apply disjoint_left.mpr
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (hp s hs).2
  have hn : 0 ∉ S.image f ∪ D := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨s,hs,he⟩ := mem_image.mp h
      have := (hp s hs).1
      omega
    exact hd h
  have h := weight_cap_Y (insert 0 (S.image f ∪ D)) N
  rw [sum_insert hn,sum_union dis,sum_image fi] at h
  have h₁ : (∑ _i ∈ D, N) ≤ ∑ i ∈ D, (N-i+i) := by
    apply sum_le_sum
    intro i _
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h₁
  rw [Nat.mul_assoc 2 D.card]
  omega

lemma cut_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (p a : ℕ) : (∑ i ∈ U (p+a), (p-i)) = ∑ i ∈ U p, (p-i) := by
  symm
  apply sum_subset
  · intro i hi
    exact (hu _ _).mpr ⟨(hu _ _ |>.mp hi).1.trans_le (Nat.le_add_right _ _),(hu _ _ |>.mp hi).2⟩
  intro i hi hn
  exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hn ((hu _ _).mpr ⟨h,((hu _ _).mp hi).2⟩)))

lemma left_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (D : Finset ℕ) (hd : 0 ∉ D) (f : ℕ → ℕ)
    (hp : ∀ n i, i ∈ U n → 0 < f i ∧ f i ∉ D)
    (fi : ∀ n, Set.InjOn f ↑(U n)) (p a k : ℕ) :
    2*(∑ i ∈ U (p+k*a), (p+k*a-(i+k*f i)))+k*a+2*D.card*(k*a) ≤
      2*(∑ i ∈ U p, (p-i))+k*a*a+2*k*(∑ i ∈ D, i) := by
  have h := positive_cap_Y (U (p+k*a)) D f a (fi _) (hp _) hd
  have h₁ : (∑ i ∈ U (p+k*a), (p+k*a-(i+k*f i))) ≤
      ∑ i ∈ U (p+k*a), (p-i+k*(a-f i)) := by
    apply sum_le_sum
    intro i _
    rw [Nat.mul_sub]
    omega
  rw [sum_add_distrib,cut_weight_Y U hu,← mul_sum] at h₁
  have h₂ := Nat.mul_le_mul_left k h
  nlinarith

lemma right_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (J : ℕ) (f g q : ℕ → ℕ)
    (gi : Function.Injective g)
    (hc : ∀ n i, i ∈ U n → g i ≤ i+2*f i+J)
    (hq : ∀ n i, i ∈ range n \ U n → 0 < q i ∧ g i+2*q i ≤ i+J)
    (qi : ∀ n, Set.InjOn q ↑(range n \ U n)) (a d : ℕ) :
    (a+2*d)*(a+2*d)+2*(∑ i ∈ U a, (a-(i+2*f i))) ≤
      2*(∑ i ∈ U (a+2*d), (a+2*d-i))+(a+J)*(a+J)+2*d*d+J := by
  let N := a+2*d
  let W := range N \ U N
  have hu' : U N ⊆ range N := fun _ hi => mem_range.mpr ((hu _ _).mp hi).1
  have h₀ := weight_cap_Y ((range N).image g) (a+J)
  rw [sum_image gi.injOn,← sum_sdiff hu'] at h₀
  have h₁ := weight_full_Y N
  rw [← sum_sdiff hu'] at h₁
  have h₂ := positive_cap_Y W ∅ q d (qi N) (by
    intro i hi
    exact ⟨(hq N i hi).1,notMem_empty _⟩) (notMem_empty _)
  simp only [card_empty,mul_zero,zero_mul,add_zero,sum_empty] at h₂
  have hr : (∑ i ∈ W, (N-i)) ≤ ∑ i ∈ W, ((a+J-g i)+2*(d-q i)) := by
    apply sum_le_sum
    intro i hi
    have := (hq N i hi).2
    dsimp [N]
    omega
  rw [sum_add_distrib,← mul_sum] at hr
  have hl : (∑ i ∈ U a, (a-(i+2*f i))) ≤ ∑ i ∈ U N, (a+J-g i) := by
    calc
      _ ≤ ∑ i ∈ U a, (a+J-g i) := by
        apply sum_le_sum
        intro i hi
        have := hc a i hi
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro i hi
        obtain ⟨hi₁,hi₂⟩ := (hu _ _).mp hi
        exact (hu _ _).mpr ⟨by dsimp [N]; omega,hi₂⟩
  dsimp [W,N] at *
  rw [Nat.mul_assoc 2 d]
  omega

open scoped Classical

lemma periodic_mass_Y (U : ℕ → Prop) (H q : ℕ) (hq : 0 < q)
    (h : ∀ x, H ≤ x → (U (x+q) ↔ U x)) :
    ∃ m B : ℕ, ∀ n : ℕ,
      q*(2*∑ i ∈ (range n).filter U, (n-i)) ≤ m*n*n+B*n ∧
      m*n*n ≤ q*(2*∑ i ∈ (range n).filter U, (n-i))+B*n := by
  let A (n : ℕ) := ∑ i ∈ range n, if U i then (1:ℕ) else 0
  have hA (n : ℕ) : A (n+1) = A n + if U n then 1 else 0 := sum_range_succ _ _
  have hA' (n : ℕ) : A n ≤ n := by
    induction n with
    | zero => simp [A]
    | succ n ih => rw [hA]; split <;> omega
  let m := A (H+q)-A H
  have hm (n : ℕ) (hn : H ≤ n) : A (n+q)=A n + m := by
    induction n,hn using Nat.le_induction with
    | base =>
      have hle : A H ≤ A (H+q) := sum_le_sum_of_subset
        (range_mono (Nat.le_add_right _ _))
      dsimp [m]
      omega
    | succ n hn ih =>
      rw [show n+1+q=n+q+1 by omega,hA,hA n,ih,if_congr (h n hn) rfl rfl]
      omega
  let C := q*(H+q)+m*(H+q)
  have approx (n : ℕ) : q*A n ≤ m*n+C ∧ m*n ≤ q*A n+C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < H+q
      · have h₁ := Nat.mul_le_mul_left q ((hA' n).trans hn.le)
        have h₂ := Nat.mul_le_mul_left m hn.le
        dsimp [C]
        omega
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : q ≤ n)
      obtain ⟨h₁,h₂⟩ := ih t (by omega)
      rw [hm t (by omega),Nat.mul_add,Nat.mul_add m,Nat.mul_comm q m]
      omega
  let P (n : ℕ) := 2*∑ i ∈ (range n).filter U, (n-i)
  have hP (n : ℕ) : P (n+1)=P n+2*A (n+1) := by
    dsimp [P,A]
    rw [sum_filter,sum_filter]
    have he (i : ℕ) (hi : i ∈ range n) :
        (if U i then n+1-i else 0) =
        (if U i then n-i else 0)+(if U i then 1 else 0) := by
      have := mem_range.mp hi
      split <;> omega
    rw [sum_range_succ,sum_congr rfl he,sum_add_distrib,
        sum_range_succ (fun i => if U i then 1 else 0)]
    simp only [Nat.add_sub_cancel_left]
    ring
  refine ⟨m,2*C+m,?_⟩
  intro n
  change q*P n ≤ m*n*n+(2*C+m)*n ∧ m*n*n ≤ q*P n+(2*C+m)*n
  induction n with
  | zero => simp [P]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := approx (n+1)
    rw [hP]
    constructor <;> nlinarith [ih.1,ih.2]

/-- Extract the quadratic term by scaling an inequality by all natural
multiples. The linear and constant terms are arbitrary. -/
lemma principal_Y (A B C D : ℕ)
    (h : ∀ k : ℕ, A*k*k ≤ B*k*k+C*k+D) : A ≤ B := by
  by_contra! hn
  let k := C+D+2
  have hk : C+1 ≤ k := by dsimp [k]; omega
  have h₀ : D < k := by dsimp [k]; omega
  have h₁ := Nat.mul_le_mul_right k hk
  have h₂ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right k
    (show B+1 ≤ A by omega))
  nlinarith [h k]

lemma equal_squares_Y (q m : ℕ) (hq : 0 < q)
    (upper : ∀ a d : ℕ, m*(a+2*d)*(a+2*d) ≤
      m*(2*d)*(2*d)+m*a*a+q*a*a+2*q*d*d)
    (lower : ∀ p b d : ℕ, q*(p+b+2*d)*(p+b+2*d)+m*(p+b)*(p+b) ≤
      m*(p+b+2*d)*(p+b+2*d)+m*p*p+q*b*b+q*(p+b)*(p+b)+2*q*d*d) :
    False := by
  have hm : 0 < m := by
    by_contra! ht
    have := lower 0 0 1
    rw [show m=0 by omega] at this
    nlinarith
  have hu : 2*m*m ≤ q*q := by
    have h₀ := upper (2*m) q
    apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith
  have hl : q*q ≤ 2*m*m := by
    have h₀ := lower (q*q) (m*q) (m*(q+m))
    have h₁ : 0 < m*(q+m)*(3*q+2*m) := by positivity
    apply Nat.le_of_mul_le_mul_left _ h₁
    nlinarith
  have he : q^2=2*m^2 := by nlinarith
  apply irrational_sqrt_two.ne_rational q m
  push_cast
  have hr : (q:ℝ)^2 = 2*(m:ℝ)^2 := by exact_mod_cast he
  have hq' : (0:ℝ) < q := by positivity
  have hm' : (0:ℝ) < m := by positivity
  apply (eq_div_iff hm'.ne').mpr
  have h₁ : (Real.sqrt 2*m)^2 = (q:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hr]
  nlinarith [show (0:ℝ) ≤ Real.sqrt 2*m by positivity]

lemma irrational_Y (P Q R : ℕ → ℕ) (J C : ℕ)
    (center : ∀ p a, Q (p+a) ≤ P p+a*a)
    (far : ∀ a d, R (a+2*d) ≤ P a+2*d*d)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+J)*(a+J)+2*d*d+J)
    (cover : ∀ n, P n ≤ Q n+R n+C*n)
    (q m B : ℕ) (hq : 0 < q)
    (approx : ∀ n, q*P n ≤ m*n*n+B*n ∧ m*n*n ≤ q*P n+B*n) : False := by
  refine equal_squares_Y q m hq ?_ ?_
  · intro a d
    apply principal_Y _ _ ((q*C+2*B)*(a+2*d)) 0
    intro k
    have hc := cover (a*k+2*(d*k))
    have hl := center (2*(d*k)) (a*k)
    have hv := far (a*k) (d*k)
    rw [Nat.add_comm (2*(d*k))] at hl
    have h₀ : P (a*k+2*(d*k)) ≤
        P (2*(d*k))+a*k*(a*k)+P (a*k)+2*(d*k)*(d*k)+C*(a*k+2*(d*k)) := by omega
    have h₁ := Nat.mul_le_mul_left q h₀
    linarith only [h₁,(approx (a*k+2*(d*k))).2,(approx (2*(d*k))).1,(approx (a*k)).1]
  · intro p b d
    apply principal_Y _ _ (q*(C+2*J)*(p+b)+2*B*(p+b+d+p)) (q*(J*J+J))
    intro k
    have h₁ := Nat.mul_le_mul_left q (right (p*k+b*k) (d*k))
    have h₂ := Nat.mul_le_mul_left q (cover (p*k+b*k))
    have h₃ := Nat.mul_le_mul_left q (center (p*k) (b*k))
    linarith only [h₁,h₂,h₃,(approx (p*k+b*k+2*(d*k))).1,
      (approx (p*k+b*k)).2,(approx (p*k)).1,Nat.zero_le (B*p*k)]

/- Compare weighted counts for the covering streams. -/

open scoped Classical

lemma weight_image_Y (U : ℕ → Prop) (f : ℕ → ℕ) (hf : ∀ s, s ≤ f s)
    (fi : Set.InjOn f {i | U i}) (N : ℕ) :
    (∑ x ∈ range N, (if ∃ i, U i ∧ f i=x then N-x else 0)) ≤
    ∑ i ∈ (range N).filter U, (N-f i) := by
  rw [← sum_filter]
  have h : (range N).filter (fun x => ∃ i, U i ∧ f i=x) ⊆
      ((range N).filter U).image f := by
    intro x hx
    obtain ⟨hx',i,hi,rfl⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ((hf i).trans_lt (mem_range.mp hx')),hi⟩,rfl⟩
  have hs := sum_le_sum_of_subset (f:=fun x => N-x) h
  have fi' : Set.InjOn f ↑((range N).filter U) := fi.mono (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_image fi'] at hs
  exact hs

lemma weight_exception_Y (E : Finset ℕ) (N : ℕ) :
    (∑ x ∈ range N, (if x ∈ E then N-x else 0)) ≤ E.card*N := by
  rw [← sum_filter]
  have h : (range N).filter (fun x => x ∈ E) ⊆ E := fun _ hi => (mem_filter.mp hi).2
  calc
    _ ≤ ∑ x ∈ E, (N-x) := sum_le_sum_of_subset h
    _ ≤ ∑ _x ∈ E, N := by apply sum_le_sum; intros; omega
    _ = _ := by simp

lemma weight_bonus_Y (T : Finset ℕ) (N : ℕ) :
    T.card*N ≤ (∑ x ∈ range N, (if x ∈ T then N-x else 0)) + ∑ i ∈ T, i := by
  have h : (range N).filter (fun x => x ∈ T) ⊆ T := fun _ hi => (mem_filter.mp hi).2
  have he : (∑ x ∈ (range N).filter (fun x => x ∈ T), (N-x)) = ∑ x ∈ T, (N-x) := by
    apply sum_subset h
    intro x hx hx'
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' =>
      hx' (mem_filter.mpr ⟨mem_range.mpr h',hx⟩))
  rw [← sum_filter,he,← sum_add_distrib]
  have : T.card*N = ∑ _i ∈ T, N := by simp
  rw [this]
  apply sum_le_sum
  intros
  omega

lemma charge_Y (U : ℕ → Prop) (f : ℕ → ℕ) (D E T : Finset ℕ)
    (ci : Set.InjOn (fun i => i+f i) {i | U i})
    (vi : Set.InjOn (fun i => i+2*f i) {i | U i})
    (h : ∀ x, (if U x then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, U i ∧ i+f i=x then 1 else 0) +
      (if ∃ i, U i ∧ i+2*f i=x then 1 else 0) + (if x ∈ E then 1 else 0))
    (he : E.card ≤ D.card+T.card) (N : ℕ) :
    (∑ i ∈ (range N).filter U, (N-i)) ≤
      (∑ i ∈ (range N).filter U, (N-(i+f i)))+
      (∑ i ∈ (range N).filter U, (N-(i+2*f i)))+D.card*N+∑ t ∈ T, t := by
  have hc := sum_le_sum (s:=range N) (fun x _ => Nat.mul_le_mul_left (N-x) (h x))
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib] at hc
  rw [sum_filter]
  have h₁ := weight_image_Y U (fun i => i+f i) (by intro i; omega) ci N
  have h₂ := weight_image_Y U (fun i => i+2*f i) (by intro i; omega) vi N
  have h₃ := weight_exception_Y E N
  have h₄ := weight_bonus_Y T N
  have h₅ := Nat.mul_le_mul_right N he
  rw [Nat.add_mul] at h₅
  omega

/-- A finite obstruction valid with no order assumption on the column
distances. E is an exceptional set, D lists missing distances, T records
extra coverage. All three are finite but may be chosen arbitrarily. -/
lemma unsorted_Y (U : ℕ → Prop) (f g q : ℕ → ℕ) (J : ℕ)
    (D E T : Finset ℕ)
    (hd : 0 ∉ D)
    (hp : ∀ i, U i → 0 < f i ∧ f i ∉ D)
    (fi : Set.InjOn f {i | U i})
    (ci : Set.InjOn (fun i => i+f i) {i | U i})
    (vi : Set.InjOn (fun i => i+2*f i) {i | U i})
    (gi : Function.Injective g)
    (hc : ∀ i, U i → g i ≤ i+2*f i+J)
    (hq : ∀ i, ¬ U i → 0 < q i ∧ g i+2*q i ≤ i+J)
    (qi : Set.InjOn q {i | ¬ U i})
    (h : ∀ x, (if U x then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, U i ∧ i+f i=x then 1 else 0) +
      (if ∃ i, U i ∧ i+2*f i=x then 1 else 0) + (if x ∈ E then 1 else 0)) :
    D.card+T.card < E.card ∧
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (U (x+l) ↔ U x)) := by
  let S (n : ℕ) := (range n).filter U
  let P (n : ℕ) := 2*(∑ i ∈ S n, (n-i))
  let Q (n : ℕ) := 2*(∑ i ∈ S n, (n-(i+f i)))
  let R (n : ℕ) := 2*(∑ i ∈ S n, (n-(i+2*f i)))
  let C := 4*(∑ i ∈ D, i)+2*(∑ t ∈ T, t)
  have hs (n i : ℕ) : i ∈ S n ↔ i < n ∧ i ∈ S (i+1) := by simp [S]
  have hs' (n : ℕ) : ↑(S n) ⊆ {i | U i} := fun _ hi => (mem_filter.mp hi).2
  have hw (n : ℕ) : ↑(range n \ S n) ⊆ {i | ¬ U i} := by
    intro i hi h'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h'⟩)
  have left' := left_weight_Y S hs D hd f (fun n i hi => hp i (hs' n hi))
      (fun n => fi.mono (hs' n))
  constructor
  · by_contra! he
    refine moment_Y P Q R J (2*D.card) C (fun n => weight_cap_Y (S n) n) ?_ ?_ ?_ ?_
    · intro p a
      have hh := left' p a 1
      simp only [one_mul,mul_one] at hh
      dsimp [P,Q,C]
      omega
    · intro a d
      have hh := left' a d 2
      dsimp [P,R,C]
      omega
    · exact right_weight_Y S hs J f g q gi (fun n i hi => hc i (hs' n hi))
        (fun n i hi => hq i (hw n hi)) (fun n => qi.mono (hw n))
    · intro n
      have hh := charge_Y U f D E T ci vi h he n
      dsimp [P,Q,R,S,C]
      rw [Nat.mul_assoc 2 D.card]
      omega
  rintro ⟨H,l,hl,hper⟩
  obtain ⟨m,B,approx⟩ := periodic_mass_Y U H l hl hper
  have clean := left_weight_Y S hs ∅ (notMem_empty _) f
    (fun n i hi => ⟨(hp i (hs' n hi)).1,notMem_empty _⟩) (fun n => fi.mono (hs' n))
  refine irrational_Y P Q R J (2*E.card) ?_ ?_ ?_ ?_ l m B hl approx
  · intro p a
    have hh := clean p a 1
    simp at hh
    dsimp [P,Q]
    omega
  · intro a d
    have hh := clean a d 2
    simp at hh
    dsimp [P,R]
    omega
  · exact right_weight_Y S hs J f g q gi (fun n i hi => hc i (hs' n hi))
      (fun n i hi => hq i (hw n hi)) (fun n => qi.mono (hw n))
  · intro n
    have hh := charge_Y U f E E ∅ ci vi (fun x => by
      simp only [notMem_empty,if_false,add_zero]
      exact le_trans (Nat.le_add_right _ _) (h x)) (by simp) n
    simp only [sum_empty,add_zero] at hh
    dsimp [P,Q,R,S]
    rw [Nat.mul_assoc 2 E.card]
    omega

lemma resources_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J)
    (D E T : Finset ℕ)
    (hd : 0 ∉ D) (hd' : ∀ i ∈ D, ∀ s, r s+C ≠ s+J+i)
    (h : ∀ x,
      (if x+J < r x+C then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) +
      (if x ∈ E then 1 else 0)) :
    D.card+T.card < E.card ∧
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (x+l+J < r (x+l)+C ↔ x+J < r x+C)) := by
  let U (i : ℕ) := i+J < r i+C
  let f (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := 2*r i-i
  let q (i : ℕ) := i+J-(r i+C)
  refine unsorted_Y U f g q (2*J) D E T hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    change i+J < r i+C at hi
    dsimp [f]
    refine ⟨by omega,fun he => ?_⟩
    exact hd' _ he i (by omega)
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact row_inj_Y r hr (by omega)
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  · intro i j he
    have := (hr i).1
    have := (hr j).1
    dsimp [g] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  · intro i hi
    dsimp [g,f]
    dsimp [U] at hi
    omega
  · intro i hi
    have := miss i
    dsimp [U] at hi
    dsimp [g,q]
    have := (hr i).1
    omega
  · intro i hi j hj he
    change ¬ i+J < r i+C at hi
    change ¬ j+J < r j+C at hj
    dsimp [q] at he
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  · intro x
    have ec : (∃ i, U i ∧ i+f i=x) ↔ ∃ i, i+J < r i+C ∧ r i+C=x+J := by
      dsimp [U,f]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    have ev : (∃ i, U i ∧ i+2*f i=x) ↔ ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := by
      dsimp [U,f]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    rw [if_congr ec rfl rfl,if_congr ev rfl rfl]
    by_cases e : x+J < r x+C <;> simpa only [U,e,if_true,if_false] using h x

lemma cover_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J)
    (E : Finset ℕ) (he : ∀ x, x ∉ E → 2*C ≤ x ∧
      v ≤ a ((x+J-C)*(x+J-C)+x))
    (x : ℕ) : (if x+J < r x+C then (1:ℕ) else 0) ≤
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) +
      (if x ∈ E then 1 else 0) := by
  by_cases hx : x ∈ E
  · rw [if_pos hx]
    split <;> omega
  by_cases hs : x+J < r x+C
  · obtain ⟨h₁,h₂⟩ := he x hx
    obtain ⟨i,hi,h⟩ := earlier_Y r hr _ x (by omega) (by omega) h₂
    have hn := miss i
    by_cases h' : r i+C=x+J
    · have hc : ∃ i, i+J < r i+C ∧ r i+C=x+J := ⟨i,by omega,h'⟩
      rw [if_pos hc,if_pos hs]
      omega
    have hv : ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := ⟨i,by omega,by omega⟩
    rw [if_pos hv,if_pos hs]
    omega
  rw [if_neg hs]
  omega

/-- For a missing nonpositive column of ones there is at most one exceptional
index (where the cell is zero), so the covering must be exact. -/
lemma exact_one_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1) (j z : ℕ)
    (miss : ∀ s, r s ≠ s+j)
    (hz : ∀ x, x ≠ z → 1 ≤ a ((x+j)*(x+j)+x))
    (x : ℕ) : (if x+j < r x then (1:ℕ) else 0) =
      (if ∃ i, i+j < r i ∧ r i=x+j then 1 else 0) +
      (if ∃ i, i+j < r i ∧ 2*r i=x+2*j+i then 1 else 0) +
      (if x=z then 1 else 0) := by
  have hh (x : ℕ) : (if x+j < r x then (1:ℕ) else 0) ≤
      (if ∃ i, i+j < r i ∧ r i=x+j then 1 else 0) +
      (if ∃ i, i+j < r i ∧ 2*r i=x+2*j+i then 1 else 0) +
      (if x=z then 1 else 0) := by
    simpa using cover_Y r hr j 0 miss {z} (by
      intro t ht
      simp only [mem_singleton] at ht
      exact ⟨by omega,hz t ht⟩) x
  by_contra h
  have hc : (∅ : Finset ℕ).card + ({x} : Finset ℕ).card < ({z} : Finset ℕ).card := by
    refine (resources_Y r hr j 0 miss ∅ {z} {x} (notMem_empty _) (by simp) ?_).1
    intro t
    simp only [mem_singleton,add_zero]
    by_cases e : t=x
    · subst t
      rw [if_pos rfl]
      have := hh x
      omega
    rw [if_neg e,add_zero]
    exact hh t
  simp at hc

/-- On a diagonal aiming at a left-column record, any blocker of a candidate
with offset k is on an earlier diagonal with offset at least k. -/
lemma candidate_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (s j k : ℕ)
    (low : 1 ≤ a ((s+(j+k))*(s+(j+k))+s))
    (pre : ∀ i, i < s → r i < i+j+k) : r s ≤ s+j+k := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := earlier_Y r hr (s+(j+k)) s (by omega) (by omega) low
  have ht : i < s := by omega
  have := pre i ht
  omega

open scoped Classical

/-- If the first diagonal of the zero in column -j is z, the zero in
column -(j+k) has first diagonal at least z+k. -/
lemma zero_delay_Y (j : ℕ) : ∃ z : ℕ,
    (∀ x, x ≠ z → 1 ≤ a ((x+j)*(x+j)+x)) ∧
    (∀ s k, s < z+k → 1 ≤ a ((s+(j+k))*(s+(j+k))+s)) := by
  choose r hr using fun t => actual_left_rays t 0
  obtain ⟨u,u',hu⟩ := nonpositive_Q r hr
  have he (s d : ℕ) (h : s ≠ u d) : 1 ≤ a ((s+d)*(s+d)+s) := by
    by_contra! hh
    have hz : a ((s+d)*(s+d)+s)=0 := by omega
    have hr' := actual_left_injective (hr s).1 (by omega : s ≤ 2*(s+d))
      ((hr s).2.trans hz.symm)
    exact h (projection_inj_Y r hr s (u d) (Or.inl (by have := hu d; omega)))
  refine ⟨u j,fun x hx => he x j hx,?_⟩
  intro s k h
  apply he
  have := stream_gap_Q u' (by omega : j ≤ j+k)
  omega

/-- A missing column would force three consecutive left diagonals z,z+1,z+2
with respective distances one, two, three. The far endpoint of the second
and the center of the third both land at z+5. -/
lemma one_collision_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1) (j : ℕ)
    (miss : ∀ s, r s ≠ s+j) : False := by
  obtain ⟨z,hz,hlow⟩ := zero_delay_Y j
  have eq := exact_one_Y r hr j z miss hz
  have before (x : ℕ) (hx : x < z) : r x ≤ x+j := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_contra! h
      have no₁ : ¬ ∃ i, i+j < r i ∧ r i=x+j := by
        rintro ⟨i,hi,h₁⟩
        have := ih i (by omega) (by omega)
        omega
      have no₂ : ¬ ∃ i, i+j < r i ∧ 2*r i=x+2*j+i := by
        rintro ⟨i,hi,h₁⟩
        have := ih i (by omega) (by omega)
        omega
      have := eq x
      rw [if_pos h, if_neg no₁, if_neg no₂, if_neg hx.ne] at this
      omega
  have first : r z=z+j+1 := by
    have h : z+j < r z := by
      by_contra! h'
      have := eq z
      rw [if_neg (not_lt.mpr h'),if_pos rfl] at this
      omega
    have := candidate_Y r hr z j 1 (hlow _ _ (by omega))
      (fun i hi => by have := before i hi; omega)
    omega
  have second : r (z+1)=z+1+j+2 := by
    have h : z+1+j < r (z+1) := by
      by_contra! h'
      have h₁ : ∃ i, i+j < r i ∧ r i=z+1+j := ⟨z,by omega,by omega⟩
      have := eq (z+1)
      rw [if_neg (not_lt.mpr h'),if_pos h₁] at this
      omega
    have ht := candidate_Y r hr (z+1) j 2 (hlow _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h'|h'
      · have := before i h'
        omega
      have hi' : i=z := by omega
      rw [hi']
      omega)
    by_contra! hn
    have := projection_inj_Y r hr (z+1) z (Or.inl (by omega))
    omega
  have third : r (z+2)=z+2+j+3 := by
    have h : z+2+j < r (z+2) := by
      by_contra! h'
      have h₁ : ∃ i, i+j < r i ∧ 2*r i=z+2+2*j+i := ⟨z,by omega,by omega⟩
      have := eq (z+2)
      rw [if_neg (not_lt.mpr h'),if_pos h₁] at this
      omega
    have ht := candidate_Y r hr (z+2) j 3 (hlow _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h'|h'
      · have := before i h'
        omega
      rcases (show i=z ∨ i=z+1 by omega) with rfl|hi'
      · omega
      rw [hi']
      omega)
    have h₁ : z+2+r z ≠ z+r (z+2) :=
      fun he => (show z+2 ≠ z by omega) (projection_inj_Y r hr _ _ (Or.inl he))
    have h₂ : z+2+r (z+1) ≠ z+1+r (z+2) :=
      fun he => (show z+2 ≠ z+1 by omega) (projection_inj_Y r hr _ _ (Or.inl he))
    omega
  have h₁ : ∃ i, i+j < r i ∧ r i=z+5+j := ⟨z+2,by omega,by omega⟩
  have h₂ : ∃ i, i+j < r i ∧ 2*r i=z+5+2*j+i := ⟨z+1,by omega,by omega⟩
  have := eq (z+5)
  rw [if_pos h₁,if_pos h₂] at this
  split at this <;> omega

lemma nonpositive_one_Y (c : ℤ) (hc : c ≤ 0) :
    ∃ n : ℕ, |c| ≤ n ∧ V n c=1 := by
  choose r hr using fun t => actual_left_rays t 1
  let j := (-c).toNat
  have he : ∃ s, r s=s+j := by
    by_contra! h
    exact one_collision_Y r hr j h
  obtain ⟨s,hs⟩ := he
  obtain ⟨h₁,h₂⟩ := hr s
  have hj : c = -(j:ℤ) := by dsimp [j]; omega
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+c = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    rw [pow_two]
    omega
  rw [hi,Int.toNat_natCast]
  exact h₂

/- Three missing columns and the tail translation identities. -/

open scoped Classical

lemma bounded_values_Y (f : ℕ → ℕ) (B : ℕ)
    (hi : ∀ x y, B ≤ x → B ≤ y → f x=f y → x=y) (v : ℕ) :
    ∃ H ≥ B, ∀ x, H ≤ x → v ≤ f x := by
  induction v with
  | zero => exact ⟨B,le_rfl,fun _ _ => Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨H,hb,h⟩ := ih
    by_cases hex : ∃ y, H ≤ y ∧ f y=v
    · obtain ⟨y,hy,he⟩ := hex
      refine ⟨y+1,by omega,?_⟩
      intro x hx
      have := h x (by omega)
      by_contra! hn
      have := hi x y (by omega) (by omega) (by omega)
      omega
    exact ⟨H,hb,fun x hx => by
      have := h x hx
      by_contra! hn
      exact hex ⟨x,hx,by omega⟩⟩

lemma tail_cells_Y (J C v : ℕ) :
    ∃ H, ∀ x, H ≤ x → 2*C ≤ x ∧ v ≤ a ((x+J-C)*(x+J-C)+x) := by
  let f (x : ℕ) := a ((x+J-C)*(x+J-C)+x)
  have hi (x y : ℕ) (hx : 2*C ≤ x) (hy : 2*C ≤ y) (h : f x=f y) : x=y := by
    by_contra hne
    apply distinct_on_conflict (by omega : x ≤ 2*(x+J-C))
      (by omega : y ≤ 2*(y+J-C)) (by omega) _ h
    right
    left
    dsimp
    omega
  obtain ⟨H,hb,h⟩ := bounded_values_Y f (2*C) hi v
  exact ⟨H,fun x hx => ⟨hb.trans hx,h x hx⟩⟩

lemma eventually_small_Y (P : ℕ → Prop) (B : ℕ)
    (h : ∀ T : Finset ℕ, (∀ x ∈ T, P x) → T.card < B) :
    ∃ H, ∀ x, H ≤ x → ¬ P x := by
  by_contra! hn
  have hh (n : ℕ) : ∃ T : Finset ℕ, T.card=n ∧ ∀ x ∈ T, P x := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨T,ht,hT⟩ := ih
      obtain ⟨x,hx,hp⟩ := hn (T.sup id + 1)
      have h' : x ∉ T := by
        intro hi
        have h₁ : x ≤ T.sup id := le_sup (f:=id) hi
        omega
      refine ⟨insert x T,by rw [card_insert_of_notMem h',ht],?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hp
      · exact hT y hy
  obtain ⟨T,ht,hT⟩ := hh B
  have := h T hT
  omega

/-- Missing a column forces an exact covering of a tail. -/
lemma exact_tail_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J) :
    ∃ H, ∀ x, H ≤ x →
      (if x+J < r x+C then (1:ℕ) else 0) =
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) := by
  obtain ⟨B,hb⟩ := tail_cells_Y J C v
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let X (x : ℕ) := (if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0)
  have hc (x : ℕ) : U x ≤ X x+(if x ∈ range B then 1 else 0) :=
    cover_Y r hr J C miss (range B) (fun t ht => hb t (by simpa using ht)) x
  have hs (T : Finset ℕ) (hT : ∀ x ∈ T, U x < X x) : T.card < B := by
    have he : (∅ : Finset ℕ).card+T.card < (range B).card := by
      refine (resources_Y r hr J C miss ∅ (range B) T (notMem_empty _) (by simp) ?_).1
      intro x
      change U x+(if x ∈ T then 1 else 0) ≤ X x+_
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        exact (hT x hx).trans_le (Nat.le_add_right _ _)
      rw [if_neg hx, add_zero]
      exact hc x
    simpa using he
  obtain ⟨H,h⟩ := eventually_small_Y _ B hs
  refine ⟨H+B,?_⟩
  intro x hx
  have hi := hc x
  rw [if_neg (show x ∉ range B by simp; omega),add_zero] at hi
  exact le_antisymm hi (le_of_not_gt (h x (by omega)))

lemma narrow_band_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C D : ℕ) :
    ∃ H, ∀ i, i+J < r i+C+D → r i+C ≤ i+J → r i ≤ H := by
  induction D with
  | zero => exact ⟨0,fun _ _ _ => by omega⟩
  | succ D ih =>
    obtain ⟨H,h⟩ := ih
    by_cases hex : ∃ x, x+J=r x+C+D
    · obtain ⟨x,hx⟩ := hex
      refine ⟨H+r x,?_⟩
      intro i hi hi'
      by_cases h₁ : i+J < r i+C+D
      · have := h i h₁ hi'
        omega
      have := projection_inj_Y r hr i x (Or.inl (by omega))
      subst i
      omega
    exact ⟨H,fun i hi hi' => h i (by
      by_contra! hn
      exact hex ⟨i,by omega⟩) hi'⟩

lemma shifted_tail_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (J C D : ℕ) (miss : ∀ s, r s+(C+D) ≠ s+J) :
    ∃ H, ∀ x, H ≤ x →
      (if x+2*D+J < r (x+2*D)+C then (1:ℕ) else 0) =
      (if ∃ i, i+J < r i+C ∧ r i+C=x+D+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) := by
  obtain ⟨H,h⟩ := exact_tail_Y r hr J (C+D) miss
  obtain ⟨B,hb⟩ := narrow_band_Y r hr J C D
  refine ⟨H+2*B+2*C+2*D+1,?_⟩
  intro x hx
  have hu : x+2*D+J < r (x+2*D)+(C+D) ↔ x+2*D+J < r (x+2*D)+C := by
    constructor
    · intro hk
      by_contra! hn
      have := hb (x+2*D) (by omega) hn
      omega
    · omega
  have hl : (∃ i, i+J < r i+(C+D) ∧ r i+(C+D)=x+2*D+J) ↔
      (∃ i, i+J < r i+C ∧ r i+C=x+D+J) := by
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨i,?_,by omega⟩
      by_contra! hn
      have := hb i (by omega) hn
      omega
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,by omega⟩
  have hv : (∃ i, i+J < r i+(C+D) ∧ 2*(r i+(C+D))=x+2*D+2*J+i) ↔
      (∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i) := by
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨i,?_,by omega⟩
      by_contra! hn
      have := hb i (by omega) hn
      omega
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,by omega⟩
  have hh := h (x+2*D) (by omega)
  rw [if_congr hu rfl rfl,if_congr hl rfl rfl,if_congr hv rfl rfl] at hh
  exact hh

lemma difference_Y (U L V : ℕ → ℕ) (H d : ℕ)
    (h : ∀ x, H ≤ x → U x=L x+V x)
    (hd : ∀ x, H ≤ x → U (x+2*d)=L (x+d)+V x)
    (x k : ℕ) (hx : H ≤ x) :
    U (x+d+k*d)+V (x+k*d)=U (x+d)+V x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := h (x+d+k*d) (by omega)
    have h₁ := hd (x+k*d) (by omega)
    rw [show x+k*d+d=x+d+k*d by omega] at h₁
    rw [Nat.succ_mul,show x+d+(k*d+d)=x+k*d+2*d by omega,
      show x+(k*d+d)=x+d+k*d by omega]
    omega

/-- Three translates of an exact covering force periodicity of the
first-diagonal indicator. -/
lemma periodic_Y (U L V : ℕ → ℕ) (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (bits : ∀ x, U x ≤ 1)
    (h : ∃ H, ∀ x, H ≤ x → U x=L x+V x)
    (ha' : ∃ H, ∀ x, H ≤ x → U (x+2*a)=L (x+a)+V x)
    (hb' : ∃ H, ∀ x, H ≤ x → U (x+2*b)=L (x+b)+V x) :
    ∃ H q, 0 < q ∧ ∀ x, H ≤ x → U (x+q)=U x := by
  obtain ⟨H₁,h₁⟩ := h
  obtain ⟨H₂,h₂⟩ := ha'
  obtain ⟨H₃,h₃⟩ := hb'
  let H := H₁+H₂+H₃
  let k := a*b
  let q := k*(b-a)
  have hh (x : ℕ) (hx : H ≤ x) : U x=L x+V x := h₁ _ (by dsimp [H] at hx; omega)
  have hdiff (x : ℕ) (hx : H ≤ x) : U (x+a+q)+U (x+b)=U (x+a)+U (x+b+q) := by
    have hg := difference_Y U L V H a hh
      (fun y hy => h₂ y (by dsimp [H] at hy; omega)) x (b*(b-a)) hx
    have hf := difference_Y U L V H b hh
      (fun y hy => h₃ y (by dsimp [H] at hy; omega)) x (a*(b-a)) hx
    rw [show b*(b-a)*a=q by dsimp [k,q]; ring] at hg
    rw [show a*(b-a)*b=q by dsimp [k,q]; ring] at hf
    omega
  have hstep (x n : ℕ) (hx : H ≤ x) :
      U (x+a+q)+U (x+a+n*(b-a))=U (x+a)+U (x+a+n*(b-a)+q) := by
    induction n with
    | zero => simp [add_comm]
    | succ n ih =>
      have hg := hdiff (x+n*(b-a)) (by omega)
      rw [show x+n*(b-a)+a=x+a+n*(b-a) by omega] at hg
      rw [Nat.succ_mul,show x+a+(n*(b-a)+(b-a))=x+n*(b-a)+b by omega]
      omega
  refine ⟨H+a,q,by dsimp [q,k]; exact Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega),?_⟩
  intro x hx
  have hg := hstep (x-a) k (by omega)
  rw [show x-a+a=x by omega] at hg
  change U (x+q)+U (x+q)=U x+U (x+q+q) at hg
  have := bits x
  have := bits (x+q)
  have := bits (x+q+q)
  omega

open scoped Classical

/-- The first-diagonal indicator at a missing column cannot be eventually
periodic. -/
lemma aperiodic_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J) :
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (x+l+J < r (x+l)+C ↔ x+J < r x+C)) := by
  obtain ⟨B,hb⟩ := tail_cells_Y J C v
  refine (resources_Y r hr J C miss ∅ (range B) ∅ (notMem_empty _) (by simp) ?_).2
  intro x
  simp only [notMem_empty,if_false,add_zero]
  exact cover_Y r hr J C miss (range B) (fun t ht => hb t (by simpa using ht)) x

lemma three_offsets_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (J C a b : ℕ) (ha : 0 < a) (hab : a < b)
    (miss : ∀ s, r s+C ≠ s+J)
    (missa : ∀ s, r s+(C+a) ≠ s+J)
    (missb : ∀ s, r s+(C+b) ≠ s+J) : False := by
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let L (x : ℕ) := if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0
  let V' (x : ℕ) := if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then (1:ℕ) else 0
  have bits (x : ℕ) : U x ≤ 1 := by dsimp [U]; split <;> omega
  obtain ⟨H,q,hq,h⟩ := periodic_Y U L V' a b ha hab bits
    (exact_tail_Y r hr J C miss) (shifted_tail_Y r hr J C a missa)
    (shifted_tail_Y r hr J C b missb)
  apply aperiodic_Y r hr J C miss
  refine ⟨H,q,hq,?_⟩
  intro x hx
  have he := h x hx
  dsimp [U] at he
  split_ifs at he <;> omega

lemma occurs_at_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (c : ℤ) (s : ℕ) (hc : (s:ℤ)-r s=c) :
    ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  subst c
  obtain ⟨hs,h⟩ := hr s
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+((s:ℤ)-r s) = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    ring
  rw [hi,Int.toNat_natCast]
  exact h

/-- Every value occurs in at least one of any three distinct columns.
In particular at most two columns can omit a prescribed value. -/
lemma three_columns_Y (v : ℕ) (c d e : ℤ) (hcd : c < d) (hde : d < e) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨
    (∃ n : ℕ, |d| ≤ n ∧ V n d=v) ∨
    (∃ n : ℕ, |e| ≤ n ∧ V n e=v) := by
  choose r hr using fun t => actual_left_rays t v
  by_contra h
  have mc (s : ℕ) : (s:ℤ)-r s ≠ c := fun he => h (Or.inl (occurs_at_Y r hr c s he))
  have md (s : ℕ) : (s:ℤ)-r s ≠ d :=
    fun he => h (Or.inr (Or.inl (occurs_at_Y r hr d s he)))
  have me (s : ℕ) : (s:ℤ)-r s ≠ e :=
    fun he => h (Or.inr (Or.inr (occurs_at_Y r hr e s he)))
  refine three_offsets_Y r hr (-c).toNat c.toNat (d-c).toNat (e-c).toNat
    (by omega) (by omega) ?_ ?_ ?_
  · intro s
    have := mc s
    omega
  · intro s
    have := md s
    omega
  · intro s
    have := me s
    omega

/-- Two-exception version in terms of the original triangle entries. -/
lemma all_but_two_Y (v : ℕ) : ∃ c d : ℤ, ∀ t : ℤ, t ≠ c → t ≠ d →
    ∃ n : ℕ, |t| ≤ n ∧ V n t=v := by
  let A (c : ℤ) := ∃ n : ℕ, |c| ≤ n ∧ V n c=v
  by_cases h : ∀ c, A c
  · exact ⟨0,0,fun t _ _ => h t⟩
  push Not at h
  obtain ⟨c,hc⟩ := h
  by_cases h : ∀ d, d ≠ c → A d
  · exact ⟨c,c,fun t ht _ => h t ht⟩
  push Not at h
  obtain ⟨d,hd,h₀⟩ := h
  have aux (a b t : ℤ) (hab : a < b) (ha : ¬ A a) (hb : ¬ A b)
      (hta : t ≠ a) (htb : t ≠ b) : A t := by
    rcases lt_or_gt_of_ne hta with ht|ht
    · exact (three_columns_Y v t a b ht hab).resolve_right (not_or.mpr ⟨ha,hb⟩)
    rcases lt_or_gt_of_ne htb with ht'|ht'
    · exact ((three_columns_Y v a t b ht ht').resolve_left ha).resolve_right hb
    exact ((three_columns_Y v a b t hab ht').resolve_left ha).resolve_left hb
  refine ⟨c,d,fun t ht ht' => ?_⟩
  rcases lt_or_gt_of_ne hd with h|h
  · exact aux d c t h h₀ hc ht' ht
  exact aux c d t h hc h₀ ht ht'

open Diag
end Sec_Parent
open Diag


section OppositeRows
lemma opposite_rows {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) :
    Function.Surjective (fun i => 2 * r i - i) := by
  intro y
  obtain ⟨t, ht, e⟩ := right_ray_surjective (fun t q => a (t * t + (2 * t - q)))
    right_unique right_previous blank_rows y v
  have he := actual_left_injective (hr (2 * t - y)).1 (by omega : 2 * t - y ≤ 2 * t)
    ((hr (2 * t - y)).2.trans e.symm)
  exact ⟨2 * t - y, by dsimp; omega⟩
end OppositeRows

section Sec_Flux

private def term (n i d : ℕ) : ℤ :=
  ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)

private def flux (r : ℕ → ℕ) (J C n : ℕ) : ℤ :=
  ∑ i ∈ range n, if i+J < r i+C then term n i (r i+C-(i+J)) else 0

lemma image_hinge (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i=t then n-t else 0)) =
      ∑ i ∈ (range n).filter U, (n-g i) := by
  refine le_antisymm (weight_image_Y U g hg gi n) ?_
  let F := (range n).filter U
  have hi : Set.InjOn g ↑F := gi.mono (fun _ h => (mem_filter.mp h).2)
  rw [← sum_image (f:=fun t => n-t) hi, ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun t => n-t)
    (show ((F.image g).filter (· < n)) ⊆ _ from ?_))
  · refine le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_))
    intro t ht h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' => h (mem_filter.mpr ⟨ht,h'⟩))
  · intro t h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ht,i,(mem_filter.mp hi').2,rfl⟩

lemma affine_tail (b : ℕ → ℤ) (H : ℕ) (h : ∀ x, H ≤ x → b x = 0) :
    ∃ m a : ℤ, ∀ n : ℕ, H ≤ n →
      (∑ x ∈ range n, b x * ((n-x : ℕ) : ℤ)) = m * n + a := by
  refine ⟨∑ x ∈ range H, b x, -(∑ x ∈ range H, b x * (x:ℤ)),fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn) (by
    intro i _ hi
    rw [h i (by simp at hi; omega),zero_mul]),sum_mul,← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn),mul_sub]

lemma flux_affine {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, ∃ H : ℕ, ∀ n : ℕ, H ≤ n → flux r J C n = m * n + a := by
  let U (i : ℕ) := i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := i+d i
  let w (i : ℕ) := i+2*d i
  let b (x : ℕ) : ℤ := (if U x then 1 else 0) -
    (if ∃ i, U i ∧ g i=x then 1 else 0) - (if ∃ i, U i ∧ w i=x then 1 else 0)
  have gi : Set.InjOn g {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [g,d] at he
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn w {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [w,d] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  obtain ⟨H,h⟩ := exact_tail_Y r hr J C miss
  have hb (x : ℕ) (hx : H ≤ x) : b x = 0 := by
    have e₁ : (∃ i, U i ∧ g i=x) ↔ ∃ i, i+J < r i+C ∧ r i+C=x+J := by
      dsimp [U,g,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    have e₂ : (∃ i, U i ∧ w i=x) ↔ ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := by
      dsimp [U,w,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    dsimp only [b]
    rw [if_congr e₁ rfl rfl,if_congr e₂ rfl rfl]
    have hh := h x hx
    dsimp only [U]
    split_ifs at * <;> omega
  obtain ⟨m,z,hz⟩ := affine_tail b H hb
  refine ⟨m,z,H,fun n hn => ?_⟩
  rw [← hz n hn]
  have eg := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U g (fun i => by dsimp [g]; omega) gi n)
  have ew := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U w (fun i => by dsimp [w]; omega) wi n)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at eg ew
  simp only [b,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [eg,ew, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [U,g,w,d,term]
  split <;> simp

lemma flux_unbounded {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) (B : ℕ)
    (bd : ∀ n : ℕ, flux r J C n ≤ B) : False := by
  let U (n : ℕ) := (range n).filter fun i => i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let P (n : ℕ) := 2*(∑ i ∈ U n, (n-i))
  let Q (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+d i)))
  let R (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+2*d i)))
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i+J < r i+C := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  refine moment_Y P Q R (2*J) 0 (2*B) (fun n => weight_cap_Y (U n) n) ?_ ?_ ?_ ?_
  · intro p a
    have h := left p a 1
    simp at h
    dsimp [P,Q]
    omega
  · intro a p
    have h := left a p 2
    simp at h
    dsimp [P,R]
    omega
  · apply right_weight_Y U hu (2*J) d (fun i => 2*r i-i) (fun i => i+J-(r i+C))
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      have hm := miss i
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      have := miss i
      have := miss j
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := bd n
    unfold flux at h
    rw [← sum_filter] at h
    simp only [term, sum_sub_distrib, ← Nat.cast_sum] at h
    dsimp [P,Q,R,U,d]
    omega

theorem missing_slope {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, 1 ≤ m ∧ ∃ H : ℕ, ∀ n : ℕ, H ≤ n → flux r J C n = m * n + a := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  refine ⟨m,z,?_,H,h⟩
  by_contra! hm
  apply flux_unbounded r hr J C miss ((∑ i ∈ range H, (flux r J C i).natAbs)+z.natAbs)
  intro n
  rcases le_or_gt H n with hn|hn
  · rw [h n hn]
    have := mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (Int.natCast_nonneg n)
    omega
  have := single_le_sum (f:=fun i => (flux r J C i).natAbs)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hn)
  omega

end Sec_Flux

section Sec_Cut

private def rate (r : ℕ → ℕ) (n i : ℕ) : ℤ :=
  if i < r i then (if r i < n then 1 else 0) + (if 2*r i-i < n then 2 else 0) else 0

private def tilt (r : ℕ → ℕ) (n : ℕ) : ℤ := (∑ i ∈ range n, rate r n i) - n

lemma plus_term (r : ℕ → ℕ) (C n i : ℕ) :
    (if i+0 < r i+C then term n i (r i+C-(i+0)) else 0) ≤
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) + (C:ℤ)*rate r n i +
      (if r i ≤ i ∧ i < r i+C then (i:ℤ)+3*C-n else 0) := by
  by_cases h : i < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i+C by omega),
      if_neg (show ¬ (r i ≤ i ∧ i < r i+C) by omega),rate,term,mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i+C
  · simp only [add_zero,if_neg h,if_pos h',rate,term,
      if_pos (show r i ≤ i ∧ i < r i+C by omega)]
    omega
  simp [h,h',rate]

lemma minus_term (r : ℕ → ℕ) (J n i : ℕ) (miss : r i ≠ i+J) :
    (if i+J < r i+0 then term n i (r i+0-(i+J)) else 0) ≤
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) - (J:ℤ)*rate r n i +
      (if i < r i ∧ r i < i+J then (n:ℤ)+3*J else 0) := by
  by_cases h : i+J < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i by omega),
      if_neg (show ¬ (i < r i ∧ r i < i+J) by omega),rate,term,mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i
  · simp only [add_zero,if_neg h,if_pos h',rate,term,mul_add,
      if_pos (show i < r i ∧ r i < i+J by omega)]
    split_ifs <;> simp <;> omega
  simp [h,h',rate]

lemma positive_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H,
      flux r 0 C n ≤ flux r 0 0 n + (C:ℤ)*tilt r n + B := by
  have aux (p : ℕ) : ∃ i, p < C → r i+p=i := by
    by_cases h : p < C
    · obtain ⟨i,hi⟩ := prior p h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using aux
  let S := (range C).image v
  have card : S.card = C := by
    rw [show S = _ from rfl, card_image_of_injOn,card_range]
    intro i hi j hj e
    have h := hv i (mem_range.mp hi)
    rw [e] at h
    have := hv j (mem_range.mp hj)
    omega
  refine ⟨∑ i ∈ S, ((i:ℤ)+3*C), S.sup id + 1,fun n hn => ?_⟩
  have eq : (range n).filter (fun i => r i ≤ i ∧ i < r i+C) = S := by
    ext i
    constructor
    · intro h
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
      have h₃ : i-r i < C := by omega
      have := hv (i-r i) h₃
      exact mem_image.mpr ⟨_,mem_range.mpr h₃,
        projection_inj_Y r hr _ i (Or.inl (by omega))⟩
    · intro h
      have hi : i ≤ S.sup id := le_sup (f:=id) h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := hv p (mem_range.mp hp)
      have := mem_range.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have b := sum_le_sum (s:=range n) (fun i _ => plus_term r C n i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C), eq,
    sum_sub_distrib,sum_const, card,nsmul_eq_mul] at b
  dsimp only [flux,tilt]
  rw [mul_sub]
  linarith

lemma negative_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) (n : ℕ) :
    flux r J 0 n + n ≤ flux r 0 0 n - (J:ℤ)*tilt r n + 3*(J:ℤ)^2 := by
  let S := (range n).filter (fun i => i < r i ∧ r i < i+J)
  have sub : S.image (fun i => r i-i) ⊆ Ico 1 J := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    rw [mem_Ico]
    omega
  have hc := card_le_card sub
  have inj : Set.InjOn (fun i => r i-i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,Nat.card_Ico] at hc
  have hb : (S.card:ℤ) ≤ J-1 := by omega
  have e := mul_le_mul_of_nonneg_right hb (show (0:ℤ) ≤ n+3*J by omega)
  have b := sum_le_sum (s:=range n) (fun i _ => minus_term r J n i (miss i))
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_filter (p:=fun i => i < r i ∧ r i < i+J), sum_const,
    nsmul_eq_mul] at b
  dsimp only [S] at e
  dsimp only [flux,tilt]
  rw [mul_sub]
  linarith

end Sec_Cut

section Sec_Bridge

theorem left_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, 2*(n:ℤ) ≤ flux r 0 0 n - (J:ℤ)*tilt r n + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr J 0 (by simpa using miss)
  refine ⟨3*(J:ℤ)^2-z,H,fun n hn => ?_⟩
  have b := negative_cut r hr J hJ miss n
  rw [h n hn] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem right_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (miss : ∀ i, r i+C ≠ i) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, (n:ℤ) ≤ flux r 0 0 n + (C:ℤ)*tilt r n + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr 0 C (by simpa using miss)
  obtain ⟨D,K,hK⟩ := positive_cut r hr C prior
  refine ⟨D-z,H+K,fun n hn => ?_⟩
  have b := hK n (by omega)
  rw [h n (by omega)] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem cover_left {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ J : ℕ, 0 < J → ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n - (J:ℤ)*tilt r n + B < 2*(n:ℤ))
    (c : ℤ) (hc : c < 0) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  let J := (-c).toNat
  have hj : 0 < J := by dsimp [J]; omega
  by_contra h
  have miss (i : ℕ) : r i ≠ i+J := by
    intro e
    apply h
    apply occurs_at_Y r hr c i
    dsimp [J] at e
    omega
  obtain ⟨B,H,hb⟩ := left_obstruction r hr J hj miss
  obtain ⟨n,hn,e⟩ := test J hj B H
  exact (hb n hn).not_gt e

theorem cover_right {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ C : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n + (C:ℤ)*tilt r n + B < (n:ℤ))
    (c : ℤ) (hc : 0 ≤ c) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  classical
  have hits (C : ℕ) : ∃ i, r i+C=i := by
    induction C using Nat.strong_induction_on with
    | h C ih =>
      by_contra! miss
      obtain ⟨B,H,hb⟩ := right_obstruction r hr C miss ih
      obtain ⟨n,hn,e⟩ := test C B H
      exact (hb n hn).not_gt e
  obtain ⟨i,hi⟩ := hits c.toNat
  exact occurs_at_Y r hr c i (by omega)

/-- One test suffices for all columns, including both remaining cases of R1.H2.R1. -/
theorem uniform {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ L : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ))
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  rcases lt_or_ge c 0 with h|h
  · refine cover_left r hr ?_ c h
    intro J _ B H
    obtain ⟨n,hn,he⟩ := test J B H
    refine ⟨n,hn,?_⟩
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (tilt r n)) (Int.natCast_nonneg J),
      Int.natCast_nonneg n]
  refine cover_right r hr ?_ c h
  intro C B H
  obtain ⟨n,hn,he⟩ := test C B H
  refine ⟨n,hn,?_⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (tilt r n)) (Int.natCast_nonneg C)]


end Sec_Bridge

section Sec_Bootstrap

lemma split_bound (G : ℕ → ℝ) (A : ℝ) (_ha : 0 ≤ A)
    (h : ∀ n : ℕ, 24 ≤ n → ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + A*n)
    (h0 : G 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |G n| ≤ ε*n^2 + B*n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3*A / ε)
  let B := ∑ n ∈ range (K+24), |G n|
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K+24
    · by_cases hz : n=0
      · simp [hz,h0]
      have h₁ : |G n| ≤ B :=
        single_le_sum (f:=fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have h₂ : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg he.le (sq_nonneg (n:ℝ))]
    obtain ⟨i,j,hij,hi,hj,hg⟩ := h n (by omega)
    have hn' : 3*A ≤ ε*n := by
      have hp := (div_lt_iff₀ he).mp hK
      have hk : (K:ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    have hsum : (i:ℝ)+j ≤ n := by exact_mod_cast hij
    have hi' : 3*(i:ℝ) ≤ 2*n := by exact_mod_cast hi
    have hj' : 3*(j:ℝ) ≤ 2*n := by exact_mod_cast hj
    have hs : 3*((i:ℝ)^2+j^2) ≤ 2*(n:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) i),
        mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α:=ℝ) n)]
    linarith [ih i (by omega),ih j (by omega),mul_le_mul_of_nonneg_left hs he.le,
      mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) n)]

lemma centered_control (G M Y : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (h0 : G 0=0) (h : ∀ n : ℕ, G n ≤ M n+Y n+A*n)
    (s : ∀ n : ℕ, ∃ a p : ℕ, n=a+p ∧ p ≤ 2*a ∧ a ≤ p+4 ∧
      M n ≤ G p+A*(n+1) ∧ Y n ≤ G a+A*(n+1) ∧ Y a ≤ G n+A*(n+1))
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |M n+2*Y n| ≤ ε*n^2 + B*(n+1) := by
  have split (n : ℕ) (hn : 24 ≤ n) : ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + 5*A*n := by
    obtain ⟨a,p,h₁,h₂,h₃,m,y,z⟩ := s n
    obtain ⟨b,q,h₄,h₅,h₆,m',_,_⟩ := s a
    have h7 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h8 : (a:ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
    rcases le_total 0 (G n) with hp|hp
    · refine ⟨a,p,by omega,by omega,by omega,?_⟩
      rw [abs_of_nonneg hp]
      linarith [h n,le_abs_self (G a),le_abs_self (G p),mul_le_mul_of_nonneg_left h7 ha]
    refine ⟨a,q,by omega,by omega,by omega,?_⟩
    rw [abs_of_nonpos hp]
    linarith [h a,neg_le_abs (G a),le_abs_self (G q),mul_le_mul_of_nonneg_left h7 ha,
      mul_le_mul_of_nonneg_left h8 ha]
  obtain ⟨B,hb,bd⟩ := split_bound G (5*A) (by positivity) split h0 (ε/3) (by positivity)
  refine ⟨3*B+5*A,by positivity,fun n => ?_⟩
  obtain ⟨a,p,h₁,_,_,m,y,_⟩ := s n
  have mono (i : ℕ) (hi : i ≤ n) : |G i| ≤ ε/3*n^2 + B*n := by
    apply (bd i).trans
    gcongr
  have hp := abs_le.mp (mono p (by omega))
  have hj := abs_le.mp (mono a (by omega))
  have hh := abs_le.mp (bd n)
  rw [abs_le]
  constructor <;> linarith [h n, mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n)]

lemma sqrt_split (a d : ℝ) (h : 0 ≤ a-Real.sqrt 2*d) (hh : a-Real.sqrt 2*d ≤ 4) :
    Real.sqrt 2/2*(2*d)^2 + a^2 ≤ (Real.sqrt 2-1)*(a+2*d)^2 + 16 ∧
    Real.sqrt 2/2*a^2 + 2*d^2 ≤ (1-Real.sqrt 2/2)*(a+2*d)^2 + 16 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  change 0 ≤ a-s*d at h
  change a-s*d ≤ 4 at hh
  have h₃ : (a-s*d)^2 ≤ 16 := by nlinarith
  change s/2*(2*d)^2 + a^2 ≤ (s-1)*(a+2*d)^2 + 16 ∧
    s/2*a^2 + 2*d^2 ≤ (1-s/2)*(a+2*d)^2 + 16
  constructor
  · have hm : (2-s)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (-2*a*d-(2-s)*d^2)*hs
  · have hm : (s-1)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (2*a*d-(s-1)*d^2)*hs

lemma projection_control (P Q R : ℕ → ℕ) (K : ℕ)
    (h0 : P 0=0)
    (center : ∀ p a, Q (p+a) ≤ P p+a*a)
    (far : ∀ a d, R (a+2*d) ≤ P a+2*d*d)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+2)*(a+2)+2*d*d+2)
    (gap : ∀ n, P n ≤ Q n+R n+K*n)
    (ε : ℝ) (he : 0<ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(Q n:ℝ)+2*R n-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let s := Real.sqrt 2
  let G (n : ℕ) := (P n:ℝ)-s/2*n^2
  let M (n : ℕ) := (Q n:ℝ)-(s-1)*n^2
  let Y (n : ℕ) := (R n:ℝ)-(1-s/2)*n^2
  let A : ℝ := K+30
  have eq (n : ℕ) : (Q n:ℝ)+2*R n-(n:ℝ)^2 = M n+2*Y n := by dsimp [M,Y]; ring
  simp_rw [eq]
  refine centered_control G M Y A (by dsimp [A]; positivity) (by simp [G,h0]) ?_ ?_ ε he
  · intro n
    have h : (P n:ℝ) ≤ Q n+(R n:ℝ)+K*n := by exact_mod_cast gap n
    dsimp [G,M,Y,A]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro n
  obtain ⟨a,d,hn,hl,hu,h₁,h₂⟩ := rounding_Y n
  refine ⟨a,2*d,hn,by omega,h₂,?_⟩
  have hq : (Q (2*d+a):ℝ) ≤ P (2*d)+(a:ℝ)*a := by exact_mod_cast center (2*d) a
  have hr : (R (a+2*d):ℝ) ≤ P a+2*(d:ℝ)*d := by exact_mod_cast far a d
  have hy : ((a:ℝ)+2*d)*((a:ℝ)+2*d)+R a ≤
      (P (a+2*d):ℝ)+((a:ℝ)+2)*((a:ℝ)+2)+2*d*d+2 := by exact_mod_cast right a d
  rw [Nat.add_comm (2*d)] at hq
  subst n
  obtain ⟨u,v⟩ := sqrt_split a d hl hu
  have hk : (0:ℝ) ≤ K*((a:ℝ)+2*d+1) := by positivity
  dsimp [G,M,Y,A,s]
  push_cast
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
end Sec_Bootstrap

section Sec_Tangent

private def mass (r : ℕ → ℕ) (k n : ℕ) : ℕ :=
  2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+k*(r i-i))))

private def both (r : ℕ → ℕ) (n : ℕ) : ℕ := mass r 1 n+2*mass r 2 n

lemma growth_control {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(both r n:ℝ)-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let U (n : ℕ) := (range n).filter (fun i => i < r i)
  let d (i : ℕ) := r i-i
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i < r i := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  simp only [both,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  refine projection_control (mass r 0) (mass r 1) (mass r 2) (2*K) (by simp [mass]) ?_ ?_ ?_ ?_ ε he
  · intro p a
    have h := left p a 1
    simp only [U,d,one_mul,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [mass,zero_mul,one_mul,add_zero]
    omega
  · intro a p
    have h := left a p 2
    simp only [U,d,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [mass,zero_mul,add_zero]
    omega
  · simp only [mass,zero_mul,add_zero]
    apply right_weight_Y U hu 2 d (fun i => 2*r i-i) (fun i => i+1-r i)
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := upper n
    unfold flux at h
    rw [← sum_filter] at h
    simp only [term,add_zero,sum_sub_distrib,← Nat.cast_sum] at h
    simp only [mass,one_mul,zero_mul,add_zero,Nat.mul_assoc]
    omega

lemma mass_extend (r : ℕ → ℕ) (k n b : ℕ) (h : n ≤ b) :
    (mass r k n:ℤ) = ∑ i ∈ range b, if i < r i then
       2*((n-(i+k*(r i-i)) : ℕ) : ℤ) else 0 := by
  rw [← sum_filter,← mul_sum, ← Nat.cast_sum]
  unfold mass
  rw [Nat.cast_mul,Nat.cast_ofNat]
  congr 2
  apply sum_subset (filter_subset_filter _ (range_mono h))
  intro i hi hn
  have := (mem_filter.mp hi).2
  simp at hn
  have := not_lt.mp (fun e : i < n => by have := hn e; omega)
  omega

lemma tangent_cell (r : ℕ → ℕ) (n m i : ℕ) :
    (if i < r i then 2*((n-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((n-(i+2*(r i-i)) : ℕ) : ℤ) else 0) +
    2*((m:ℤ)-n)*(if i<n then rate r n i else 0) ≤
    (if i < r i then 2*((m-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((m-(i+2*(r i-i)) : ℕ) : ℤ) else 0) := by
  simp only [rate,one_mul]
  split_ifs <;> simp <;> omega

lemma tangent_bound (r : ℕ → ℕ) (n m : ℕ) :
    (both r n:ℤ)+2*((m:ℤ)-n)*(tilt r n+n) ≤ both r m := by
  have hr : (∑ i ∈ range (n+m), if i<n then rate r n i else 0) = tilt r n+n := by
    have hf : (range (n+m)).filter (fun i => i<n) = range n := by
      ext i
      simp
      omega
    rw [← sum_filter,hf,tilt,sub_add_cancel]
  have b := sum_le_sum (s:=range (n+m)) (fun i _ => tangent_cell r n m i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum,hr,sum_add_distrib,← mul_sum] at b
  simp only [both,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mass_extend r 1 n (n+m) (by omega), mass_extend r 2 n (n+m) (by omega),
    mass_extend r 1 m (n+m) (by omega), mass_extend r 2 m (n+m) (by omega)]
  exact b

lemma tangent_square (r : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, m ≤ 3*n ∧ (tilt r n:ℝ)^2 ≤
      ((both r m:ℝ)-(m:ℝ)^2)-((both r n:ℝ)-(n:ℝ)^2) := by
  have hb (i : ℕ) : 0 ≤ rate r n i ∧ rate r n i ≤ 3 := by
    dsimp [rate]
    split_ifs <;> omega
  have hl := sum_nonneg (s:=range n) (fun i _ => (hb i).1)
  have hu := sum_le_sum (s:=range n) (fun i _ => (hb i).2)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  let m := (tilt r n+n).toNat
  have eq : (m:ℤ) = tilt r n+n := by dsimp [m,tilt]; omega
  refine ⟨m,by unfold tilt at eq; omega,?_⟩
  have h := tangent_bound r n m
  rw [← eq] at h
  have he : tilt r n = (m:ℤ)-n := by omega
  rw [he]
  have ht : ((m:ℤ)-n)^2 ≤
      ((both r m:ℤ)-(m:ℤ)^2)-((both r n:ℤ)-(n:ℤ)^2) := by linarith
  exact_mod_cast ht

end Sec_Tangent

section Sec_Single

lemma compare_zero (r : ℕ → ℕ) (J C n i : ℕ) :
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) ≤
    (if i+J < r i+C then term n i (r i+C-(i+J)) else 0) + 3*(J:ℤ) +
    (if r i ≤ i ∧ i < r i+C then (n:ℤ) else 0) := by
  dsimp [term]
  split_ifs <;> omega

lemma upper_transfer {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) (J C n : ℕ) :
    flux r 0 0 n ≤ flux r J C n + (3*(J:ℤ)+C)*n := by
  let S := (range n).filter (fun i => r i ≤ i ∧ i < r i+C)
  have sub : S.image (fun i => i-r i) ⊆ range C := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have h := card_le_card sub
  have inj : Set.InjOn (fun i => i-r i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,card_range] at h
  have hb : (S.card:ℤ)*n ≤ (C:ℤ)*n := by exact_mod_cast Nat.mul_le_mul_right n h
  have b := sum_le_sum (s:=range n) (fun i _ => compare_zero r J C n i)
  rw [sum_add_distrib,sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
    ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C),sum_const,nsmul_eq_mul] at b
  dsimp only [S] at hb
  unfold flux
  linarith

lemma upper_missing {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ K : ℕ, ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  let A := ∑ n ∈ range H, (flux r 0 0 n).natAbs
  refine ⟨A+m.natAbs+z.natAbs+3*J+C,fun n => ?_⟩
  by_cases hn : n=0
  · simp [hn,flux]
  have hn' : (1:ℤ) ≤ n := by omega
  rcases le_or_gt H n with hn|hn
  · have b := upper_transfer r hr J C n
    rw [h n hn] at b
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hh : m+(3*(J:ℤ)+C) ≤ (A:ℤ)+m.natAbs+3*J+C := by omega
    linarith [mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg z.natAbs),
      show z ≤ (z.natAbs:ℤ) by omega]
  have hA : (flux r 0 0 n).natAbs ≤ A :=
    single_le_sum (f:=fun i => (flux r 0 0 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hn)
  have := mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg (A+m.natAbs+z.natAbs+3*J+C))
  omega

lemma small_tilt {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(tilt r n:ℝ)| ≤ δ*n+D := by
  obtain ⟨B,hb,h⟩ := growth_control r hr K upper (δ^2/10) (by positivity)
  let D := 2*B/δ + B + 1
  have hd' : 0 ≤ D := by dsimp [D]; positivity
  have hb' : 2*B ≤ δ*D := by
    dsimp [D]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    nlinarith
  have hb'' : 2*B ≤ D^2 := by
    have hD : B+1 ≤ D := by
      dsimp [D]
      linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
    nlinarith [sq_nonneg B]
  refine ⟨D,fun n => ?_⟩
  obtain ⟨m,hm,e⟩ := tangent_square r n
  have hm' : (m:ℝ) ≤ 3*n := by exact_mod_cast hm
  have hs : (m:ℝ)^2 ≤ (3*(n:ℝ))^2 := by gcongr
  have h₁ := (abs_le.mp (h m)).2
  have h₂ := (abs_le.mp (h n)).1
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hp : (tilt r n:ℝ)^2 ≤ (δ*n+D)^2 := by
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg δ),mul_le_mul_of_nonneg_left hm' hb,
      mul_le_mul_of_nonneg_right hb' hn]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

lemma upgrade {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (test : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n)
    (L : ℕ) (B : ℤ) (H : ℕ) :
    ∃ n ≥ H, flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ) := by
  obtain ⟨ε,he,t⟩ := test
  let δ := ε/(2*((L:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ*(2*((L:ℝ)+1)) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨D,hD⟩ := small_tilt r hr K upper δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((L*D+B)/(ε/2))
  obtain ⟨n,hn,h⟩ := t (H+N)
  refine ⟨n,by omega,?_⟩
  have hh : (L:ℝ)*D+B < (n:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n))
  have h₁ := mul_le_mul_of_nonneg_left (hD n) (Nat.cast_nonneg (α:=ℝ) L)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (L:ℝ)*δ ≤ ε/2 by linarith) (Nat.cast_nonneg (α:=ℝ) n)
  have out : (flux r 0 0 n:ℝ)+(L:ℝ)*|(tilt r n:ℝ)|+(B:ℝ) < n := by linarith
  exact_mod_cast out

/-- A subsequence of a single signed sum suffices, without any bound on the rate. -/
theorem single_test {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  by_contra h
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact h (occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ miss
  exact h (uniform r hr (upgrade r hr K hK test) c)


end Sec_Single

section Sec_Offset

private def count (f : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ range n, (f i:ℤ)

private def cone (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (f i:ℤ)*((n-i:ℕ):ℤ)

lemma count_succ (f : ℕ → ℕ) (n : ℕ) : count f (n+1)=count f n+f n := by
  simp [count,sum_range_succ]

lemma cone_succ (f : ℕ → ℕ) (n : ℕ) : cone f (n+1)=cone f n+count f (n+1) := by
  rw [count_succ]
  unfold cone count
  rw [sum_range_succ,show n+1-n=1 by omega,Nat.cast_one,mul_one,← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma short_window (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ count f (n+a)-count f n ∧ count f (n+a)-count f n ≤ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,count_succ]
    have := hf (n+a)
    omega

lemma short_area (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ cone f (n+a)-cone f n-a*count f n ∧
    cone f (n+a)-cone f n-a*count f n ≤ (a:ℤ)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have b := short_window f hf (a+1) n
    rw [← Nat.add_assoc] at b
    rw [← Nat.add_assoc,cone_succ]
    push_cast at *
    constructor <;> linarith [Int.natCast_nonneg a]

lemma shared_tail (f g : ℕ → ℕ) (a b : ℕ) (he : ∀ i, f (i+a)=g (i+b)) (n : ℕ) :
    count f (n+a)-count g (n+b)=count f a-count g b ∧
    cone f (n+a)-cone g (n+b)=(count f a-count g b)*n+(cone f a-cone g b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_add]
    have ec : count f (n+a+1)-count g (n+b+1)=count f a-count g b := by
      rw [count_succ,count_succ,he n]
      linarith [ih.1]
    refine ⟨ec,?_⟩
    rw [cone_succ,cone_succ]
    push_cast
    linarith [ih.2]

lemma move (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (a b : ℕ) (he : ∀ i, f (i+a)=g (i+b)) :
    ∃ m B : ℤ, ∀ n : ℕ, |count f n-count g n| ≤ B ∧
      |cone f n-cone g n+((a:ℤ)-b)*count g n-m*n| ≤ B := by
  let m := count f a-count g b
  let K := |m|+(a:ℤ)+b
  let R := |cone f a-cone g b|+(a:ℤ)^2+(b:ℤ)^2
  have hk : 0≤K := by dsimp [K];positivity
  have hr : 0≤R := by dsimp [R];positivity
  refine ⟨m,K+R+a*K,fun n => ?_⟩
  obtain ⟨hc,hw⟩ := shared_tail f g a b he n
  have ec : |count f n-count g n| ≤ K := by
    dsimp [K,m]
    have := short_window f hf a n
    have := short_window g hg b n
    rw [abs_le]
    have ha := abs_le.mp (le_refl |count f a-count g b|); omega
  have hz := mul_nonneg (Int.natCast_nonneg a) hk
  refine ⟨by linarith,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ec).1 (Int.natCast_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp ec).2 (Int.natCast_nonneg a)
  have wa := short_area f hf a n
  have wb := short_area g hg b n
  have hx := abs_le.mp (le_refl |cone f a-cone g b|)
  dsimp only [m,R]
  rw [abs_le]
  constructor <;> linarith only [hw,h₁,h₂,wa.1,wa.2,wb.1,wb.2,hx.1,hx.2,hk,
    sq_nonneg (a:ℤ),sq_nonneg (b:ℤ)]

lemma move_eventual (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (a b H : ℕ) (he : ∀ i ≥ H, f (i+a)=g (i+b)) :
    ∃ m B : ℤ, ∀ n : ℕ, |count f n-count g n| ≤ B ∧
      |cone f n-cone g n+((a:ℤ)-b)*count g n-m*n| ≤ B := by
  obtain ⟨m,B,h⟩ := move f g hf hg (H+a) (H+b)
    (by intro i;rw [← Nat.add_assoc,← Nat.add_assoc];exact he _ (by omega))
  have e : ((H+a:ℕ):ℤ)-((H+b:ℕ):ℤ)=(a:ℤ)-b := by omega
  simp only [e] at h
  exact ⟨m,B,h⟩

end Sec_Offset

section Sec_Streams

private def src (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if x+J < r x+C then 1 else 0
private noncomputable def mid (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0
private noncomputable def far (r : ℕ → ℕ) (J C x : ℕ) : ℕ :=
  if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0

lemma src_le (r : ℕ → ℕ) (J C x : ℕ) : src r J C x ≤ 1 := by unfold src;split <;> omega
lemma mid_le (r : ℕ → ℕ) (J C x : ℕ) : mid r J C x ≤ 1 := by unfold mid;split <;> omega
lemma far_le (r : ℕ → ℕ) (J C x : ℕ) : far r J C x ≤ 1 := by unfold far;split <;> omega

lemma image_sum (U : ℕ → Prop) [DecidablePred U] (g : ℕ → ℕ)
    (hg : ∀ i, U i → i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ)
    (h : ℕ → ℤ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i=t then h t else 0)) =
      ∑ i ∈ range n, (if U i ∧ g i<n then h (g i) else 0) := by
  rw [← sum_filter,← sum_filter]
  let S := (range n).filter (fun i => U i ∧ g i<n)
  have eq : (range n).filter (fun t => ∃ i, U i ∧ g i=t)=S.image g := by
    ext t
    constructor
    · intro ht
      obtain ⟨hn,i,hi,rfl⟩ := mem_filter.mp ht
      have := mem_range.mp hn
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ((hg i hi).trans_lt this),hi,this⟩,rfl⟩
    intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hu,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hn,i,hu,rfl⟩
  rw [eq,sum_image (gi.mono (show ↑S ⊆ {i | U i} from fun i hi => (mem_filter.mp hi).2.1))]

variable {v : ℕ} {r : ℕ → ℕ}

lemma at_center (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (n : ℕ) :
    count (mid r 0 0) n + 2*count (far r 0 0) n = tilt r n+n := by
  let U (i : ℕ) := i < r i
  let f (i : ℕ) := 2*r i-i
  have hi : Function.Injective f := by
    intro i j e
    have := (hr i).1
    have := (hr j).1
    exact projection_inj_Y r hr i j (Or.inr (by dsimp [f] at e;omega))
  have mid0 (t : ℕ) : (mid r 0 0 t:ℤ) = if ∃ i, U i ∧ r i=t then 1 else 0 := by
    simp [mid,U]
  have far0 (t : ℕ) : (far r 0 0 t:ℤ) = if ∃ i, U i ∧ f i=t then 1 else 0 := by
    have e : (∃ i, U i ∧ 2*r i=t+i) ↔ ∃ i, U i ∧ f i=t := by
      dsimp [U,f]; constructor <;> rintro ⟨i,h,e⟩ <;> exact ⟨i,h,by omega⟩
    simp only [far,add_zero,mul_zero,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    exact if_congr e rfl rfl
  have m := image_sum U r (fun i h => (show i < r i from h).le)
    (row_inj_Y r hr).injOn n (fun _ => 1)
  have b := image_sum U f (fun i h => by dsimp [U] at h; dsimp [f];omega)
    hi.injOn n (fun _ => 1)
  unfold count tilt
  simp only [mid0,far0,sub_add_cancel]
  rw [m,b,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [U,rate,f]
  split_ifs <;> omega

lemma cone_identity (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C n : ℕ) :
    flux r J C n = cone (src r J C) n - cone (mid r J C) n - cone (far r J C) n := by
  let U (i : ℕ) := i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := i+d i
  let w (i : ℕ) := i+2*d i
  have gi : Set.InjOn g {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [g,d] at he
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn w {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [w,d] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  let h (t : ℕ) : ℤ := ((n-t:ℕ):ℤ)
  have e (t : ℕ) : (mid r J C t:ℤ)*h t = if ∃ i, U i ∧ g i=t then h t else 0 := by
    have eq : (∃ i, i+J < r i+C ∧ r i+C=t+J) ↔ ∃ i, U i ∧ g i=t := by
      dsimp [U,g,d];constructor <;> rintro ⟨i,a,b⟩ <;> exact ⟨i,a,by omega⟩
    simp only [mid,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
    exact if_congr eq rfl rfl
  have e' (t : ℕ) : (far r J C t:ℤ)*h t = if ∃ i, U i ∧ w i=t then h t else 0 := by
    have eq : (∃ i, i+J < r i+C ∧ 2*(r i+C)=t+2*J+i) ↔ ∃ i, U i ∧ w i=t := by
      dsimp [U,w,d];constructor <;> rintro ⟨i,a,b⟩ <;> exact ⟨i,a,by omega⟩
    simp only [far,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
    exact if_congr eq rfl rfl
  have em : cone (mid r J C) n = ∑ i ∈ range n, (if U i ∧ g i<n then h (g i) else 0) :=
    (sum_congr rfl (fun t _ => e t)).trans (image_sum U g (by intro i _;dsimp [g];omega) gi n h)
  have ef : cone (far r J C) n = ∑ i ∈ range n, (if U i ∧ w i<n then h (w i) else 0) :=
    (sum_congr rfl (fun t _ => e' t)).trans (image_sum U w (by intro i _;dsimp [w];omega) wi n h)
  rw [em,ef,cone,← sum_sub_distrib,← sum_sub_distrib,flux]
  apply sum_congr rfl
  intro i _
  simp only [U,g,w,d,term,src,h,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega

lemma align (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ H, ∀ t ≥ H, src r J C t=src r 0 0 t ∧
       mid r J C (t+C)=mid r 0 0 (t+J) ∧
       far r J C (t+2*C)=far r 0 0 (t+2*J) := by
  obtain ⟨A,hA⟩ := narrow_band_Y r hr J 0 (J+1)
  obtain ⟨B,hB⟩ := narrow_band_Y r hr 0 0 C
  have agree (i : ℕ) (h : A+B < r i) : i+J < r i+C ↔ i < r i := by
    constructor
    · intro e
      by_contra! hn
      have := hB i (by omega) (by omega)
      omega
    intro e
    by_contra! hn
    have := hA i (by omega) (by omega)
    omega
  refine ⟨2*(A+B)+1,fun t ht => ?_⟩
  simp only [src,mid,far,mul_zero,add_zero]
  refine ⟨if_congr (agree t (by have := (hr t).1;omega)) rfl rfl,?_,?_⟩
  · apply if_congr _ rfl rfl
    constructor <;> rintro ⟨i,hi,e⟩
    · exact ⟨i,(agree i (by omega)).mp hi,by omega⟩
    exact ⟨i,(agree i (by omega)).mpr hi,by omega⟩
  apply if_congr _ rfl rfl
  constructor <;> rintro ⟨i,hi,e⟩
  · exact ⟨i,(agree i (by omega)).mp hi,by omega⟩
  exact ⟨i,(agree i (by omega)).mpr hi,by omega⟩

end Sec_Streams

section Sec_IntegerSlope

variable {v : ℕ} {r : ℕ → ℕ}

lemma change_cut (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ q B : ℤ, ∀ n : ℕ,
      |flux r 0 0 n+((C:ℤ)-J)*tilt r n-flux r J C n-q*n| ≤ B := by
  obtain ⟨H,h⟩ := align hr J C
  obtain ⟨a,A,ha⟩ := move_eventual _ _ (src_le r J C) (src_le r 0 0) 0 0 H
    (by intro i hi; exact (h i hi).1)
  obtain ⟨b,B,hb⟩ := move_eventual _ _ (mid_le r J C) (mid_le r 0 0) C J H
    (fun i hi => (h i hi).2.1)
  obtain ⟨c,D,hc⟩ := move_eventual _ _ (far_le r J C) (far_le r 0 0) (2*C) (2*J) H
    (fun i hi => (h i hi).2.2)
  refine ⟨b+c-a-(C-J),A+B+D,fun n => ?_⟩
  have u := abs_le.mp (ha n).2
  have m := abs_le.mp (hb n).2
  have y := abs_le.mp (hc n).2
  have z := congrArg (fun z : ℤ => ((C:ℤ)-J)*z) (at_center hr n)
  rw [cone_identity hr 0 0,cone_identity hr J C,abs_le]
  push_cast at u m y
  constructor <;> linarith only [u.1,u.2,m.1,m.2,y.1,y.2,z]

theorem line_at_zero (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ q B : ℤ, ∀ n : ℕ, |flux r 0 0 n + c*tilt r n - q*n| ≤ B := by
  let J := (-c).toNat
  let C := c.toNat
  have hm (i : ℕ) : r i+C ≠ i+J := by
    intro e
    exact miss (occurs_at_Y r hr c i (by dsimp [J,C] at e;omega))
  obtain ⟨p,A,h⟩ := change_cut hr J C
  have he : (C:ℤ)-J=c := by dsimp [J,C];omega
  rw [he] at h
  obtain ⟨m,b,H,hH⟩ := flux_affine r hr J C hm
  let R (n : ℕ) := |flux r 0 0 n + c*tilt r n - (m+p)*n|
  let S := ∑ i ∈ range H, R i
  have ha : 0≤A := (abs_nonneg _).trans (h 0)
  have hs : 0≤S := sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨m+p,S+A+|b|,fun n => ?_⟩
  rcases lt_or_ge n H with hl|hl
  · have h₀ : R n ≤ S := single_le_sum (f:=R) (fun i _ => abs_nonneg _) (mem_range.mpr hl)
    exact h₀.trans (by linarith [abs_nonneg b])
  have hp := h n
  rw [hH n hl,abs_le] at hp
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,neg_le_abs b,le_abs_self b,hs]

lemma sublinear_tilt (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (δ : ℝ) (hd : 0<δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(tilt r n:ℝ)| ≤ δ*n+D := by
  have hm (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact miss (occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ hm
  exact small_tilt r hr K hK δ hd

private def Slope (r : ℕ → ℕ) (q : ℤ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ H : ℕ, ∀ n ≥ H, |(flux r 0 0 n:ℝ)-q*n| ≤ ε*n

lemma line_limit (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (q B : ℤ)
    (line : ∀ n : ℕ, |flux r 0 0 n+c*tilt r n-q*n| ≤ B) : Slope r q := by
  intro ε he
  let δ := ε/(2*(|(c:ℝ)|+1))
  have hd : 0<δ := by dsimp [δ];positivity
  have hδ : δ*(2*(|(c:ℝ)|+1))=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,hD⟩ := sublinear_tilt hr c miss δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt (((B:ℝ)+|(c:ℝ)| * D)/(ε/2))
  refine ⟨N,fun n hn => ?_⟩
  have h₁ : (B:ℝ)+|(c:ℝ)| * D < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0<ε/2)).mp (hN.trans_le (by exact_mod_cast hn))
  have h₂ := mul_le_mul_of_nonneg_left (hD n) (abs_nonneg (c:ℝ))
  have h₃ : |(flux r 0 0 n:ℝ)+c*(tilt r n:ℝ)-q*n| ≤ (B:ℝ) := by exact_mod_cast line n
  have h₄ := congrArg (fun t : ℝ => t*n) hδ
  have h₅ : 0 ≤ δ*n := by positivity
  rw [← abs_mul] at h₂
  rw [abs_le] at h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅]

theorem integer_slope (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ q : ℤ, 1 ≤ q ∧ Slope r q ∧
      ∃ B : ℤ, ∀ n : ℕ, |flux r 0 0 n + c*tilt r n - q*n| ≤ B := by
  obtain ⟨q,B,h⟩ := line_at_zero hr c miss
  have limit := line_limit hr c miss q B h
  refine ⟨q,?_,limit,B,h⟩
  by_contra! hq
  obtain ⟨N,hN⟩ := limit (1/2) (by norm_num)
  apply miss
  apply single_test r hr _ c
  refine ⟨1/2,by norm_num,fun H => ⟨H+N,by omega,?_⟩⟩
  have qn : (q:ℝ) ≤ 0 := by exact_mod_cast (by omega : q ≤ 0)
  linarith only [(abs_le.mp (hN (H+N) (by omega))).2,
    mul_nonpos_of_nonpos_of_nonneg qn (Nat.cast_nonneg (α:=ℝ) (H+N))]

lemma unique_slope {p q : ℤ} (hp : Slope r p) (hq : Slope r q) : p=q := by
  obtain ⟨P,hP⟩ := hp (1/4) (by norm_num)
  obtain ⟨Q,hQ⟩ := hq (1/4) (by norm_num)
  let n := P+Q+1
  have h₁ := abs_le.mp (hP n (by dsimp [n];omega))
  have h₂ := abs_le.mp (hQ n (by dsimp [n];omega))
  have hn : (0:ℝ)<n := by exact_mod_cast (by dsimp [n];omega : 0<n)
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have h' : (p:ℝ)+1 ≤ q := by exact_mod_cast (by omega : p+1 ≤ q)
    linarith [mul_le_mul_of_nonneg_right h' hn.le]
  have h' : (q:ℝ)+1 ≤ p := by exact_mod_cast (by omega : q+1 ≤ p)
  linarith [mul_le_mul_of_nonneg_right h' hn.le]

theorem two_lines (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c d : ℤ) (ne : c ≠ d)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v)
    (md : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v) :
    ∃ q : ℤ, 1 ≤ q ∧ ∃ K : ℤ, ∀ n : ℕ,
      |tilt r n| ≤ K ∧ |flux r 0 0 n-q*n| ≤ K := by
  obtain ⟨p,hp,lp,A,a⟩ := integer_slope hr c mc
  obtain ⟨q,_,lq,B,b⟩ := integer_slope hr d md
  have he := unique_slope lp lq
  subst q
  have ha : 0≤A := (abs_nonneg _).trans (a 0)
  have hb : 0≤B := (abs_nonneg _).trans (b 0)
  refine ⟨p,hp,A+B+A+|c| * (A+B),fun n => ?_⟩
  have a' := abs_le.mp (a n)
  have b' := abs_le.mp (b n)
  have hh : |(c-d)*tilt r n| ≤ A+B := by rw [abs_le];constructor <;> linarith
  have ht : |tilt r n| ≤ A+B := by
    rw [abs_mul] at hh
    have hcd : (1:ℤ) ≤ |c-d| := by have := abs_pos.mpr (sub_ne_zero.mpr ne);omega
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hcd) hh
  have hc := mul_le_mul_of_nonneg_left ht (abs_nonneg c)
  rw [← abs_mul] at hc
  refine ⟨by linarith [mul_nonneg (abs_nonneg c) (show 0≤A+B by omega)],?_⟩
  rw [abs_le] at hc ⊢
  constructor <;> linarith
end Sec_IntegerSlope

section Sec_SlopeTest

theorem no_integer_limit {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (test : ∀ q : ℤ, 1 ≤ q → ∃ ε : ℝ, 0<ε ∧ ∀ H : ℕ, ∃ n ≥ H,
      ε*n < |(flux r 0 0 n:ℝ)-q*n|)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  by_contra miss
  obtain ⟨q,hq,lim,_⟩ := integer_slope hr c miss
  obtain ⟨ε,he,w⟩ := test q hq
  obtain ⟨H,h⟩ := lim ε he
  obtain ⟨n,hn,b⟩ := w H
  exact (h n hn).not_gt b

theorem unbounded_tilt {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (test : ∀ B : ℤ, ∃ n, B < |tilt r n|)
    (c d : ℤ) (ne : c ≠ d) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨ (∃ n : ℕ, |d| ≤ n ∧ V n d=v) := by
  by_contra! h
  have hc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by rintro ⟨i,hi,e⟩;exact h.1 i hi e
  have hd : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v := by rintro ⟨i,hi,e⟩;exact h.2 i hi e
  obtain ⟨_,_,B,b⟩ := two_lines hr c d ne hc hd
  obtain ⟨n,h⟩ := test B
  exact (b n).1.not_gt h

end Sec_SlopeTest

section Sec_Search

private structure History where
  cols : List ℕ
  rows : List ℕ
  ends : List ℕ

private def empty : History := ⟨[],[],[]⟩

private def put (s : History) (t d : ℕ) : History :=
  ⟨d::s.cols,(t+d)::s.rows,(t+2*d)::s.ends⟩

private def free (s : History) (t : ℕ) (lo : List ℕ) (d : ℕ) : Bool :=
  !(s.cols.contains d || s.rows.contains (t+d) || s.ends.contains (t+2*d) || lo.contains d)

private def scan (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, d => d
  | f+1, d => if ok d then d else scan ok f (d+1)

private def chooseAt (s : History) (t : ℕ) (lo : List ℕ) (f : ℕ → Bool) : Bool :=
  let d := scan (free s t lo) 24 0
  if d == 24 then true else f d

private def lower (s : History) (t : ℕ) (lo : List ℕ) (f : History → List ℕ → Bool) : Bool :=
  f s lo || chooseAt s t lo (fun d => f (put s t d) (d::lo))

private def demand (s : History) (t : ℕ) (lo : List ℕ) : ℕ :=
  (s.rows.contains t).toNat + (s.ends.contains t).toNat + (lo.contains 0).toNat

private def high (s : History) (t : ℕ) (lo : List ℕ) (f : History → Bool) : Bool :=
  if t == 0 && !(lo.contains 0) then false else
  let a := demand s t lo
  if a == 0 then f s else
  if a == 1 then
    chooseAt s t lo fun d =>
      if d == 0 || s.ends.contains (t+d) || s.rows.contains (t+2*d)
      then false else f (put s t d)
  else false

private def survives : ℕ → ℕ → History → History → History → Bool
  | 0, _, _, _, _ => true
  | n+1, t, a, b, c =>
    lower a t [] fun a' lo =>
    lower b t lo fun b' lo' =>
    high c t lo' fun c' => survives n (t+1) a' b' c'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem no_survivor : survives 14 0 empty empty empty = false := by
  decide +kernel

end Sec_Search

section Sec_Trace

private def rays (v : ℕ) (r : ℕ → ℕ) : Prop := ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v

private noncomputable def entry (j i d : ℕ) : ℕ := a ((i+j+d)*(i+j+d)+i)

private structure Tracks (s : History) (r : ℕ → ℕ) (j z t : ℕ) : Prop where
  cols : ∀ d, d ∈ s.cols ↔ ∃ i < z+t, r i=i+j+d
  rows : ∀ u, u ∈ s.rows ↔ ∃ i < z+t, i+j ≤ r i ∧ r i=z+j+u
  ends : ∀ u, u ∈ s.ends ↔ ∃ i < z+t, i+j ≤ r i ∧ 2*r i=z+2*j+u+i

private def Listed (lo : List ℕ) (v j x : ℕ) := ∀ d, d ∈ lo ↔ entry j x d < v

variable {s : History} {j z t d v x : ℕ} {r : ℕ → ℕ} {lo : List ℕ}

lemma initial (h : ∀ i < z, r i < i+j) : Tracks empty r j z 0 := by
  constructor <;> intro p <;> simp only [empty,List.not_mem_nil,add_zero,false_iff] <;>
    rintro ⟨i,hi,he⟩ <;> have := h i hi <;> omega

lemma Tracks.skip (h : Tracks s r j z t) (hn : r (z+t) < z+t+j) :
    Tracks s r j z (t+1) := by
  constructor
  · intro p
    rw [h.cols]
    constructor <;> rintro ⟨i,hi,he⟩
    · exact ⟨i,by omega,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,he⟩
  · intro p
    rw [h.rows]
    constructor <;> rintro ⟨i,hi,hm,he⟩
    · exact ⟨i,by omega,hm,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,hm,he⟩
  · intro p
    rw [h.ends]
    constructor <;> rintro ⟨i,hi,hm,he⟩
    · exact ⟨i,by omega,hm,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,hm,he⟩

lemma Tracks.add (h : Tracks s r j z t) (hn : r (z+t) = z+t+j+d) :
    Tracks (put s t d) r j z (t+1) := by
  constructor
  · intro p
    simp only [put,List.mem_cons,h.cols]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨z+t,by omega,hn⟩
      exact ⟨i,by omega,he⟩
    rintro ⟨i,hi,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,he⟩
  · intro p
    simp only [put,List.mem_cons,h.rows]
    constructor
    · rintro (rfl|⟨i,hi,hm,he⟩)
      · exact ⟨z+t,by omega,by omega,by omega⟩
      exact ⟨i,by omega,hm,he⟩
    rintro ⟨i,hi,hm,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,hm,he⟩
  · intro p
    simp only [put,List.mem_cons,h.ends]
    constructor
    · rintro (rfl|⟨i,hi,hm,he⟩)
      · exact ⟨z+t,by omega,by omega,by omega⟩
      exact ⟨i,by omega,hm,he⟩
    rintro ⟨i,hi,hm,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,hm,he⟩

lemma at_entry (hr : rays v r) (x j d : ℕ) : entry j x d = v ↔ r x=x+j+d := by
  constructor
  · intro he
    exact actual_left_injective (hr x).1 (by omega) ((hr x).2.trans he.symm)
  intro h
  unfold entry
  rw [← h]
  exact (hr x).2

lemma picked (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (e : r (z+t)=z+t+j+d) :
    free s t lo d = true ∧ ∀ b < d, free s t lo b = false := by
  constructor
  · have e₁ : d ∉ s.cols := by
      intro hd
      obtain ⟨i,hi,he⟩ := (h.cols d).mp hd
      exact hi.ne (projection_inj_Y r hr _ _ (Or.inl (by omega)))
    have e₂ : t+d ∉ s.rows := by
      intro hd
      obtain ⟨i,hi,_,he⟩ := (h.rows _).mp hd
      exact hi.ne (row_inj_Y r hr (by omega))
    have e₃ : t+2*d ∉ s.ends := by
      intro hd
      obtain ⟨i,hi,_,he⟩ := (h.ends _).mp hd
      exact hi.ne (projection_inj_Y r hr _ _ (Or.inr (by omega)))
    have e₄ : d ∉ lo := fun hd => (l d).mp hd |>.ne ((at_entry hr _ _ _).mpr e)
    simp [free,e₁,e₂,e₃,e₄]
  intro b hb
  by_cases hlow : b ∈ lo
  · simp [free,hlow]
  have hl := le_of_not_gt (mt (l b).mpr hlow)
  obtain ⟨i,hi,he⟩ := earlier_Y r hr (z+t+j+b) (z+t) (by omega) (by omega) hl
  have hi' : i < z+t := by omega
  rcases he with he|he|he
  · have hm := (h.rows (t+b)).mpr ⟨i,hi',by omega,by omega⟩
    simp [free,hm]
  · have hm := (h.cols b).mpr ⟨i,hi',by omega⟩
    simp [free,hm]
  have hm := (h.ends (t+2*b)).mpr ⟨i,hi',by omega,by omega⟩
  simp [free,hm]

lemma scan_first {ok : ℕ → Bool} (hd : ok d = true) (h : ∀ b < d, ok b = false)
    (f b : ℕ) (hb : b ≤ d) : scan ok f b = d ∨ scan ok f b = b+f := by
  induction f generalizing b with
  | zero => right; simp [scan]
  | succ f ih =>
    by_cases he : b=d
    · subst b
      simp [scan,hd]
    rw [scan,if_neg (by rw [h b (by omega)]; decide)]
    rcases ih (b+1) (by omega) with e|e <;> omega

lemma choose_sound (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (e : r (z+t)=z+t+j+d) (f : ℕ → Bool) (hf : f d=true) :
    chooseAt s t lo f=true := by
  obtain ⟨ha,hb⟩ := picked hr h l e
  rcases scan_first ha hb 24 0 (Nat.zero_le _) with u|u
  · simp [chooseAt,u,hf]
  simp [chooseAt,u]

lemma lower_sound (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (f : History → List ℕ → Bool)
    (hf : ∀ s' lo', Tracks s' r j z (t+1) → Listed lo' (v+1) j (z+t) → f s' lo'=true) :
    lower s t lo f=true := by
  rw [lower,Bool.or_eq_true]
  rcases lt_or_ge (r (z+t)) (z+t+j) with hn|hn
  · left
    apply hf _ _ (h.skip hn)
    intro b
    rw [l]
    have he : entry j (z+t) b ≠ v := fun he => by
      have := (at_entry hr _ _ _).mp he
      omega
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
  right
  apply choose_sound hr h l hd
  apply hf _ _ (h.add hd)
  intro b
  rw [List.mem_cons,l]
  have he := at_entry hr (z+t) j b
  omega

end Sec_Trace

section Sec_Window

private def RowAt (r : ℕ → ℕ) (j x : ℕ) := ∃ i, i+j < r i ∧ r i=x+j
private def FarAt (r : ℕ → ℕ) (j x : ℕ) := ∃ i, i+j < r i ∧ 2*r i=x+2*j+i

private def ExactAt (r : ℕ → ℕ) (j x : ℕ) : Prop :=
  (if x+j < r x then (1:ℕ) else 0) = (if RowAt r j x then 1 else 0) +
    (if FarAt r j x then 1 else 0) + (if entry j x 0 < 2 then 1 else 0)

variable {s : History} {j z t x : ℕ} {r : ℕ → ℕ} {lo : List ℕ}

lemma disjoint (h : ExactAt r j x) (hr : RowAt r j x) (hf : FarAt r j x) : False := by
  unfold ExactAt at h
  rw [if_pos hr,if_pos hf] at h
  split_ifs at h <;> omega

lemma exact_demand (h : Tracks s r j z t) (l : Listed lo 2 j (z+t))
    (e : ExactAt r j (z+t)) :
    demand s t lo = if z+t+j < r (z+t) then 1 else 0 := by
  have a₁ : t ∈ s.rows ↔ RowAt r j (z+t) := by
    rw [h.rows]
    constructor
    · rintro ⟨i,hi,hm,he⟩
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,he⟩
    exact ⟨i,by omega,by omega,by omega⟩
  have a₂ : t ∈ s.ends ↔ FarAt r j (z+t) := by
    rw [h.ends]
    constructor
    · rintro ⟨i,hi,hm,he⟩
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,he⟩
    exact ⟨i,by omega,by omega,by omega⟩
  unfold ExactAt at e
  rw [e]
  have b (u : Bool) : u.toNat = if u then 1 else 0 := by cases u <;> rfl
  simp only [demand,b]
  simp [a₁,a₂,l 0]

lemma scan_le (ok : ℕ → Bool) (f b : ℕ) : scan ok f b ≤ b+f := by
  induction f generalizing b with
  | zero => simp [scan]
  | succ f ih =>
    rw [scan]
    split
    · omega
    have := ih (b+1)
    omega

lemma high_sound (hr : rays 2 r) (h : Tracks s r j z t) (l : Listed lo 2 j (z+t))
    (start : entry j z 0 < 2) (ht : t < 14)
    (miss : r (z+t) ≠ z+t+j)
    (perfect : ∀ x, z ≤ x → x < z+60 → ExactAt r j x)
    (f : History → Bool) (hf : ∀ s', Tracks s' r j z (t+1) → f s'=true) :
    high s t lo f=true := by
  have initial_ok : (t == 0 && !(lo.contains 0)) = false := by
    by_cases ht' : t=0
    · subst t
      have : 0 ∈ lo := (l 0).mpr (by simpa using start)
      simp [this]
    simp [ht']
  have dem := exact_demand h l (perfect (z+t) (by omega) (by omega))
  unfold high
  rw [initial_ok,dem]
  rcases lt_or_gt_of_ne miss with neg|pos
  · simpa [not_lt.mpr neg.le] using hf s (h.skip neg)
  simp only [if_pos pos,Bool.false_eq_true,if_false,beq_iff_eq,one_ne_zero,if_true]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le pos.le
  have hp : 0<d := by omega
  by_cases hcap : d < 24
  swap
  · obtain ⟨a,b⟩ := picked hr h l hd
    have := scan_le (free s t lo) 24 0
    have eq : scan (free s t lo) 24 0=24 := by
      rcases scan_first a b 24 0 (Nat.zero_le _) with u|u <;> omega
    simp [chooseAt,eq]
  have e₁ : t+d ∉ s.ends := by
    intro he
    obtain ⟨i,hi,_,eq⟩ := (h.ends _).mp he
    exact disjoint (perfect (z+t+d) (by omega) (by omega))
      ⟨z+t,pos,by omega⟩ ⟨i,by omega,by omega⟩
  have e₂ : t+2*d ∉ s.rows := by
    intro he
    obtain ⟨i,hi,_,eq⟩ := (h.rows _).mp he
    exact disjoint (perfect (z+t+2*d) (by omega) (by omega))
      ⟨i,by omega,by omega⟩ ⟨z+t,pos,by omega⟩
  apply choose_sound hr h l hd
  simp [e₁,e₂,hp.ne',hf _ (h.add hd)]

lemma before {v : ℕ} (hv : v ≤ 2) (hr : rays v r)
    (first : ∀ i < z, 2 ≤ entry j i 0)
    (miss : ∀ i < z, r i ≠ i+j) (i : ℕ) (hi : i < z) : r i < i+j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra! hn
    have hp := miss i hi
    have ht : v ≤ a ((i+j)*(i+j)+i) := by simpa [entry] using hv.trans (first i hi)
    obtain ⟨u,hu,he⟩ := earlier_Y r hr (i+j) i (by omega) (by omega) ht
    have := ih u (by omega) (by omega)
    omega

lemma window_loss (hr : rays 2 r) (start : entry j z 0 < 2)
    (first : ∀ i < z, 2 ≤ entry j i 0)
    (miss : ∀ i < z+14, r i ≠ i+j) :
    ∃ x, z ≤ x ∧ x < z+60 ∧ ¬ ExactAt r j x := by
  by_contra! perfect
  choose r₀ h₀ using fun i => actual_left_rays i 0
  choose r₁ h₁ using fun i => actual_left_rays i 1
  have run (n t : ℕ) (ht : t+n=14) (a b c : History)
      (ha : Tracks a r₀ j z t) (hb : Tracks b r₁ j z t) (hc : Tracks c r j z t) :
      survives n t a b c=true := by
    induction n generalizing t a b c with
    | zero => rfl
    | succ n ih =>
      rw [survives]
      apply lower_sound (v:=0) h₀ ha (by intro d; simp)
      intro a' lo ha' hla
      apply lower_sound (v:=1) h₁ hb hla
      intro b' lo' hb' hlb
      apply high_sound hr hc hlb start (by omega) (miss _ (by omega)) perfect
      intro c' hc'
      exact ih _ (by omega) _ _ _ ha' hb' hc'
  have low {v : ℕ} {g : ℕ → ℕ} (hv : v<2) (hg : rays v g) : ∀ i < z, g i ≠ i+j := by
    intro i hi eq
    have := (at_entry hg i j 0).mpr (by omega)
    have := first i hi
    omega
  have a₀ := initial (before (by decide : 0 ≤ 2) h₀ first (low (by decide : 0 < 2) h₀))
  have a₁ := initial (before (by decide : 1 ≤ 2) h₁ first (low (by decide : 1 < 2) h₁))
  have a₂ := initial (before le_rfl hr first (fun i hi => miss i (by omega)))
  have he := run 14 0 rfl empty empty empty a₀ a₁ a₂
  rw [no_survivor] at he
  contradiction

end Sec_Window

section Sec_Two

lemma small_inputs (j : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ x, x ∈ E ↔ entry j x 0 < 2 := by
  obtain ⟨B,hb⟩ := tail_cells_Y j 0 2
  let E := (range B).filter (fun x => entry j x 0 < 2)
  have he (x : ℕ) : x ∈ E ↔ entry j x 0 < 2 := by
    rw [show E = _ from rfl,mem_filter,mem_range]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    by_contra! hn
    have : 2 ≤ entry j x 0 := by simpa [entry] using (hb x hn).2
    omega
  let f (x : ℕ) := entry j x 0
  have hin : Function.Injective f := by
    intro x y h
    by_contra hn
    simp only [f,entry,add_zero] at h
    apply distinct_on_conflict (by omega : x ≤ 2*(x+j)) (by omega : y ≤ 2*(y+j))
      (by omega) _ h
    right
    left
    dsimp
    omega
  have sub : E.image f ⊆ range 2 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((he x).mp hx)
  have := card_le_card sub
  rw [card_image_of_injective _ hin,card_range] at this
  exact ⟨E,this,he⟩

lemma first_lower (j : ℕ) : ∃ z, entry j z 0 < 2 ∧ ∀ i < z, 2 ≤ entry j i 0 := by
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨u,_,hu⟩ := nonpositive_Q r hr
  have h : ∃ z, entry j z 0 < 2 := by
    refine ⟨u j,?_⟩
    have he := (at_entry (v:=0) hr (u j) j 0).mpr (by simpa using hu j)
    omega
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => le_of_not_gt (Nat.find_min h hi)⟩

lemma perfect_if_two {r : ℕ → ℕ} (hr : rays 2 r) (j d : ℕ) (hd : 0 < d)
    (miss : ∀ i, r i ≠ i+j)
    (other : ∀ i, r i ≠ i+j+d) (x : ℕ) : ExactAt r j x := by
  obtain ⟨E,hE,mem⟩ := small_inputs j
  have lower (t : ℕ) (ht : t ∉ E) : 2*0 ≤ t ∧ 2 ≤ a ((t+j-0)*(t+j-0)+t) := by
    have h := le_of_not_gt (mt (mem t).mpr ht)
    exact ⟨by omega,by simpa [entry] using h⟩
  have hm (i : ℕ) : r i+0 ≠ i+j := by simpa using miss i
  have bound := cover_Y r hr j 0 hm E lower
  unfold ExactAt
  simp only [← mem x]
  have hx := bound x
  simp only [add_zero] at hx
  unfold RowAt FarAt
  refine le_antisymm hx ?_
  by_contra! he
  have hc : ({d} : Finset ℕ).card+({x} : Finset ℕ).card < E.card := by
    apply (resources_Y r hr j 0 hm {d} E {x} (by simp; omega) ?_ ?_).1
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      simpa using other
    intro t
    have := bound t
    simp only [mem_singleton,add_zero] at this ⊢
    by_cases h : t=x
    · subst t
      rw [if_pos rfl]
      omega
    rw [if_neg h,add_zero]
    exact this
  rw [card_singleton,card_singleton] at hc
  omega

theorem hit_pair (j d : ℕ) (hd : 0 < d) :
    (∃ n : ℕ, |-(j:ℤ)| ≤ n ∧ V n (-(j:ℤ))=2) ∨
    (∃ n : ℕ, |-((j:ℤ)+d)| ≤ n ∧ V n (-((j:ℤ)+d))=2) := by
  choose r hr using fun i => actual_left_rays i 2
  by_contra h
  have miss (i : ℕ) : r i ≠ i+j := by
    intro he
    exact h (Or.inl (occurs_at_Y r hr _ i (by omega)))
  have other (i : ℕ) : r i ≠ i+j+d := by
    intro he
    exact h (Or.inr (occurs_at_Y r hr _ i (by omega)))
  obtain ⟨z,start,first⟩ := first_lower j
  obtain ⟨x,_,_,bad⟩ := window_loss hr start first (fun i _ => miss i)
  exact bad (perfect_if_two hr j d hd miss other x)

theorem two_nonpositive (c e : ℤ) (hce : c < e) (he : e ≤ 0) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=2) ∨ (∃ n : ℕ, |e| ≤ n ∧ V n e=2) := by
  have h := hit_pair (-e).toNat (e-c).toNat (by omega)
  rw [show -(((-e).toNat:ℤ)+(e-c).toNat)=c by omega,
      show -((-e).toNat:ℤ)=e by omega] at h
  exact h.symm

end Sec_Two

section Sec_Rigidity

variable {r : ℕ → ℕ} {j : ℕ}

lemma first_defect (hr : rays 2 r) (miss : ∀ i, r i ≠ i+j) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∃ w : ℕ, ∀ x : ℕ,
      (if x+j < r x then (1:ℕ) else 0)+(if x=w then 1 else 0) ≤
      (if RowAt r j x then 1 else 0)+(if FarAt r j x then 1 else 0)+(if x∈E then 1 else 0) := by
  obtain ⟨E,hE,mem⟩ := small_inputs j
  obtain ⟨z,start,first⟩ := first_lower j
  obtain ⟨w,_,_,bad⟩ := window_loss hr start first (fun i _ => miss i)
  have lower (t : ℕ) (ht : t ∉ E) : 2*0 ≤ t ∧ 2 ≤ a ((t+j-0)*(t+j-0)+t) := by
    have h := le_of_not_gt (mt (mem t).mpr ht)
    exact ⟨by omega,by simpa [entry] using h⟩
  refine ⟨E,hE,w,fun x => ?_⟩
  have hx := cover_Y r hr j 0 (by simpa using miss) E lower x
  simp only [add_zero] at hx
  unfold RowAt FarAt
  by_cases e : x=w
  · subst x
    unfold ExactAt RowAt FarAt at bad
    simp only [← mem w] at bad
    rw [if_pos rfl]
    omega
  rw [if_neg e,add_zero]
  exact hx

theorem two_flux (hr : rays 2 r) (miss : ∀ i, r i ≠ i+j) :
    ∃ b : ℤ, ∃ H : ℕ, ∀ n ≥ H, flux r j 0 n = (n:ℤ)+b := by
  obtain ⟨E,hE,w,h⟩ := first_defect hr miss
  let U (i : ℕ) := i+j < r i
  let d (i : ℕ) := r i-(i+j)
  have ci : Set.InjOn (fun i => i+d i) {i | U i} := by
    intro i hi t ht he
    change i+j < r i at hi
    change t+j < r t at ht
    dsimp [d] at he
    exact row_inj_Y r hr (by omega)
  have vi : Set.InjOn (fun i => i+2*d i) {i | U i} := by
    intro i hi t ht he
    change i+j < r i at hi
    change t+j < r t at ht
    dsimp [d] at he
    exact projection_inj_Y r hr i t (Or.inr (by omega))
  have upper (n : ℕ) : flux r j 0 n ≤ (n:ℤ)+w := by
    have h₁ := charge_Y U d {0} E {w} ci vi (by
      intro x
      have e₁ : (∃ i, U i ∧ i+d i=x) ↔ RowAt r j x := by
        dsimp [U,d,RowAt]
        constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
      have e₂ : (∃ i, U i ∧ i+2*d i=x) ↔ FarAt r j x := by
        dsimp [U,d,FarAt]
        constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
      rw [if_congr e₁ rfl rfl,if_congr e₂ rfl rfl]
      by_cases hU : x+j < r x <;> simpa only [U,hU,if_true,if_false,mem_singleton] using h x) (by simp; omega) n
    simp only [U,d,card_singleton,one_mul,sum_singleton] at h₁
    unfold flux
    rw [← sum_filter]
    simp only [add_zero,term,sum_sub_distrib,← Nat.cast_sum]
    omega
  obtain ⟨m,b,hm,H,hH⟩ := missing_slope r hr j 0 (by simpa using miss)
  have he : m=1 := by
    let n := H+b.natAbs+w+1
    have ht := upper n
    rw [hH n (by dsimp [n]; omega)] at ht
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (Int.natCast_nonneg n)
    dsimp [n] at *
    omega
  subst m
  exact ⟨b,H,fun n hn => by simpa using hH n hn⟩

lemma reverse_term (r : ℕ → ℕ) (j n i : ℕ) :
    (if i+0 < r i+0 then term n i (r i+0-(i+0)) else 0) ≤
      (if i+j < r i+0 then term n i (r i+0-(i+j)) else 0) +
      (j:ℤ)*rate r (n+2*j) i +
      (if i < r i ∧ r i < i+j then (i:ℤ)+3*j-n else 0) := by
  simp only [rate,term,add_zero]
  by_cases h : i < r i
  · simp only [if_pos h,mul_add]
    split_ifs <;> simp <;> omega
  simp [h,show ¬(i+j < r i) by omega]

lemma reverse_cut (hr : rays 2 r) (hj : 0 < j) (miss : ∀ i, r i ≠ i+j) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, flux r 0 0 n ≤
      flux r j 0 n + n + (j:ℤ)*tilt r (n+2*j)+B := by
  have present (d : ℕ) : ∃ i, d ∈ Ico 1 j → r i=i+d := by
    by_cases h : d ∈ Ico 1 j
    · obtain ⟨hd,hd'⟩ := mem_Ico.mp h
      by_cases hit : ∃ i, r i=i+d
      · exact ⟨hit.choose,fun _ => hit.choose_spec⟩
      push Not at hit
      obtain ⟨z,start,first⟩ := first_lower d
      obtain ⟨x,_,_,bad⟩ := window_loss hr start first (fun i _ => hit i)
      exfalso
      exact bad (perfect_if_two hr d (j-d) (by omega) hit (by intro i; have := miss i; omega) x)
    exact ⟨0,fun hh => (h hh).elim⟩
  choose v hv using present
  let S := (Ico 1 j).image v
  have hc : S.card = j-1 := by
    rw [show S = _ from rfl,card_image_of_injOn,Nat.card_Ico]
    intro d hd e he eq
    have h := hv d hd
    rw [eq] at h
    have := hv e he
    omega
  refine ⟨(∑ i ∈ S, ((i:ℤ)+3*j))+2*(j:ℤ)^2,S.sup id+1,fun n hn => ?_⟩
  have eq : (range n).filter (fun i => i < r i ∧ r i < i+j) = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
      have hd : r i-i ∈ Ico 1 j := mem_Ico.mpr (by omega)
      have := hv (r i-i) hd
      exact mem_image.mpr ⟨_,hd,projection_inj_Y r hr _ i (Or.inl (by omega))⟩
    · intro hi
      have h : i ≤ S.sup id := le_sup (f:=id) hi
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      have := hv d hd
      have := mem_Ico.mp hd
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have rate_sum : (∑ i ∈ range n, rate r (n+2*j) i) ≤ ∑ i ∈ range (n+2*j), rate r (n+2*j) i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i _ _
    unfold rate
    split_ifs <;> omega
  have b := sum_le_sum (s:=range n) (fun i _ => reverse_term r j n i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter (p:=fun i => i < r i ∧ r i < i+j),eq,sum_sub_distrib,
    sum_const,hc,nsmul_eq_mul,Nat.cast_sub hj,Nat.cast_one] at b
  unfold flux tilt
  push_cast
  linarith [mul_le_mul_of_nonneg_left rate_sum (Int.natCast_nonneg j)]

end Sec_Rigidity

section Sec_Limits

/-- An omitted *negative* column for 2 forces F(n)/n to converge to two. -/
theorem two_negative_limit {r : ℕ → ℕ} (hr : rays 2 r) (j : ℕ) (hj : 0 < j)
    (miss : ∀ i, r i ≠ i+j) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ n ≥ H, |(flux r 0 0 n:ℝ)-2*n| ≤ ε*n := by
  obtain ⟨K,hK⟩ := upper_missing r hr j 0 (by simpa using miss)
  obtain ⟨b,H,h⟩ := two_flux hr miss
  obtain ⟨B,P,hP⟩ := reverse_cut hr hj miss
  let δ := ε/(2*j)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have eδ : (j:ℝ)*δ = ε/2 := by
    have eq : δ*(2*j) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨D,hD⟩ := small_tilt r hr K hK δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((3*(j:ℝ)^2-b+j*D)/(ε/2))
  obtain ⟨M,hM⟩ := exists_nat_gt (((b:ℝ)+B+j*(δ*(2*j)+D))/(ε/2))
  refine ⟨H+P+N+M,fun n hn => ?_⟩
  have lo := negative_cut r hr j hj miss n
  have hi := hP n (by omega)
  rw [h n (by omega)] at lo hi
  have h₁ : 3*(j:ℝ)^2-b+j*D < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hN.trans_le (by exact_mod_cast (by omega : N≤n)))
  have h₂ : (b:ℝ)+B+j*(δ*(2*j)+D) < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hM.trans_le (by exact_mod_cast (by omega : M≤n)))
  have hj' := Nat.cast_nonneg (α:=ℝ) j
  have f := mul_le_mul_of_nonneg_left (abs_le.mp (hD n)).1 hj'
  have g := mul_le_mul_of_nonneg_left (abs_le.mp (hD (n+2*j))).2 hj'
  push_cast at g
  have e := congrArg (fun t : ℝ => t*n) eδ
  have low : (n:ℝ)+b+n ≤ (flux r 0 0 n:ℝ) - j*(tilt r n:ℝ) + 3*(j:ℝ)^2 := by
    exact_mod_cast lo
  have high : (flux r 0 0 n:ℝ) ≤ (n:ℝ)+b+n+j*(tilt r (n+2*j):ℝ)+B := by
    exact_mod_cast hi
  rw [abs_le]
  constructor <;> linarith

/-- Thus a subsequence separated from slope two in either direction
is sufficient for the occurrence of 2 in every strictly negative column. -/
theorem two_negative {r : ℕ → ℕ} (hr : rays 2 r)
    (escape : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, ε*n < |(flux r 0 0 n:ℝ)-2*n|)
    (c : ℤ) (hc : c<0) : ∃ n : ℕ, |c| ≤ n ∧ V n c=2 := by
  by_contra h
  have miss (i : ℕ) : r i ≠ i+(-c).toNat := by
    intro e
    exact h (occurs_at_Y r hr c i (by omega))
  obtain ⟨ε,he,a⟩ := escape
  obtain ⟨H,hH⟩ := two_negative_limit hr _ (by omega) miss ε he
  obtain ⟨n,hn,hh⟩ := a H
  exact (hH n hn).not_gt hh

end Sec_Limits

section Sec_PeriodMean

private noncomputable def pair (r : ℕ → ℕ) (J C d t : ℕ) :=
  src r J C (t+d)+far r J C t

lemma count_add (f g : ℕ → ℕ) (n : ℕ) :
    count (fun i => f i+g i) n = count f n + count g n := by
  simp [count,sum_add_distrib]

lemma count_same (f g : ℕ → ℕ) (H : ℕ) (h : ∀ i ≥ H, f i=g i) :
    ∃ A : ℤ, ∀ n, |count f n-count g n| ≤ A := by
  let F (i : ℕ) := |count f i-count g i|
  let B := ∑ i ∈ range (H+1), F i
  have hb (n : ℕ) (hn : n ≤ H) : F n ≤ B :=
    single_le_sum (f:=F) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  refine ⟨B,fun n => ?_⟩
  rcases le_total n H with hn|hn
  · exact hb n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have he := (shared_tail f g H H (fun i => h (i+H) (by omega)) k).1
  rw [he]
  exact hb H le_rfl

variable {v : ℕ} {r : ℕ → ℕ}

lemma pair_count (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C d : ℕ)
    (miss : ∀ i, r i+C≠i+J) :
    ∃ A : ℤ, ∀ n, |count (pair r J C d) n-(tilt r n+n)| ≤ A := by
  obtain ⟨H,h⟩ := align hr J C
  obtain ⟨K,hk⟩ := exact_tail_Y r hr J C miss
  let M := fun t => mid r J C (t+d)
  let Y := fun t => far r J C (t+d)
  obtain ⟨A,ha⟩ := count_same (pair r J C d) (fun t => M t+Y t+far r J C t) K (by
    intro i hi
    unfold pair
    have e : src r J C (i+d)=M i+Y i := hk (i+d) (by omega)
    rw [e])
  obtain ⟨_,B,hb⟩ := move_eventual M (mid r 0 0) (fun i => mid_le _ _ _ _)
    (mid_le _ _ _) C (d+J) H (by
      intro i hi
      dsimp [M]
      rw [show i+C+d=i+d+C by omega,← Nat.add_assoc]
      exact (h (i+d) (by omega)).2.1)
  obtain ⟨_,D,hd⟩ := move_eventual Y (far r 0 0) (fun i => far_le _ _ _ _)
    (far_le _ _ _) (2*C) (d+2*J) H (by
      intro i hi
      dsimp [Y]
      rw [show i+2*C+d=i+d+2*C by omega,← Nat.add_assoc]
      exact (h (i+d) (by omega)).2.2)
  obtain ⟨_,E,he⟩ := move_eventual _ _ (far_le r J C) (far_le r 0 0) (2*C) (2*J) H
    (fun i hi => (h i hi).2.2)
  refine ⟨A+B+D+E,fun n => ?_⟩
  have t := ha n
  rw [count_add (fun i => M i+Y i) (far r J C),count_add M Y,abs_le] at t
  have b := abs_le.mp (hb n).1
  have y := abs_le.mp (hd n).1
  have e := abs_le.mp (he n).1
  rw [← at_center hr,abs_le]
  constructor <;> linarith

lemma period_sum (f : ℕ → ℕ) (H d : ℕ)
    (p : ∀ t ≥ H, ∀ k, f (t+k*d)=f t) (k : ℕ) :
    count f (H+k*d) = count f H + (k:ℤ)*(count f (H+d)-count f H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (∑ i ∈ range d, (f (H+k*d+i):ℤ))=∑ i ∈ range d, (f (H+i):ℤ) := by
      apply sum_congr rfl
      intro i _
      rw [show H+k*d+i=H+i+k*d by omega,p (H+i) (by omega)]
    rw [Nat.succ_mul,← Nat.add_assoc]
    unfold count at *
    rw [sum_range_add _ (H+k*d),e,ih,sum_range_add _ H d]
    push_cast
    linarith

lemma period_exact (f : ℕ → ℕ) (H d : ℕ) (hd : 0<d)
    (p : ∀ t ≥ H, ∀ k, f (t+k*d)=f t)
    (approx : ∀ δ : ℝ, 0<δ → ∃ D : ℝ, ∀ n : ℕ, |(count f n:ℝ)-n| ≤ δ*n+D) :
    count f (H+d)-count f H = d := by
  let δ : ℝ := 1/(2*d)
  have hδ : 0<δ := by dsimp [δ];positivity
  have h₀ : δ*(2*d)=1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,b⟩ := approx δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(δ*H+D+|(count f H:ℝ)-H|))
  have e := abs_le.mp (b (H+k*d))
  rw [period_sum f H d p k] at e
  push_cast at e
  have hz := congrArg (fun y : ℝ => y*k) h₀
  have h₁ := abs_le.mp (le_refl |(count f H:ℝ)-H|)
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have h' : (count f (H+d):ℝ)-count f H+1 ≤ d := by
      exact_mod_cast (by omega : count f (H+d)-count f H+1 ≤ (d:ℤ))
    linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) k)]
  have h' : (d:ℝ)+1 ≤ (count f (H+d):ℝ)-count f H := by
    exact_mod_cast (by omega : (d:ℤ)+1 ≤ count f (H+d)-count f H)
  linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) k)]

theorem balanced_period (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d)
    (miss : ∀ x, r x+C ≠ x+J)
    (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H, (∀ t ≥ H, ∀ k, pair r J C d (t+k*d)=pair r J C d t) ∧
      (∀ x ≥ H, src r J C x=mid r J C x+far r J C x) ∧
      ∀ x ≥ H, count (pair r J C d) (x+d)-count (pair r J C d) x=d := by
  obtain ⟨A,ha⟩ := exact_tail_Y r hr J C miss
  obtain ⟨B,hb⟩ := shifted_tail_Y r hr J C d other
  have per (t : ℕ) (ht : t ≥ A+B) (k : ℕ) : pair r J C d (t+k*d)=pair r J C d t := by
    unfold pair
    rw [show t+k*d+d=t+d+k*d by omega]
    exact difference_Y (src r J C) (mid r J C) (far r J C) (A+B) d
      (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) t k ht
  refine ⟨A+B,per,fun x hx => ha x (by omega),fun x hx => ?_⟩
  apply period_exact _ x d hd (fun t ht => per t (by omega))
  intro δ he
  obtain ⟨K,hk⟩ := upper_missing r hr J C miss
  obtain ⟨D,u⟩ := small_tilt r hr K hk δ he
  obtain ⟨R,z⟩ := pair_count hr J C d miss
  refine ⟨R+D,fun n => ?_⟩
  have hz : |(count (pair r J C d) n:ℝ)-((tilt r n:ℝ)+n)| ≤ (R:ℝ) := by exact_mod_cast z n
  have h := abs_le.mp (u n)
  rw [abs_le] at hz ⊢
  constructor <;> linarith

end Sec_PeriodMean

section Sec_Transport

private def tally (f : ℕ → ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, (f i:ℤ)*w i

lemma small_strip (S : Finset ℕ) (g : ℕ → ℕ) (inj : Set.InjOn g ↑S)
    (h : ℕ) (u : ℕ → ℤ) (b : ∀ i ∈ S, u i ≤ h-(g i:ℤ)) :
    2*(∑ i ∈ S, u i) ≤ (h:ℤ)*h+h := by
  have e := weight_cap_Y (S.image g) h
  rw [sum_image inj] at e
  have ee : 2*(∑ i ∈ S, ((h-g i:ℕ):ℤ)) ≤ (h:ℤ)*h+h := by exact_mod_cast e
  apply le_trans _ ee
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hi
  have := b i hi
  omega

lemma shift_cost (S F : Finset ℕ) (a h : ℕ) (w : ℕ → ℤ) (hw : ∀ i, |w i| ≤ (h:ℤ))
    (lo : ∀ x ∈ F, x<a) (hi : ∀ x ∈ S, x<a → x ∈ F) :
    (∑ x ∈ S, ((a:ℤ)-x+w x)) ≤ (∑ x ∈ F, ((a:ℤ)-x+w x)) + (h:ℤ)*h+h := by
  let u (x : ℕ) := (a:ℤ)-x+w x
  have hh (x : ℕ) (hx : x ∈ S \ F) : a≤x :=
    le_of_not_gt (fun v => (mem_sdiff.mp hx).2 (hi x (mem_sdiff.mp hx).1 v))
  have left := small_strip (S \ F) (fun i => i-a)
    (by intro x hx y hy e;have := hh x hx;have := hh y hy;dsimp at e;omega) h u
    (by intro i e;have := hh i e;have := abs_le.mp (hw i);dsimp [u];omega)
  have ll (x : ℕ) (hx : x ∈ F \ S) : x<a := lo x (mem_sdiff.mp hx).1
  have right := small_strip (F \ S) (fun i => a-i)
    (by intro x hx y hy e;have := ll x hx;have := ll y hy;dsimp at e;omega) h (fun i => -u i)
    (by intro i e;have := ll i e;have := abs_le.mp (hw i);dsimp [u];omega)
  rw [sum_neg_distrib] at right
  have e := sum_sdiff (f:=u) (show S ∩ F ⊆ S from inter_subset_left)
  have v := sum_sdiff (f:=u) (show S ∩ F ⊆ F from inter_subset_right)
  rw [show S \ (S ∩ F)=S \ F by ext i;simp] at e
  rw [show F \ (S ∩ F)=F \ S by ext i;simp] at v
  change (∑ x ∈ S, u x) ≤ (∑ x ∈ F, u x) + (h:ℤ)*h+h
  omega

lemma on_support (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (w : ℕ → ℤ) (n : ℕ) :
    cone f n + tally f w n =
      ∑ i ∈ (range n).filter (fun i => f i=1), ((n:ℤ)-i+w i) := by
  rw [cone,tally,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (mem_range.mp hi).le]
  rcases show f i=0 ∨ f i=1 by have := hf i;omega with e|e <;> simp [e]

lemma transport (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (x D : ℕ → ℕ) (ix : Function.Injective x) (iD : Set.InjOn D {i | g i=1})
    (rel : ∀ i, g i=1 → f (x i)=1 ∧ x i+2*D i=i)
    (a d h : ℕ) (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ (h:ℤ))
    (same : ∀ i, g i=1 → w i=w (x i)) :
    cone g (a+2*d)+tally g w (a+2*d) ≤
      cone f a+tally f w a + (d:ℤ)*d+d + (h:ℤ)*h+h := by
  let S := (range (a+2*d)).filter (fun i => g i=1)
  let F := (range a).filter (fun i => f i=1)
  have mem (i : ℕ) (hi : i ∈ S) : g i=1 := (mem_filter.mp hi).2
  have p := shift_cost (S.image x) F a h w bw (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
    (by
      intro y hy l
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_range.mpr l,(rel i (mem i hi)).1⟩)
  rw [sum_image ix.injOn] at p
  have q := small_strip S D (iD.mono (fun i hi => mem i hi)) d
    (fun i => (d:ℤ)-D i) (fun _ _ => le_rfl)
  have eq : (∑ i ∈ S, (((a+2*d:ℕ):ℤ)-i+w i)) =
      (∑ i ∈ S, ((a:ℤ)-x i+w (x i))) + 2*(∑ i ∈ S, ((d:ℤ)-D i)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := (rel i (mem i hi)).2
    rw [same i (mem i hi)]
    omega
  rw [on_support _ hg,on_support _ hf,eq]
  dsimp only [F] at p
  omega

end Sec_Transport

section Sec_Exchange

private def comp (f : ℕ → ℕ) (i : ℕ) := 1-f i

lemma full_cone (n : ℕ) : 2*cone (fun _ => 1) n=(n:ℤ)*n+n := by
  simp only [cone,Nat.cast_one,one_mul]
  exact_mod_cast weight_full_Y n

lemma comp_cone (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n : ℕ) :
    2*cone (comp f) n=(n:ℤ)*n+n-2*cone f n := by
  have e : cone (comp f) n = cone (fun _ => 1) n - cone f n := by
    rw [cone,cone,cone,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [comp,Nat.cast_sub (hf i),sub_mul]
  rw [e,mul_sub,full_cone]

lemma comp_tally (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (w : ℕ → ℤ) (n : ℕ) :
    tally (comp f) (fun i => -w i) n=tally f w n-tally (fun _ => 1) w n := by
  rw [tally,tally,tally,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [comp,Nat.cast_sub (hf i)]
  ring

private noncomputable def gap (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  2*(cone (src r 0 0) n-cone (far r 0 0) n)

private noncomputable def bias (r : ℕ → ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  tally (src r 0 0) w n + tally (far r 0 0) w n - tally (fun _ => 1) w n

variable {v : ℕ} {r : ℕ → ℕ}

theorem exchange (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n c d h : ℕ) (e : n=c+2*d) (w : ℕ → ℤ)
    (bw : ∀ i, |w i| ≤ (h:ℤ)) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j) :
    (n:ℤ)*n+n-((c:ℤ)*c+c)+2*(bias r w n-bias r w c) ≤
      gap r n+gap r c+4*((d:ℤ)*d+d+(h:ℤ)*h+h) := by
  let y (i : ℕ) := 2*r i-i
  have rel (i : ℕ) : y i+i=2*r i := by have := (hr i).1;dsimp [y];omega
  have yi : Function.Injective y := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have far_y (i : ℕ) : far r 0 0 (y i)=src r 0 0 i := by
    simp only [far,src,add_zero,mul_zero]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j,hj,h⟩
      have := rel j
      have eq := yi (show y j=y i by omega)
      exact eq ▸ hj
    exact fun hi => ⟨i,hi,(rel i).symm⟩
  choose x hx using opposite_rows r hr
  change ∀ i, y (x i)=i at hx
  have xi : Function.Injective x := Function.LeftInverse.injective hx
  let L (i : ℕ) := r (x i) - x i
  let R (i : ℕ) := i-r i
  have left (i : ℕ) (hi : far r 0 0 i=1) : src r 0 0 (x i)=1 ∧ x i+2*L i=i := by
    have b := far_y (x i)
    rw [hx i,hi] at b
    refine ⟨b.symm,?_⟩
    have u := rel (x i)
    rw [hx i] at u
    dsimp [L]
    simp only [src,add_zero] at b
    split at b <;> omega
  have li : Set.InjOn L {i | far r 0 0 i=1} := by
    intro i hi j hj he
    have e₁ := (left i hi).2
    have e₂ := (left j hj).2
    have h₁ := rel (x i)
    have h₂ := rel (x j)
    rw [hx i] at h₁
    rw [hx j] at h₂
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  have right (i : ℕ) (hi : comp (src r 0 0) i=1) :
      comp (far r 0 0) (y i)=1 ∧ y i+2*R i=i := by
    refine ⟨by rwa [comp,far_y],?_⟩
    have := rel i
    dsimp [R]
    simp only [comp,src,add_zero] at hi
    split at hi <;> omega
  have ri : Set.InjOn R {i | comp (src r 0 0) i=1} := by
    intro i hi j hj he
    have := (right i hi).2
    have := (right j hj).2
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have b := transport _ _ (src_le r 0 0) (far_le r 0 0) x L xi li left c d h w bw
    (fun i hi => phase _ _ (by have := (left i hi).2;omega))
  have k := transport _ _ (fun i => show comp (far r 0 0) i ≤ 1 by unfold comp;omega)
    (fun i => show comp (src r 0 0) i ≤ 1 by unfold comp;omega) y R yi ri right c d h
    (fun i => -w i) (by intro i;rw [abs_neg];exact bw i)
    (fun i hi => congrArg Neg.neg (phase _ _ (by have := (right i hi).2;omega)))
  rw [← e] at b k
  rw [comp_tally _ (src_le r 0 0),comp_tally _ (far_le r 0 0)] at k
  unfold bias gap
  linarith only [b,k,comp_cone _ (src_le r 0 0) n,comp_cone _ (far_le r 0 0) c]

end Sec_Exchange

section Sec_GapControl

variable {v : ℕ} {r : ℕ → ℕ}

lemma middle_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (p c : ℕ) :
    2*cone (mid r 0 0) (p+c) ≤ 2*cone (src r 0 0) p+(c:ℤ)*c := by
  let U (i : ℕ) := i < r i
  let S (n : ℕ) := (range n).filter U
  let D (i : ℕ) := r i-i
  let f (i : ℕ) := i+D i
  have eq (i : ℕ) (hi : U i) : f i=r i := by dsimp [f,D,U] at *;omega
  have mem (n i : ℕ) (hi : i ∈ S n) : U i := (mem_filter.mp hi).2
  have fi : Set.InjOn f {i | U i} := by
    intro i hi j hj e
    rw [eq i hi,eq j hj] at e
    exact row_inj_Y r hr e
  have b := weight_image_Y U f (fun i => Nat.le_add_right _ _) fi (p+c)
  have u := left_weight_Y S (by intro n i;simp [S]) ∅ (notMem_empty _) D
    (by
      intro n i h
      have e : i < r i := mem n i h
      exact ⟨by dsimp [D];omega,notMem_empty _⟩)
    (by
      intro n i hi j hj e
      have : i < r i := mem n i hi
      have : j < r j := mem n j hj
      exact projection_inj_Y r hr i j (Or.inl (by dsimp [D] at e;omega))) p c 1
  simp only [one_mul,card_empty,zero_mul,sum_empty,mul_zero,add_zero] at u
  have el (j : ℕ) : (∃ i, U i ∧ f i=j) ↔ ∃ i, i < r i ∧ r i=j := by
    constructor <;> rintro ⟨i,hi,e⟩
    · exact ⟨i,hi,(eq i hi).symm.trans e⟩
    exact ⟨i,hi,(eq i hi).trans e⟩
  have eb : 2*(∑ i ∈ range (p+c), (if ∃ j, j < r j ∧ r j=i then p+c-i else 0)) ≤
      2*(∑ i ∈ range p, (if i < r i then p-i else 0)) + c*c := by
    simp only [el] at b
    dsimp only [f] at b
    dsimp only [S,U] at u
    dsimp only [U] at b
    rw [← sum_filter (p:=fun i => i < r i)]
    apply (Nat.mul_le_mul_left 2 b).trans
    apply (Nat.le_add_right _ c).trans
    convert u using 1 <;> congr 6
  unfold cone
  simp only [mid,src,add_zero,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
  exact_mod_cast eb

lemma integrated (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (ε B : ℝ) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) (n : ℕ) :
    2*(cone (mid r 0 0) n:ℝ)+4*(cone (far r 0 0) n:ℝ) ≤
      (1+ε)*n^2+(1+ε+2*B)*n := by
  induction n with
  | zero => simp [cone]
  | succ n ih =>
    rw [cone_succ,cone_succ]
    have e := congrArg (fun x : ℤ => (x:ℝ)) (at_center hr (n+1))
    have b := h (n+1)
    push_cast at e b ⊢
    linarith only [e,b,ih]

lemma half_step (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B)
    (n p c : ℕ) (e : n=p+c) :
    2*(gap r n:ℝ) ≤ (gap r p:ℝ)+(1+ε)*p^2+2*(c:ℝ)^2+
      (1+ε+2*B+2*K)*p+4*(K:ℝ)*n := by
  have c₁ (m : ℕ) : (cone (src r 0 0) m:ℝ)-cone (mid r 0 0) m-cone (far r 0 0) m ≤
      (K:ℝ)*m := by
    have a := upper m
    rw [cone_identity hr] at a
    exact_mod_cast a
  have c₂ : 2*(cone (mid r 0 0) n:ℝ) ≤ 2*(cone (src r 0 0) p:ℝ)+(c:ℝ)*c := by
    rw [e]
    exact_mod_cast middle_bound hr p c
  unfold gap
  push_cast
  linarith only [c₁ n,c₁ p,c₂,integrated hr ε B h p]

end Sec_GapControl

section Sec_Sharp

variable {v : ℕ} {r : ℕ → ℕ}

lemma sharp (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (he : 0≤ε) (hb : 0≤B) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ,
      (gap r n:ℝ) ≤ (Real.sqrt 2-1+ε)*n^2+A*n := by
  let A : ℝ := 1+ε+2*B+6*K+32
  have ha : 0≤A := by dsimp [A]; positivity
  refine ⟨A,ha,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simp [gap,hz,cone]
    obtain ⟨c,d,e,lo,hi,hd,_⟩ := rounding_Y n
    have h₁ := half_step hr K upper ε B h n (2*d) c (by omega)
    have h₂ := ih (2*d) (by omega)
    have h₃ := (sqrt_split c d lo hi).1
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 2*(d:ℝ) ≤ n := by exact_mod_cast (show 2*d ≤ n by omega)
    have h₄ := mul_le_mul_of_nonneg_left hp ha
    have h₅ := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 1+ε+2*B+2*K by positivity)
    have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) he
    have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
    rw [en] at h₃
    push_cast at h₁ h₂
    dsimp only [A] at *
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hn]

lemma square_round (c d : ℝ) (lo : 0 ≤ c-Real.sqrt 2*d) (hi : c-Real.sqrt 2*d ≤ 4) :
    (Real.sqrt 2-1)*((c+2*d)^2+c^2)+4*d^2-((c+2*d)^2-c^2) ≤ 16 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have ht : s<3/2 := sqrt_bounds_Q.2
  change 0≤c-s*d at lo
  change c-s*d≤4 at hi
  have h : (2*s-2)*(c-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (c-s*d)]
  change (s-1)*((c+2*d)^2+c^2)+4*d^2-((c+2*d)^2-c^2) ≤ 16
  linear_combination h + (4*c*d-(2*s-2)*d^2)*hs

lemma scale (r : ℕ → ℕ) (w : ℕ → ℤ) (k : ℤ) (n : ℕ) :
    bias r (fun i => k*w i) n = k*bias r w n := by
  have hh (f : ℕ → ℕ) : tally f (fun i => k*w i) n=k*tally f w n := by
    rw [tally,tally,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [bias,hh,mul_add,mul_sub]

lemma optimize (z : ℤ) (R : ℝ)
    (b : ∀ k : ℤ, ∀ h : ℕ, |k| ≤ h → 2*(k:ℝ)*z ≤ R+4*(h:ℝ)*h+4*h) :
    (z:ℝ)^2 ≤ 16*R+50 := by
  let h := z.natAbs/4
  have e : 2*(h:ℝ)*|(z:ℝ)| ≤ R+4*(h:ℝ)*h+4*h := by
    rcases le_total 0 z with p|p
    · rw [abs_of_nonneg (by exact_mod_cast p)]
      simpa using b h h (by rw [abs_of_nonneg (Int.natCast_nonneg h)])
    rw [abs_of_nonpos (by exact_mod_cast p)]
    have hh := b (-(h:ℤ)) h (by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg h)])
    push_cast at hh
    linarith
  have lo : 4*(h:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show 4*(h:ℤ) ≤ |z| by rw [← Int.natCast_natAbs];dsimp [h];omega)
  have hi : |(z:ℝ)| ≤ 4*(h:ℝ)+3 := by exact_mod_cast (show |z| ≤ 4*(h:ℤ)+3 by rw [← Int.natCast_natAbs];dsimp [h];omega)
  have a : 2*(h:ℝ)^2 ≤ R+2 := by
    nlinarith [sq_nonneg ((h:ℝ)-1),mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) h)]
  have y := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at y
  nlinarith only [y,a,sq_nonneg (4*(h:ℝ)-3)]

end Sec_Sharp

section Sec_ParityBias

variable {v : ℕ} {r : ℕ → ℕ}

lemma jump (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (ε A : ℝ) (he : 0≤ε) (ha : 0≤A)
    (bound : ∀ n : ℕ, (gap r n:ℝ) ≤ (Real.sqrt 2-1+ε)*n^2+A*n)
    (n : ℕ) (hn : 8 ≤ n) :
    ∃ c : ℕ, 4*c ≤ 3*n ∧ ((bias r w n:ℝ)-bias r w c)^2 ≤
      32*ε*n^2+(32*A+400)*n := by
  obtain ⟨c,d,e,lo,hi,hd,hc⟩ := rounding_Y n
  have h₁ := square_round c d lo hi
  have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
  rw [en] at h₁
  have h₂ : (c:ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  have h₃ : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) he
  let R := 16+2*ε*n^2+(2*A+4)*n
  have h₅ : (((bias r w n-bias r w c:ℤ):ℝ))^2 ≤ 16*R+50 := by
    apply optimize
    intro k h hk
    have sb (i : ℕ) : |k*w i| ≤ (h:ℤ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bw i)).trans hk
    have b := exchange hr n c d h e (fun i => k*w i) sb
      (fun i j u => by rw [phase i j u])
    rw [scale,scale] at b
    have u : (n:ℝ)*n+n-((c:ℝ)*c+c)+2*(k*bias r w n-k*bias r w c:ℝ) ≤
        (gap r n:ℝ)+gap r c+4*((d:ℝ)*d+d+(h:ℝ)*h+h) := by exact_mod_cast b
    push_cast
    dsimp only [R]
    linarith only [bound n,bound c,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₂ ha,u]
  refine ⟨c,by omega,?_⟩
  push_cast at h₅
  dsimp only [R] at h₅
  have n₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [h₅,n₀]

lemma contract (z : ℕ → ℝ) (hz : z 0=0) (ε K : ℝ) (he : 0≤ε) (hk : 0≤K)
    (h : ∀ n : ℕ, 8 ≤ n → ∃ c : ℕ, 4*c ≤ 3*n ∧
      (z n-z c)^2 ≤ 32*ε*n^2+K*n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, (z n)^2 ≤ 2048*ε*n^2+B*n := by
  let B := 64*K+∑ i ∈ range 8, (z i)^2
  have hb : 64*K ≤ B := le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg (z i)))
  have hb' : 0≤B := by linarith
  refine ⟨B,hb',fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · by_cases heq : n=0
      · simp [heq,hz]
      have small : (z n)^2 ≤ B :=
        (single_le_sum (f:=fun i => (z i)^2) (fun i _ => sq_nonneg _) (mem_range.mpr hn)).trans
          (le_add_of_nonneg_left (by positivity))
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact small.trans ((le_mul_of_one_le_right hb' h₁).trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨c,hc,b⟩ := h n (by omega)
    have p : 4*(c:ℝ) ≤ 3*n := by exact_mod_cast hc
    have q := pow_le_pow_left₀ (by positivity) p 2
    have u := Nat.cast_nonneg (α:=ℝ) n
    linarith only [ih c (by omega),b,sq_nonneg (8*z n-9*z c),
      mul_le_mul_of_nonneg_left q he,mul_le_mul_of_nonneg_left p hb',
      mul_le_mul_of_nonneg_right hb u,mul_nonneg he (sq_nonneg (n:ℝ)),mul_nonneg hk u]

theorem bias_control (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (he : 0≤ε) (hb : 0≤B) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, (bias r w n:ℝ)^2 ≤ 2048*ε*n^2+A*n := by
  obtain ⟨A,ha,b⟩ := sharp hr K upper ε B he hb h
  exact contract (fun n => (bias r w n:ℝ)) (by simp [bias,tally]) ε (32*A+400)
    he (by positivity) (jump hr w bw phase ε A he ha b)

end Sec_ParityBias

section Sec_BiasLimits

variable {v : ℕ} {r : ℕ → ℕ}

/-- Under a single omission, inputs and opposite labels from the
strictly negative columns have combined density one within each parity.
The result only requires a linear upper bound on the fixed-cut flux. -/
theorem bias_sublinear (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (δ : ℝ) (hd : 0<δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(bias r w n:ℝ)| ≤ δ*n+D := by
  let ε := δ^2/2048
  have he : 0<ε := by dsimp [ε];positivity
  obtain ⟨B,hb⟩ := small_tilt r hr K upper ε he
  obtain ⟨A,ha,h⟩ := bias_control hr w bw phase K upper ε |B| he.le (abs_nonneg _) (fun n =>
    (le_abs_self _).trans ((hb n).trans (add_le_add le_rfl (le_abs_self B))))
  refine ⟨A/δ,fun n => ?_⟩
  have e : δ*(A/δ)=A := mul_div_cancel₀ _ hd.ne'
  have b := h n
  dsimp only [ε] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [b,mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (A/δ),
    congrArg (fun x : ℝ => x*n) e]

/-- Under two omissions the combined discrepancy in either parity has
square bounded by a constant times the cutoff, even for small cutoffs. -/
theorem bias_square (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (c d : ℤ) (ne : c≠d)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v)
    (md : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, (bias r w n:ℝ)^2 ≤ A*n := by
  obtain ⟨_,_,K,h⟩ := two_lines hr c d ne mc md
  have hk : (0:ℝ) ≤ K := by exact_mod_cast (abs_nonneg _).trans (h 0).1
  have miss (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact mc (occurs_at_Y r hr c i (by omega))
  obtain ⟨L,hl⟩ := upper_missing r hr _ _ miss
  have b (n : ℕ) : (tilt r n:ℝ) ≤ 0*n+K := by
    rw [zero_mul,zero_add]
    exact_mod_cast (le_abs_self _).trans (h n).1
  simpa using bias_control hr w bw phase L hl 0 K le_rfl hk b

end Sec_BiasLimits

section Sec_ParityPeriod

private def selectPhase (p : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i%2=p then f i else 0

private def retainPhase (p : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i%2=p then f i else 1

private def testPhase (p i : ℕ) : ℤ := if i%2=p then 1 else 0

lemma select_le (p : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i≤1) (i : ℕ) :
    selectPhase p f i≤1 := by unfold selectPhase;split;exact hf i;omega

lemma select_tally (p : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    count (selectPhase p f) n=tally f (testPhase p) n := by
  apply sum_congr rfl
  intro i _
  simp [selectPhase,testPhase]

lemma split_phase (p : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    count (retainPhase p (fun i => f i+g i)) n-n=
      count (selectPhase p f) n+count (selectPhase p g) n-tally (fun _ => 1) (testPhase p) n := by
  have h : (n:ℤ)=∑ _i ∈ range n, (1:ℤ) := by simp
  unfold count tally
  rw [h,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold retainPhase selectPhase testPhase
  split_ifs <;> simp

variable {v : ℕ} {r : ℕ → ℕ}

lemma compare_phase (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d p : ℕ) (even : d%2=0) :
    ∃ B : ℤ, ∀ n, |count (retainPhase p (pair r J C d)) n-n-bias r (testPhase p) n| ≤ B := by
  obtain ⟨H,h⟩ := align hr J C
  let f (i : ℕ) := src r J C (i+d)
  obtain ⟨_,A,hA⟩ := move_eventual (selectPhase p f) (selectPhase p (src r 0 0))
    (select_le p f (fun i => src_le _ _ _ _)) (select_le _ _ (src_le r 0 0)) 0 d H (by
      intro i hi
      simp only [selectPhase,f,add_zero,(h (i+d) (by omega)).1,show (i+d)%2=i%2 by omega])
  obtain ⟨_,B,hB⟩ := move_eventual _ _ (select_le p _ (far_le r J C))
    (select_le p _ (far_le r 0 0)) (2*C) (2*J) H (by
      intro i hi
      simp only [selectPhase,(h i hi).2.2,show (i+2*C)%2=(i+2*J)%2 by omega])
  refine ⟨A+B,fun n => ?_⟩
  have a := (hA n).1
  have b := (hB n).1
  rw [select_tally p (src r 0 0)] at a
  rw [select_tally p (far r 0 0)] at b
  change |count (retainPhase p (fun i => f i+far r J C i)) n-n-bias r (testPhase p) n| ≤ A+B
  rw [split_phase p f (far r J C)]
  unfold bias
  rw [abs_le] at a b ⊢
  omega

theorem phase_period (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d) (even : d%2=0)
    (miss : ∀ x, r x+C ≠ x+J) (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H, (∀ t ≥ H, ∀ k, pair r J C d (t+k*d)=pair r J C d t) ∧
      (∀ x ≥ H, src r J C x=mid r J C x+far r J C x) ∧
      ∀ p x : ℕ, H≤x → count (retainPhase p (pair r J C d)) (x+d)-
        count (retainPhase p (pair r J C d)) x=d := by
  obtain ⟨H,per,cover,_⟩ := balanced_period hr J C d hd miss other
  refine ⟨H,per,cover,fun p x hx => ?_⟩
  apply period_exact _ x d hd
  · intro t ht k
    have e : (t+k*d)%2=t%2 := by simp [Nat.add_mod,Nat.mul_mod,even]
    simp only [retainPhase,e,per t (by omega) k]
  intro δ hδ
  obtain ⟨K,hK⟩ := upper_missing r hr J C miss
  obtain ⟨D,hD⟩ := bias_sublinear hr (testPhase p)
    (by intro i;unfold testPhase;split <;> simp)
    (fun i j e => by simp only [testPhase,e]) K hK δ hδ
  obtain ⟨B,hB⟩ := compare_phase hr J C d p even
  refine ⟨D+B,fun n => ?_⟩
  have b : |(count (retainPhase p (pair r J C d)) n:ℝ)-n-(bias r (testPhase p) n:ℝ)| ≤ B := by
    exact_mod_cast hB n
  have u := abs_le.mp (hD n)
  rw [abs_le] at b ⊢
  constructor <;> linarith

end Sec_ParityPeriod

section Sec_TwoOmissions
private lemma proj_control (P Q R : ℕ → ℕ) (J K : ℕ)
    (h0 : P 0 = 0)
    (center : ∀ p a, Q (p + a) ≤ P p + a * a)
    (far : ∀ a d, R (a + 2 * d) ≤ P a + 2 * d * d)
    (right : ∀ a d, (a + 2 * d) * (a + 2 * d) + R a ≤
      P (a + 2 * d) + (a + J) * (a + J) + 2 * d * d + J)
    (gap : ∀ n, P n ≤ Q n + R n + K * n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
      |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) := by
  let s := Real.sqrt 2
  let G (n : ℕ) := (P n : ℝ) - s / 2 * n^2
  let M (n : ℕ) := (Q n : ℝ) - (s - 1) * n^2
  let Y (n : ℕ) := (R n : ℝ) - (1 - s / 2) * n^2
  let A : ℝ := K + (J : ℝ)^2 + 2 * J + 30
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hG (n : ℕ) : G n ≤ M n + Y n + A * n := by
    have h : (P n : ℝ) ≤ Q n + (R n : ℝ) + K * n := by exact_mod_cast gap n
    have hj : (0 : ℝ) ≤ ((J : ℝ)^2 + 2 * J + 30) * n := by positivity
    dsimp [G, M, Y, A]; linarith
  have hsplit (n : ℕ) : ∃ a p : ℕ, n = a + p ∧ p ≤ 2 * a ∧ a ≤ p + 4 ∧
      M n ≤ G p + A * (n + 1) ∧ Y n ≤ G a + A * (n + 1) ∧ Y a ≤ G n + A * (n + 1) := by
    obtain ⟨a, d, hn, hl, hu, h₁, h₂⟩ := rounding_Y n
    refine ⟨a, 2 * d, hn, by omega, h₂, ?_⟩
    have hq : (Q (2 * d + a) : ℝ) ≤ P (2 * d) + (a : ℝ) * a := by exact_mod_cast center (2 * d) a
    have hr : (R (a + 2 * d) : ℝ) ≤ P a + 2 * (d : ℝ) * d := by exact_mod_cast far a d
    have hy : ((a : ℝ) + 2 * d) * ((a : ℝ) + 2 * d) + R a ≤
        (P (a + 2 * d) : ℝ) + ((a : ℝ) + J) * ((a : ℝ) + J) + 2 * d * d + J := by
      exact_mod_cast right a d
    rw [Nat.add_comm (2 * d)] at hq
    subst n
    obtain ⟨u, v⟩ := sqrt_split a d hl hu
    have h1a : (1 : ℝ) ≤ (a : ℝ) + 2 * d + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
    have hk : (0 : ℝ) ≤ K * ((a : ℝ) + 2 * d + 1) := by positivity
    have hjj : (J : ℝ)^2 + 2 * J * a + J ≤ ((J : ℝ)^2 + 2 * J) * ((a : ℝ) + 2 * d + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d,
        Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
    have h30 : (16 : ℝ) ≤ 30 * ((a : ℝ) + 2 * d + 1) := by linarith
    dsimp [G, M, Y, A, s]
    push_cast
    have hnn : (0 : ℝ) ≤ ((J : ℝ)^2 + 2 * J) * ((a : ℝ) + 2 * d + 1) := by positivity
    constructor
    · nlinarith only [hq, u, h1a, hk, hnn, h30]
    constructor
    · nlinarith only [hr, v, h1a, hk, hnn, h30]
    · nlinarith only [hy, u, v, h1a, hk, hjj, h30,
        Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
  have splitG (n : ℕ) (hn : 24 ≤ n) :
      ∃ i j : ℕ, i + j ≤ n ∧ 3 * i ≤ 2 * n ∧ 3 * j ≤ 2 * n ∧
      |G n| ≤ |G i| + |G j| + 5 * A * n := by
    obtain ⟨a, p, h₁, h₂, h₃, m, y, z⟩ := hsplit n
    obtain ⟨b, q, h₄, h₅, h₆, m', _, _⟩ := hsplit a
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h8 : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
    rcases le_total 0 (G n) with hp | hp
    · refine ⟨a, p, by omega, by omega, by omega, ?_⟩
      rw [abs_of_nonneg hp]
      linarith [hG n, le_abs_self (G a), le_abs_self (G p), mul_le_mul_of_nonneg_left h7 ha]
    refine ⟨a, q, by omega, by omega, by omega, ?_⟩
    rw [abs_of_nonpos hp]
    linarith [hG a, neg_le_abs (G a), le_abs_self (G q), mul_le_mul_of_nonneg_left h7 ha,
      mul_le_mul_of_nonneg_left h8 ha]
  obtain ⟨B, hb, bd⟩ := split_bound G (5 * A) (by positivity) splitG (by simp [G, h0]) (ε / 3) (by positivity)
  refine ⟨3 * B + 5 * A, by positivity, fun n => ?_⟩
  have mono (i : ℕ) (hi : i ≤ n) : |G i| ≤ ε / 3 * n^2 + B * n := by
    apply (bd i).trans; gcongr
  have hPn : |G n| ≤ ε * n^2 + (3 * B + 5 * A) * (n + 1) := by
    have := bd n
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hPn, ?_⟩
  have eq : (Q n : ℝ) + 2 * R n - (n : ℝ)^2 = M n + 2 * Y n := by dsimp [M, Y]; ring
  rw [eq]
  obtain ⟨a, p, h₁, _, _, m, y, _⟩ := hsplit n
  have hp := abs_le.mp (mono p (by omega))
  have hj := abs_le.mp (mono a (by omega))
  have hh := abs_le.mp (bd n)
  rw [abs_le]
  constructor <;> linarith [hG n, mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]

lemma double_sum_eq_hinge (f : ℕ → ℕ) (n : ℕ) :
    (∑ m ∈ range (n + 1), ∑ x ∈ range m, f x) = ∑ x ∈ range n, f x * (n - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun x => f x * (n + 1 - x)),
      sum_range_succ f n, show n + 1 - n = 1 by omega, mul_one, ← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have := mem_range.mp hx
    rw [show n + 1 - x = n - x + 1 by omega, mul_add, mul_one]

private lemma count_succ' (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (f j : ℤ)) = (∑ j ∈ range n, (f j : ℤ)) + f n := by
  simp [sum_range_succ]

/-- Exact tail for a single omitted column yields projection moments and positive slope. -/
lemma single_omission_props {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (J C : ℕ) (miss : ∀ i, r i + C ≠ i + J) :
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    let Q (n : ℕ) := 2 * ∑ x ∈ range n, if M x then n - x else 0
    let R (n : ℕ) := 2 * ∑ x ∈ range n, if Y x then n - x else 0
    ∃ (H : ℕ) (q z : ℤ), 1 ≤ q ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) =
        (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ n ≥ H, (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
        |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro U M Y P Q R
  let f (i : ℕ) := r i + C - (i + J)
  let Uf (n : ℕ) := (range n).filter U
  have hu (n i : ℕ) : i ∈ Uf n ↔ i < n ∧ i ∈ Uf (i + 1) := by simp [Uf]
  have hi (n i : ℕ) (h : i ∈ Uf n) : i + J < r i + C := (mem_filter.mp h).2
  have fi : Set.InjOn f {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have gi : Set.InjOn (fun i => i + f i) {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn (fun i => i + 2 * f i) {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have hQ (n : ℕ) : Q n = 2 * ∑ i ∈ Uf n, (n - (i + f i)) := by
    dsimp [Q, Uf]
    congr 1
    have eqM (x : ℕ) : M x ↔ ∃ i, U i ∧ i + f i = x := by
      dsimp [M, U, f]; constructor <;> rintro ⟨i, h, e⟩ <;> exact ⟨i, h, by omega⟩
    rw [show (∑ x ∈ range n, if M x then n - x else 0) =
      ∑ x ∈ range n, if ∃ i, U i ∧ i + f i = x then n - x else 0 from
      sum_congr rfl (fun x _ => if_congr (eqM x) rfl rfl)]
    refine (image_hinge U (fun i => i + f i) (fun i => by omega) gi n).trans ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  have hR (n : ℕ) : R n = 2 * ∑ i ∈ Uf n, (n - (i + 2 * f i)) := by
    dsimp [R, Uf]
    congr 1
    have eqY (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * f i = x := by
      dsimp [Y, U, f]; constructor <;> rintro ⟨i, h, e⟩ <;> exact ⟨i, h, by omega⟩
    rw [show (∑ x ∈ range n, if Y x then n - x else 0) =
      ∑ x ∈ range n, if ∃ i, U i ∧ i + 2 * f i = x then n - x else 0 from
      sum_congr rfl (fun x _ => if_congr (eqY x) rfl rfl)]
    refine (image_hinge U (fun i => i + 2 * f i) (fun i => by omega) wi n).trans ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  obtain ⟨H, hH⟩ := exact_tail_Y r hr J C miss
  let b (x : ℕ) : ℤ := (if U x then 1 else 0) - (if M x then 1 else 0) - (if Y x then 1 else 0)
  have hb (x : ℕ) (hx : H ≤ x) : b x = 0 := by
    have hh := hH x hx
    dsimp [b, U, M, Y]
    by_cases h1 : x + J < r x + C <;> by_cases h2 : ∃ i, i + J < r i + C ∧ r i + C = x + J <;>
      by_cases h3 : ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i <;>
      simp [h1, h2, h3] at hh ⊢
  obtain ⟨q, z, hz⟩ := affine_tail b H hb
  have hline (n : ℕ) (hn : H ≤ n) : (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z := by
    have hsum := hz n hn
    have hP' : (∑ x ∈ range n, (if U x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ i ∈ Uf n, ((n - i : ℕ) : ℤ) := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
    have hM' : (∑ x ∈ range n, (if M x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ x ∈ range n, ((if M x then n - x else 0 : ℕ) : ℤ) := by
      apply sum_congr rfl; intro x _; split_ifs <;> simp
    have hY' : (∑ x ∈ range n, (if Y x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ x ∈ range n, ((if Y x then n - x else 0 : ℕ) : ℤ) := by
      apply sum_congr rfl; intro x _; split_ifs <;> simp
    simp only [b, sub_mul, sum_sub_distrib, hP', hM', hY'] at hsum
    have hPz : (P n : ℤ) = 2 * ∑ i ∈ Uf n, ((n - i : ℕ) : ℤ) := by dsimp [P, Uf]; push_cast; rfl
    have hQz : (Q n : ℤ) = 2 * ∑ x ∈ range n, ((if M x then n - x else 0 : ℕ) : ℤ) := by
      dsimp [Q]; push_cast; rfl
    have hRz : (R n : ℤ) = 2 * ∑ x ∈ range n, ((if Y x then n - x else 0 : ℕ) : ℤ) := by
      dsimp [R]; push_cast; rfl
    linarith only [hsum, hPz, hQz, hRz]
  have left := left_weight_Y Uf hu ∅ (notMem_empty _) f
    (fun n i h => ⟨by have := hi n i h; dsimp [f]; omega, notMem_empty _⟩)
    (fun n => fi.mono (fun _ h => (mem_filter.mp h).2))
  have hcenter (p a : ℕ) : Q (p + a) + a ≤ P p + a * a := by
    have h := left p a 1; simp at h; rw [hQ]; dsimp [P, Uf] at *; omega
  have hfar (a b' : ℕ) : R (a + 2 * b') + 2 * b' ≤ P a + 2 * b' * b' := by
    have h := left a b' 2; simp at h; rw [hR]; dsimp [P, Uf] at *; omega
  have hright (a b' : ℕ) : (a + 2 * b') * (a + 2 * b') + R a ≤
      P (a + 2 * b') + (a + 2 * J) * (a + 2 * J) + 2 * b' * b' + 2 * J := by
    rw [hR]
    exact right_weight_Y Uf hu (2 * J) f (fun i => 2 * r i - i) (fun i => i + J - (r i + C))
      (fun i j e => by
        have := (hr i).1; have := (hr j).1
        exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega)))
      (fun n i h => by have := hi n i h; dsimp [f]; omega)
      (fun n i h => by
        have hm := miss i; simp [Uf, U] at h; have := (hr i).1; omega)
      (fun n i h j h' e => by
        simp [Uf, U] at h h'
        exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))) a b'
  have hpos : 1 ≤ q := by
    by_contra! hq0
    let K0 := (∑ n ∈ range H, P n) + 2 * z.natAbs
    have hcrowd (n : ℕ) : P n ≤ Q n + R n + 0 * n + K0 := by
      by_cases hn : H ≤ n
      · have := hline n hn
        have : 2 * q * (n : ℤ) ≤ 0 := by nlinarith [Int.natCast_nonneg n]
        omega
      have : P n ≤ ∑ k ∈ range H, P k :=
        single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      omega
    exact moment_Y P Q R (2 * J) 0 K0 (fun n => weight_cap_Y (Uf n) n)
      (fun p a => by have := hcenter p a; omega)
      (fun a b' => by have := hfar a b'; omega)
      hright hcrowd
  let K1 := (∑ n ∈ range H, P n) + 2 * q.natAbs + 2 * z.natAbs
  have hgap (n : ℕ) : P n ≤ Q n + R n + K1 * n := by
    by_cases hn : n = 0
    · subst hn; simp [P]
    by_cases hh : H ≤ n
    · have hl := hline n hh
      have h1 : (1 : ℤ) ≤ n := by omega
      have hqa : q ≤ (q.natAbs : ℤ) := by omega
      have hza : z ≤ (z.natAbs : ℤ) := by omega
      have h2 : 2 * q * (n : ℤ) ≤ 2 * (q.natAbs : ℤ) * n := by
        nlinarith only [hqa, Int.natCast_nonneg n]
      have h3 : 2 * z ≤ 2 * (z.natAbs : ℤ) * n := by
        nlinarith only [hza, h1, Int.natCast_nonneg z.natAbs]
      have h4 : (2 * (q.natAbs : ℤ) + 2 * z.natAbs) ≤ (K1 : ℤ) := by
        have hS : (0 : ℤ) ≤ ((∑ k ∈ range H, P k : ℕ) : ℤ) := Int.natCast_nonneg _
        have hKz : (K1 : ℤ) = ((∑ k ∈ range H, P k : ℕ) : ℤ) + 2 * q.natAbs + 2 * z.natAbs := by
          dsimp [K1]
        linarith only [hS, hKz]
      have h5 : (2 * (q.natAbs : ℤ) + 2 * z.natAbs) * n ≤ (K1 : ℤ) * n :=
        mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg n)
      have h6 : (P n : ℤ) ≤ (Q n : ℤ) + R n + K1 * n := by linarith only [hl, h2, h3, h5]
      exact_mod_cast h6
    have : P n ≤ ∑ k ∈ range H, P k :=
      single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have : K1 ≤ K1 * n := Nat.le_mul_of_pos_right K1 (by omega)
    dsimp [K1] at *; omega
  refine ⟨H, q, z, hpos, hH, hline, fun ε he => ?_⟩
  exact proj_control P Q R (2 * J) K1 (by simp [P])
    (fun p a => by have := hcenter p a; omega)
    (fun a b' => by have := hfar a b'; omega)
    hright hgap ε he

lemma periodic_sum_bound (s : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hper : ∀ x, s (x % d) = s x)
    (n : ℕ) :
    (∑ x ∈ range n, s x) = (n / d) * (∑ q ∈ range d, s q) + ∑ q ∈ range (n % d), s q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
    have e : n = (n - d) + d := by omega
    conv_lhs => rw [e, sum_range_add]
    have hblk : (∑ x ∈ range d, s (n - d + x)) = ∑ q ∈ range d, s q := by
      have bij : ∀ x ∈ range d, s (n - d + x) = s ((n - d + x) % d) := fun x _ => (hper _).symm
      rw [sum_congr rfl bij]
      refine sum_bij (fun x _ => (n - d + x) % d)
        (fun x _ => mem_range.mpr (Nat.mod_lt _ hd)) ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy eq
        have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
        have h1 := Nat.div_add_mod (n - d + x) d
        have h2 := Nat.div_add_mod (n - d + y) d
        have hm1 : (n - d + x) % d = (n - d + y) % d := eq
        have hx_le : x < d := hx'; have hy_le : y < d := hy'
        by_contra hne
        have hq : (n - d + x) / d = (n - d + y) / d := by
          rcases lt_trichotomy ((n - d + x) / d) ((n - d + y) / d) with lt | eqq | lt
          · have : d * ((n - d + x) / d) + d ≤ d * ((n - d + y) / d) := by
              have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt); linarith
            omega
          · exact eqq
          · have : d * ((n - d + y) / d) + d ≤ d * ((n - d + x) / d) := by
              have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt); linarith
            omega
        rw [hq] at h1
        omega
      · intro q hq
        have hq' := mem_range.mp hq
        have hm := Nat.mod_lt (n - d) hd
        refine ⟨(q + d - (n - d) % d) % d, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
          show (n - d) % d + (q + d - (n - d) % d) = q + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq']
    have hdiv : n / d = (n - d) / d + 1 := by
      conv_lhs => rw [e]
      exact Nat.add_div_right _ hd
    have hmod : n % d = (n - d) % d := by
      conv_lhs => rw [e]
      exact Nat.add_mod_right _ d
    rw [hblk, ih (n - d) (by omega), hdiv, hmod, Nat.add_mul, one_mul]
    omega

/-- In the two-omissions case, the residue signature satisfies `∑_{q<d} s q = d`
(i.e. `#{q : s q = 0} = #{q : s q = 2}`), giving bounded complementary discrepancy,
bounded tilt, and an exact positive integer slope. -/
theorem two_omissions_structure {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    ∃ (H K : ℕ) (s : ℕ → ℕ) (q : ℤ),
      0 < d ∧ 1 ≤ q ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ x ≥ H, (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro J C d U M Y P
  have hd : 0 < d := by dsimp [d]; omega
  have miss (x : ℕ) : r x + C ≠ x + J := fun h =>
    mc (occurs_at_Y r hr c x (by dsimp [J, C] at h; omega))
  have other (x : ℕ) : r x + (C + d) ≠ x + J := fun h =>
    me (occurs_at_Y r hr e x (by dsimp [J, C, d] at h; omega))
  let Q (n : ℕ) := 2 * ∑ x ∈ range n, if M x then n - x else 0
  let R (n : ℕ) := 2 * ∑ x ∈ range n, if Y x then n - x else 0
  obtain ⟨H1, q, z, hq, hex1, hline, hproj⟩ := single_omission_props r hr J C miss
  change ∀ x ≥ H1, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0) at hex1
  change ∀ n ≥ H1, (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z at hline
  change ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
    |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) at hproj
  obtain ⟨H2, hsh⟩ := shifted_tail_Y r hr J C d other
  let H := max H1 H2
  let U' (x : ℕ) := if U x then (1 : ℕ) else 0
  let M' (x : ℕ) := if M x then (1 : ℕ) else 0
  let Y' (x : ℕ) := if Y x then (1 : ℕ) else 0
  have h1 (x : ℕ) (hx : H ≤ x) : U' x = M' x + Y' x := hex1 x (le_trans (le_max_left _ _) hx)
  have h2 (x : ℕ) (hx : H ≤ x) : U' (x + 2 * d) = M' (x + d) + Y' x := by
    have := hsh x (le_trans (le_max_right _ _) hx)
    dsimp [U', M', Y', U, M, Y]; convert this using 2
  have hdiff (x k : ℕ) (hx : H ≤ x) :
      U' (x + d + k * d) + Y' (x + k * d) = U' (x + d) + Y' x :=
    difference_Y U' M' Y' H d h1 h2 x k hx
  let s (t : ℕ) : ℕ :=
    let r0 := t % d
    let base := H + (r0 + d - H % d) % d
    U' (base + d) + Y' base
  have hs_le (t : ℕ) : s t ≤ 2 := by dsimp [s, U', Y']; split_ifs <;> omega
  have hs_per (t : ℕ) : s (t % d) = s t := by simp [s]
  have hs_eq (x : ℕ) (hx : H ≤ x) : U' (x + d) + Y' x = s (x % d) := by
    let base := H + (x % d + d - H % d) % d
    have hbase_ge : H ≤ base := Nat.le_add_right _ _
    have hbase_mod : base % d = x % d := by
      have hm1 := Nat.mod_lt H hd; have hm2 := Nat.mod_lt x hd
      dsimp [base]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
        show H % d + (x % d + d - H % d) = x % d + d by omega,
        Nat.add_mod_right, Nat.mod_mod]
    have hbase_le : base ≤ x + d := by
      have := Nat.mod_lt (x % d + d - H % d) hd; dsimp [base]; omega
    rcases le_or_gt base x with h | h
    · have hmd : d ∣ (x - base) := (Nat.modEq_iff_dvd' h).mp hbase_mod
      obtain ⟨k, hk⟩ := hmd
      have hx' : x = base + k * d := by rw [mul_comm]; omega
      have hres := hdiff base k hbase_ge
      rw [show base + d + k * d = x + d by omega, show base + k * d = x by omega] at hres
      rw [hres]
      dsimp only [s, base]
      rw [Nat.mod_mod]
    · have hmd : d ∣ (base - x) := (Nat.modEq_iff_dvd' h.le).mp hbase_mod.symm
      obtain ⟨k, hk⟩ := hmd
      have hk1 : k = 1 := by
        rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | h2
        · simp at hk; omega
        · rfl
        · have hdx : d * k ≤ d := by omega
          have h2d : 2 * d ≤ d * k := by
            calc 2 * d = d * 2 := mul_comm _ _
              _ ≤ d * k := Nat.mul_le_mul_left d h2
          omega
      have hbx : base = x + d := by rw [hk1, mul_one] at hk; omega
      have hd1 := hdiff x 1 hx
      rw [show x + d + 1 * d = base + d by omega, show x + 1 * d = base by omega] at hd1
      rw [← hd1]
      dsimp only [s, base]
      rw [Nat.mod_mod]
  let S := ∑ t ∈ range d, s t
  let Uc (N : ℕ) := ((range N).filter U).card
  let Mc (N : ℕ) := ((range N).filter M).card
  let Yc (N : ℕ) := ((range N).filter Y).card
  have hUc (N : ℕ) : Uc N = ∑ x ∈ range N, U' x := by
    dsimp [Uc, U']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hMc (N : ℕ) : Mc N = ∑ x ∈ range N, M' x := by
    dsimp [Mc, M']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hYc (N : ℕ) : Yc N = ∑ x ∈ range N, Y' x := by
    dsimp [Yc, Y']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hlin_sum (N : ℕ) :
      |(d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N| ≤ (d : ℤ) * (3 * H + 8 * d) := by
    have hs_le' : S ≤ 2 * d := by
      calc S ≤ ∑ _t ∈ range d, 2 := sum_le_sum (fun t _ => hs_le t)
        _ = 2 * d := by simp [mul_comm]
    by_cases hN : N ≤ H + d
    · have hu : Uc N ≤ N := (card_filter_le _ _).trans_eq (card_range N)
      have hy : Yc N ≤ N := (card_filter_le _ _).trans_eq (card_range N)
      rw [abs_le]
      constructor <;> nlinarith [Int.natCast_nonneg d, Int.natCast_nonneg H]
    let m := N - (H + d)
    have hsplit_s : (∑ x ∈ range m, s ((H + x) % d)) =
        (∑ x ∈ range (H + m), s x) - (∑ x ∈ range H, s x) := by
      have : (∑ x ∈ range (H + m), s x) = (∑ x ∈ range H, s x) + ∑ x ∈ range m, s (H + x) :=
        sum_range_add s H m
      have hcongr : (∑ x ∈ range m, s ((H + x) % d)) = ∑ x ∈ range m, s (H + x) :=
        sum_congr rfl (fun x _ => hs_per _)
      rw [hcongr]; omega
    have heq_sum : (∑ x ∈ range m, U' (H + x + d)) + (∑ x ∈ range m, Y' (H + x)) =
        ∑ x ∈ range m, s ((H + x) % d) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => hs_eq (H + x) (Nat.le_add_right _ _))
    have hu_eq : (∑ x ∈ range (H + d + m), U' x) =
        (∑ x ∈ range (H + d), U' x) + ∑ x ∈ range m, U' (H + x + d) := by
      rw [sum_range_add]
      congr 1; exact sum_congr rfl (fun x _ => by congr 1; omega)
    have hy_eq : (∑ x ∈ range (H + m), Y' x) =
        (∑ x ∈ range H, Y' x) + ∑ x ∈ range m, Y' (H + x) := sum_range_add Y' H m
    have hy_tail : (∑ x ∈ range (H + m), Y' x) ≤ Yc N ∧
        Yc N ≤ (∑ x ∈ range (H + m), Y' x) + d := by
      rw [hYc]
      have hsplitY : (∑ x ∈ range N, Y' x) =
          (∑ x ∈ range (H + m), Y' x) + ∑ x ∈ range d, Y' (H + m + x) := by
        rw [show N = (H + m) + d by omega, sum_range_add]
      rw [hsplitY]
      have : (∑ x ∈ range d, Y' (H + m + x)) ≤ d := by
        calc _ ≤ ∑ _x ∈ range d, 1 := sum_le_sum (fun x _ => by dsimp [Y']; split_ifs <;> omega)
          _ = d := by simp
      omega
    have hu_bd : (∑ x ∈ range (H + d), U' x) ≤ H + d := by
      calc _ ≤ ∑ _x ∈ range (H + d), 1 := sum_le_sum (fun x _ => by dsimp [U']; split_ifs <;> omega)
        _ = H + d := by simp
    have hy_bd : (∑ x ∈ range H, Y' x) ≤ H := by
      calc _ ≤ ∑ _x ∈ range H, 1 := sum_le_sum (fun x _ => by dsimp [Y']; split_ifs <;> omega)
        _ = H := by simp
    have hs_bd : (∑ x ∈ range H, s x) ≤ 2 * H := by
      calc _ ≤ ∑ _x ∈ range H, 2 := sum_le_sum (fun x _ => hs_le x)
        _ = 2 * H := by simp [mul_comm]
    have hp := periodic_sum_bound s d hd hs_per (H + m)
    have hrem : (∑ q ∈ range ((H + m) % d), s q) ≤ 2 * d := by
      calc _ ≤ ∑ _q ∈ range ((H + m) % d), 2 := sum_le_sum (fun q _ => hs_le q)
        _ = 2 * ((H + m) % d) := by simp [mul_comm]
        _ ≤ 2 * d := Nat.mul_le_mul_left 2 (Nat.mod_lt _ hd).le
    have hdiv_lo : (H + m) ≤ d * ((H + m) / d) + d := by
      have h1 := Nat.div_add_mod (H + m) d; have h2 := Nat.mod_lt (H + m) hd; omega
    have hdiv_hi : d * ((H + m) / d) ≤ H + m := Nat.mul_div_le (H + m) d
    have hN' : H + d + m = N := by omega
    rw [hN', ← hUc] at hu_eq
    have hsum_int : ((Uc N : ℤ) + Yc N) - ((H + m) / d : ℕ) * (S : ℤ) ≤ 3 * H + 4 * d ∧
        ((H + m) / d : ℕ) * (S : ℤ) - ((Uc N : ℤ) + Yc N) ≤ 3 * H + 4 * d := by
      have hm_eq : (∑ x ∈ range m, s ((H + x) % d)) = (∑ x ∈ range (H + m), s x) - (∑ x ∈ range H, s x) := hsplit_s
      have hss : (∑ x ∈ range H, s x) ≤ ∑ x ∈ range (H + m), s x := by
        rw [sum_range_add]; omega
      have hp' : (∑ x ∈ range (H + m), s x) = (H + m) / d * S + ∑ q ∈ range ((H + m) % d), s q := hp
      have hsum_nat : (∑ x ∈ range m, U' (H + x + d)) + (∑ x ∈ range m, Y' (H + x)) +
          (∑ x ∈ range H, s x) = ((H + m) / d) * S + ∑ q ∈ range ((H + m) % d), s q := by
        omega
      have heq_UY : (Uc N : ℤ) + Yc N = (∑ x ∈ range (H + d), (U' x : ℤ)) +
          (∑ x ∈ range m, (U' (H + x + d) : ℤ)) + (Yc N : ℤ) := by
        have hnat : Uc N = (∑ x ∈ range (H + d), U' x) + ∑ x ∈ range m, U' (H + x + d) := hu_eq
        exact_mod_cast (by omega : Uc N + Yc N = (∑ x ∈ range (H + d), U' x) +
          (∑ x ∈ range m, U' (H + x + d)) + Yc N)
      have heq_Y : (∑ x ∈ range (H + m), (Y' x : ℤ)) = (∑ x ∈ range H, (Y' x : ℤ)) +
          (∑ x ∈ range m, (Y' (H + x) : ℤ)) := by exact_mod_cast hy_eq
      have heq_sum : (∑ x ∈ range m, (U' (H + x + d) : ℤ)) + (∑ x ∈ range m, (Y' (H + x) : ℤ)) +
          (∑ x ∈ range H, (s x : ℤ)) = ((H + m) / d : ℕ) * (S : ℤ) +
          (∑ q ∈ range ((H + m) % d), (s q : ℤ)) := by exact_mod_cast hsum_nat
      have hbd_U : (∑ x ∈ range (H + d), (U' x : ℤ)) ≤ H + d := by exact_mod_cast hu_bd
      have hbd_Y : (∑ x ∈ range H, (Y' x : ℤ)) ≤ H := by exact_mod_cast hy_bd
      have hbd_s : (∑ x ∈ range H, (s x : ℤ)) ≤ 2 * H := by exact_mod_cast hs_bd
      have hbd_r : (∑ q ∈ range ((H + m) % d), (s q : ℤ)) ≤ 2 * d := by exact_mod_cast hrem
      have htl1 : (∑ x ∈ range (H + m), (Y' x : ℤ)) ≤ Yc N := by exact_mod_cast hy_tail.1
      have htl2 : (Yc N : ℤ) ≤ (∑ x ∈ range (H + m), (Y' x : ℤ)) + d := by exact_mod_cast hy_tail.2
      have hnn1 : (0 : ℤ) ≤ ∑ x ∈ range (H + d), (U' x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn2 : (0 : ℤ) ≤ ∑ x ∈ range H, (Y' x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn3 : (0 : ℤ) ≤ ∑ x ∈ range H, (s x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn4 : (0 : ℤ) ≤ ∑ q ∈ range ((H + m) % d), (s q : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hd0_z : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hH0_z : (0 : ℤ) ≤ H := Int.natCast_nonneg _
      exact ⟨by linarith only [heq_UY, heq_Y, heq_sum, hbd_U, hbd_Y, hbd_s, hbd_r, htl2, hnn3, hd0_z, hH0_z],
             by linarith only [heq_UY, heq_Y, heq_sum, hbd_s, htl1, hnn1, hnn2, hnn4, hd0_z, hH0_z]⟩
    have hlin_sum_step :
        (d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N ≤ (d : ℤ) * (3 * H + 8 * d) ∧
        -((d : ℤ) * (3 * H + 8 * d)) ≤ (d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N := by
      have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg _
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hhm1 : (d : ℤ) * ((H + m) / d : ℕ) ≤ (N : ℤ) := by exact_mod_cast (by omega : d * ((H + m) / d) ≤ N)
      have hhm2 : (N : ℤ) ≤ (d : ℤ) * ((H + m) / d : ℕ) + 2 * d := by
        exact_mod_cast (by omega : N ≤ d * ((H + m) / d) + 2 * d)
      have hm1 : (S : ℤ) * ((d : ℤ) * ((H + m) / d : ℕ)) ≤ (S : ℤ) * N :=
        mul_le_mul_of_nonneg_left hhm1 hS0
      have hm2 : (S : ℤ) * N ≤ (S : ℤ) * ((d : ℤ) * ((H + m) / d : ℕ) + 2 * d) :=
        mul_le_mul_of_nonneg_left hhm2 hS0
      have hS2 : (S : ℤ) * (2 * d) ≤ 4 * d * d := by
        have hSz : (S : ℤ) ≤ 2 * d := by exact_mod_cast hs_le'
        nlinarith only [hSz, hd0]
      have hd1 : (d : ℤ) * (((Uc N : ℤ) + Yc N) - ((H + m) / d : ℕ) * (S : ℤ)) ≤
          (d : ℤ) * (3 * H + 4 * d) := mul_le_mul_of_nonneg_left hsum_int.1 hd0
      have hd2 : (d : ℤ) * (((H + m) / d : ℕ) * (S : ℤ) - ((Uc N : ℤ) + Yc N)) ≤
          (d : ℤ) * (3 * H + 4 * d) := mul_le_mul_of_nonneg_left hsum_int.2 hd0
      constructor
      · linarith only [hd1, hm1, sq_nonneg (d : ℤ)]
      · linarith only [hd2, hm2, hS2]
    exact abs_le.mpr ⟨hlin_sum_step.2, hlin_sum_step.1⟩
  -- Prove S = d using projection control!
  have hS_eq : S = d := by
    let C1 : ℤ := (d : ℤ) * (3 * H + 8 * d)
    have hquad (n : ℕ) :
        |(d : ℤ) * ((P n : ℤ) + R n) - (S : ℤ) * (n : ℤ)^2| ≤
          (2 * C1 + S) * (n + 1) := by
      have hP2 : (P n : ℤ) = 2 * ∑ m ∈ range (n + 1), (Uc m : ℤ) := by
        dsimp [P]; rw [show ∑ i ∈ (range n).filter U, (n - i) = ∑ x ∈ range n, U' x * (n - x) by
          simp [U', sum_filter], ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _; rw [hUc]; push_cast; rfl
      have hR2 : (R n : ℤ) = 2 * ∑ m ∈ range (n + 1), (Yc m : ℤ) := by
        dsimp [R]; rw [show ∑ x ∈ range n, (if Y x then n - x else 0) =
          ∑ x ∈ range n, Y' x * (n - x) by apply sum_congr rfl; intro x _; dsimp [Y']; split_ifs <;> simp,
          ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _; rw [hYc]; push_cast; rfl
      have htri : 2 * ∑ m ∈ range (n + 1), (m : ℤ) = (n : ℤ)^2 + n := by
        have heq_all : ∀ k : ℕ, 2 * ∑ m ∈ range (k + 1), m = k * (k + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ, mul_add, ih]
            ring
        have htz : ((2 * ∑ m ∈ range (n + 1), m : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) :=
          congrArg Nat.cast (heq_all n)
        push_cast at htz
        linarith only [htz]
      have hsum_abs : |(∑ m ∈ range (n + 1), ((d : ℤ) * ((Uc m : ℤ) + Yc m) - (S : ℤ) * m))| ≤
          (n + 1) * C1 := by
        calc _ ≤ ∑ m ∈ range (n + 1), |(d : ℤ) * ((Uc m : ℤ) + Yc m) - (S : ℤ) * m| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ range (n + 1), C1 := sum_le_sum (fun m _ => hlin_sum m)
          _ = (n + 1) * C1 := by simp
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at hsum_abs
      have habs := abs_le.mp hsum_abs
      have hd1 : (d : ℤ) * ((P n : ℤ) + R n) - (S : ℤ) * (n : ℤ)^2 =
          2 * ((d : ℤ) * ((∑ m ∈ range (n + 1), (Uc m : ℤ)) + ∑ m ∈ range (n + 1), (Yc m : ℤ)) -
            (S : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ)) + (S : ℤ) * n := by
        rw [hP2, hR2]
        linear_combination (S : ℤ) * htri
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S
      rw [abs_le, hd1]
      constructor <;> nlinarith only [habs.1, habs.2, hn0, hS0]
    have hne : S = d := by
      by_contra hdiff'
      let ε : ℝ := 1 / (8 * (d : ℝ))
      have he : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨B, hB, hbd⟩ := hproj ε he
      have hB2 := (hbd · |>.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (16 * (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) + H1 + 10)
      have hnH : H1 ≤ n := by
        have : (H1 : ℝ) < n := by
          have : (0 : ℝ) ≤ B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10 := by
            have : (0 : ℝ) ≤ C1 := by dsimp [C1]; positivity
            positivity
          nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
        exact_mod_cast this.le
      have hl : (P n : ℝ) - Q n - R n = 2 * q * n + 2 * z := by exact_mod_cast hline n hnH
      have hq' := abs_le.mp (show |(d : ℝ) * ((P n : ℝ) + R n) - (S : ℝ) * (n : ℝ)^2| ≤
        (2 * C1 + S) * (n + 1) by exact_mod_cast hquad n)
      have hp' := abs_le.mp (hB2 n)
      have hPR : |(d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2| ≤
          (2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs) * (n + 1) := by
        have heq : (Q n : ℝ) + 2 * R n = (P n : ℝ) + R n - 2 * q * n - 2 * z := by linarith only [hl]
        rw [heq, abs_le]
        have hqabs : |(q : ℝ)| = (q.natAbs : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs q)
          simp at this ⊢
        have hzabs : |(z : ℝ)| = (z.natAbs : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs z)
          simp at this ⊢
        have hqq : |2 * (q : ℝ) * n| ≤ 2 * (q.natAbs : ℝ) * n := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hqabs]
        have hzz : |2 * (z : ℝ)| ≤ 2 * (z.natAbs : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hzabs]
        have hqa := abs_le.mp hqq; have hza := abs_le.mp hzz
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hdq1 : -(2 * (d : ℝ) * q.natAbs * n) ≤ 2 * d * q * n := by
          nlinarith only [hqa.1, hd0]
        have hdq2 : 2 * (d : ℝ) * q * n ≤ 2 * d * q.natAbs * n := by
          nlinarith only [hqa.2, hd0]
        have hdz1 : -(2 * (d : ℝ) * z.natAbs) ≤ 2 * d * z := by
          nlinarith only [hza.1, hd0]
        have hdz2 : 2 * (d : ℝ) * z ≤ 2 * d * z.natAbs := by
          nlinarith only [hza.2, hd0]
        have hdq0 : (0 : ℝ) ≤ 2 * (d : ℝ) * q.natAbs := by positivity
        have hdz0 : (0 : ℝ) ≤ 2 * (d : ℝ) * z.natAbs * n := by positivity
        constructor <;> linarith only [hq'.1, hq'.2, hdq1, hdq2, hdz1, hdz2, hdq0, hdz0]
      have hdiff_r : (1 : ℝ) ≤ |(S : ℝ) - d| := by
        have h1z : (1 : ℤ) ≤ |(S : ℤ) - d| := by
          rcases lt_or_gt_of_ne hdiff' with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        have h1r : (1 : ℝ) ≤ (|(S : ℤ) - d| : ℝ) := by exact_mod_cast h1z
        simp at h1r ⊢; exact h1r
      have hnn : (n : ℝ)^2 ≤ |(S : ℝ) - d| * (n : ℝ)^2 := by
        nlinarith only [hdiff_r, sq_nonneg (n : ℝ)]
      have htri2 : |(S : ℝ) - d| * (n : ℝ)^2 ≤
          |(d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2| +
          (d : ℝ) * |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| := by
        have e : ((S : ℝ) - d) * (n : ℝ)^2 =
            -((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2) +
            (d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2) := by ring
        calc |(S : ℝ) - d| * (n : ℝ)^2
            = |((S : ℝ) - d) * (n : ℝ)^2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
          _ = |-((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2) +
                (d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2)| := by rw [e]
          _ ≤ |-((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2)| +
                |(d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2)| := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      have hdm : (d : ℝ) * (ε * (n : ℝ)^2) = (n : ℝ)^2 / 8 := by
        dsimp [ε]
        have hdne : (d : ℝ) ≠ 0 := by positivity
        field_simp [hdne]
      have hlin_bd : (2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs + d * B) * (n + 1) <
          (n : ℝ)^2 / 2 := by
        have hn' : (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) * 16 < n := by
          linarith only [hn, Nat.cast_nonneg (α := ℝ) H1]
        have hposC : (0 : ℝ) ≤ C1 := by dsimp [C1]; positivity
        have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hM0 : (0 : ℝ) ≤ (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          positivity
        have hle : 2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs + d * B ≤
            (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          nlinarith only [hposC, hB, h1d, Nat.cast_nonneg (α := ℝ) S,
            Nat.cast_nonneg (α := ℝ) q.natAbs, Nat.cast_nonneg (α := ℝ) z.natAbs]
        have hM1 : (1 : ℝ) ≤ (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          nlinarith only [hposC, hB, h1d, Nat.cast_nonneg (α := ℝ) S,
            Nat.cast_nonneg (α := ℝ) q.natAbs, Nat.cast_nonneg (α := ℝ) z.natAbs]
        have hn1 : (1 : ℝ) ≤ n := by linarith only [hn', hM1]
        nlinarith only [hn', hle, hn1, hM0]
      have hbp : (d : ℝ) * |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤
          (d : ℝ) * (ε * (n : ℝ)^2 + B * (n + 1)) :=
        mul_le_mul_of_nonneg_left (hB2 n) (Nat.cast_nonneg (α := ℝ) d)
      nlinarith only [hPR, htri2, hnn, hdm, hlin_bd, hbp]
    exact hne
  -- Now deduce constant bounds for U+Y-N, M+2Y-N, and F-q*n!
  let K : ℕ := 5 * H + 8 * d + 3 * H * H + q.natAbs * H + q.natAbs + z.natAbs + 10
  have hUY0 (N : ℕ) : |((Uc N : ℤ) + Yc N) - N| ≤ 3 * H + 8 * d := by
    have h := hlin_sum N
    rw [hS_eq] at h
    have hd1 : (0 : ℤ) < d := by exact_mod_cast hd
    have : (d : ℤ) * ((Uc N : ℤ) + Yc N - N) = (d : ℤ) * ((Uc N : ℤ) + Yc N) - (d : ℤ) * N := by ring
    rw [← this, abs_mul, abs_of_pos hd1] at h
    exact le_of_mul_le_mul_left h hd1
  have hUY (N : ℕ) : |((Uc N : ℤ) + Yc N) - N| ≤ K := by
    have hKge : (3 * H + 8 * d : ℤ) ≤ K := by
      exact_mod_cast (show 3 * H + 8 * d ≤ K by dsimp [K]; omega)
    exact (hUY0 N).trans hKge
  have hUMY (N : ℕ) : |((Uc N : ℤ) - Mc N - Yc N)| ≤ 2 * H := by
    have hstep (x : ℕ) (hx : H ≤ x) : (U' x : ℤ) - M' x - Y' x = 0 := by
      have := h1 x hx; omega
    have hbd (x : ℕ) : |(U' x : ℤ) - M' x - Y' x| ≤ 2 := by
      dsimp [U', M', Y']; by_cases a : U x <;> by_cases b : M x <;> by_cases c : Y x <;> simp [a, b, c]
    rw [hUc, hMc, hYc]
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    calc |∑ x ∈ range N, ((U' x : ℤ) - M' x - Y' x)|
        ≤ ∑ x ∈ range N, |(U' x : ℤ) - M' x - Y' x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ range H, |(U' x : ℤ) - M' x - Y' x| := by
          by_cases hN : N ≤ H
          · exact sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _ => abs_nonneg _)
          · rw [← sum_subset (range_mono (le_of_not_ge hN))]
            intro x _ hx
            have := hstep x (by simp at hx; omega); simp [this]
      _ ≤ ∑ _x ∈ range H, (2 : ℤ) := sum_le_sum (fun x _ => hbd x)
      _ = 2 * H := by simp [mul_comm]
  have hMY (N : ℕ) : |((Mc N : ℤ) + 2 * Yc N) - N| ≤ K := by
    have a1 := abs_le.mp (hUY0 N)
    have a2 := abs_le.mp (hUMY N)
    have hKge : (5 * H + 8 * d : ℤ) ≤ K := by
      exact_mod_cast (show 5 * H + 8 * d ≤ K by dsimp [K]; omega)
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hKge]
  have hF (n : ℕ) : |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K := by
    have hP_eq : (P n : ℤ) = 2 * ∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) := by
      dsimp [P]; push_cast; rfl
    have hQ_eq : (Q n : ℤ) = 2 * ∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ) := by
      dsimp [Q]; rw [sum_filter]; push_cast; rfl
    have hR_eq : (R n : ℤ) = 2 * ∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ) := by
      dsimp [R]; rw [sum_filter]; push_cast; rfl
    by_cases hn : H1 ≤ n
    · have hl := hline n hn
      rw [hP_eq, hQ_eq, hR_eq] at hl
      have heq_z : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ)) - q * n = z := by linarith only [hl]
      rw [heq_z]
      have hKge : (z.natAbs : ℤ) ≤ K := by
        exact_mod_cast (show z.natAbs ≤ K by dsimp [K]; omega)
      have hz_abs : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
      linarith only [hz_abs, hKge]
    have hsum_le (p : ℕ → Prop) [DecidablePred p] :
        (∑ i ∈ (range n).filter p, ((n - i : ℕ) : ℤ)) ≤ (n : ℤ) * n := by
      calc _ ≤ ∑ _i ∈ (range n).filter p, (n : ℤ) := sum_le_sum (fun _ _ => by omega)
        _ = ((range n).filter p).card * (n : ℤ) := by simp
        _ ≤ (n : ℤ) * n := by
            have : ((range n).filter p).card ≤ n := (card_filter_le _ _).trans_eq (card_range n)
            nlinarith [Int.natCast_nonneg n]
    have hsum_nn (p : ℕ → Prop) [DecidablePred p] :
        (0 : ℤ) ≤ ∑ i ∈ (range n).filter p, ((n - i : ℕ) : ℤ) :=
      sum_nonneg (fun _ _ => by omega)
    have hnnU := hsum_nn U; have hnnM := hsum_nn M; have hnnY := hsum_nn Y
    have hleU := hsum_le U; have hleM := hsum_le M; have hleY := hsum_le Y
    have hn2 : (n : ℤ) * n ≤ (H : ℤ) * H := by nlinarith [show (n : ℤ) ≤ H by omega]
    have hqn : |(q : ℤ) * n| ≤ (q.natAbs : ℤ) * H := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n), Int.abs_eq_natAbs q]
      exact mul_le_mul_of_nonneg_left (by omega : (n : ℤ) ≤ H) (Int.natCast_nonneg q.natAbs)
    have hqa := abs_le.mp hqn
    have hKge : 3 * ((H : ℤ) * H) + (q.natAbs : ℤ) * H ≤ K := by
      exact_mod_cast (show 3 * (H * H) + q.natAbs * H ≤ K by dsimp [K]; rw [mul_assoc]; omega)
    have hH2 : (0 : ℤ) ≤ (H : ℤ) * H := mul_self_nonneg _
    rw [abs_le]; constructor <;> linarith only [hnnU, hnnM, hnnY, hleU, hleM, hleY, hn2, hH2, hqa.1, hqa.2, hKge]
  exact ⟨H, K, s, q, hd, hq, hs_le, hs_per, hS_eq, h1, hs_eq,
    fun x hx => by
      have h1d := h1 (x + d) (by omega)
      have hsd := hs_eq x hx
      dsimp only [U', M', Y'] at h1d hsd
      omega,
    hUY, hMY, hF, fun ε he => ⟨(hproj ε he).choose, (hproj ε he).choose_spec.1,
      fun n => ((hproj ε he).choose_spec.2 n).1⟩⟩


/-- Residue-class rigidity for two omitted columns: `s = 0` classes contain only
right marks (`¬U ∧ ¬M ∧ ¬Y`), `s = 2` classes contain only left marks ending in
`Y` (`U ∧ ¬M ∧ Y`), `#{s = 0} = #{s = 2}`, and the density of `M` forces
`10 * #{s = 0} < 3 * d` (in particular `s ≡ 1` and no `R, R` at spacing `d`
for all `d ∈ {1, 2, 3}`), with no monotonicity assumption on `r i - i`. -/
theorem two_omissions_residue_rigidity {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    ∃ (H K : ℕ) (s : ℕ → ℕ) (q : ℤ),
      0 < d ∧ 1 ≤ q ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card ∧
      10 * ((range d).filter (fun t => s t = 0)).card < 3 * d ∧
      (∀ x ≥ H, s (x % d) = 0 → ¬ U x ∧ ¬ M x ∧ ¬ Y x) ∧
      (∀ x ≥ H, s (x % d) = 2 → U x ∧ ¬ M x ∧ Y x) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ x ≥ H, (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro J C d U M Y P
  obtain ⟨H0, K, s, q, hd, hq, hs_le, hs_per, hS_eq, hex, hstep, hMY, hUY, hMYc, hF, hP⟩ :=
    two_omissions_structure r hr c e hlt mc me
  let S0 := (range d).filter (fun t => s t = 0)
  let S1 := (range d).filter (fun t => s t = 1)
  let S2 := (range d).filter (fun t => s t = 2)
  have hpart_card : S0.card + S1.card + S2.card = d := by
    have hsum : (∑ t ∈ range d, (1 : ℕ)) =
        (∑ t ∈ range d, ((if s t = 0 then 1 else 0) + (if s t = 1 then 1 else 0) +
          (if s t = 2 then 1 else 0))) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    simp only [sum_const, card_range, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hsum
    dsimp [S0, S1, S2]; omega
  have hpart_sum : S1.card + 2 * S2.card = d := by
    have hsum : (∑ t ∈ range d, s t) =
        (∑ t ∈ range d, ((if s t = 1 then 1 else 0) + 2 * (if s t = 2 then 1 else 0))) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    rw [hS_eq, sum_add_distrib, ← mul_sum] at hsum
    have h1 : (∑ t ∈ range d, if s t = 1 then (1 : ℕ) else 0) = S1.card := by
      rw [← sum_filter]; simp [S1]
    have h2 : (∑ t ∈ range d, if s t = 2 then (1 : ℕ) else 0) = S2.card := by
      rw [← sum_filter]; simp [S2]
    omega
  have h02 : S0.card = S2.card := by omega
  have hS1_eq : S1.card + 2 * S0.card = d := by omega
  have hrig0 (x : ℕ) (hx : H0 + d ≤ x) (hs0 : s (x % d) = 0) : ¬ U x ∧ ¬ M x ∧ ¬ Y x := by
    have hst := hstep (x - d) (by omega)
    have hxd : x - d + d = x := by omega
    have hmod : (x - d) % d = x % d := by
      conv_rhs => rw [← hxd]
      exact (Nat.add_mod_right (x - d) d).symm
    rw [hxd, hmod, hs0] at hst
    have hux : ¬ U x := fun h => by rw [if_pos h] at hst; omega
    have he := hex x (by omega)
    rw [if_neg hux] at he
    exact ⟨hux, fun h => by rw [if_pos h] at he; omega, fun h => by rw [if_pos h] at he; omega⟩
  have hrig2 (x : ℕ) (hx : H0 + d ≤ x) (hs2 : s (x % d) = 2) : U x ∧ ¬ M x ∧ Y x := by
    have hst1 := hstep (x - d) (by omega)
    have hxd : x - d + d = x := by omega
    have hmod : (x - d) % d = x % d := by
      conv_rhs => rw [← hxd]
      exact (Nat.add_mod_right (x - d) d).symm
    rw [hxd, hmod, hs2] at hst1
    have hux : U x := by by_contra h; rw [if_neg h] at hst1; split_ifs at hst1 <;> omega
    have hst2 := hstep x (by omega)
    rw [hs2] at hst2
    have hyx : Y x := by by_contra h; rw [if_neg h] at hst2; split_ifs at hst2 <;> omega
    have he := hex x (by omega)
    rw [if_pos hux, if_pos hyx] at he
    exact ⟨hux, fun h => by rw [if_pos h] at he; omega, hyx⟩
  have h10 : 10 * S0.card < 3 * d := by
    by_contra hge
    let ind1 (t : ℕ) : ℕ := if s t = 1 then 1 else 0
    have hind_per (t : ℕ) : ind1 (t % d) = ind1 t := by dsimp [ind1]; rw [hs_per]
    have hM_bd (N : ℕ) : d * ((range N).filter M).card ≤ S1.card * N + d * (H0 + 2 * d) := by
      have hsub : ((range N).filter M).card ≤ (H0 + d) + ∑ x ∈ range N, ind1 x := by
        have hle1 : ((range N).filter M).card ≤
            ((range (H0 + d)).card) + ∑ x ∈ range N, ind1 x := by
          have : (range N).filter M ⊆ range (H0 + d) ∪ (range N).filter (fun x => s (x % d) = 1) := by
            intro x hx
            obtain ⟨hxN, hMx⟩ := mem_filter.mp hx
            by_cases hlt' : x < H0 + d
            · exact mem_union_left _ (mem_range.mpr hlt')
            · refine mem_union_right _ (mem_filter.mpr ⟨hxN, ?_⟩)
              have hle2 := hs_le (x % d)
              rcases (show s (x % d) = 0 ∨ s (x % d) = 1 ∨ s (x % d) = 2 by omega) with h0 | h1 | h2
              · exact ((hrig0 x (by omega) h0).2.1 hMx).elim
              · exact h1
              · exact ((hrig2 x (by omega) h2).2.1 hMx).elim
          have hc := (card_le_card this).trans (card_union_le _ _)
          have hci : ((range N).filter (fun x => s (x % d) = 1)).card = ∑ x ∈ range N, ind1 x := by
            have hpd : ∀ t, s (t % d) = s t := hs_per
            dsimp [ind1]; rw [← sum_filter]; simp [hpd]
          rw [hci] at hc; exact hc
        simpa [card_range] using hle1
      have hper_s := periodic_sum_bound ind1 d hd hind_per N
      have hind_d : (∑ q ∈ range d, ind1 q) = S1.card := by
        dsimp [ind1, S1]; rw [← sum_filter]; simp
      have hrem_le : (∑ q ∈ range (N % d), ind1 q) ≤ S1.card := by
        calc _ ≤ ∑ q ∈ range d, ind1 q := sum_le_sum_of_subset (range_mono (Nat.mod_lt _ hd).le)
          _ = S1.card := hind_d
      rw [hind_d] at hper_s
      have hdiv : d * (N / d) ≤ N := Nat.mul_div_le N d
      have hmul1 : d * ((N / d) * S1.card) ≤ S1.card * N := by
        calc d * ((N / d) * S1.card) = S1.card * (d * (N / d)) := by ring
          _ ≤ S1.card * N := Nat.mul_le_mul_left _ hdiv
      have hS1d : S1.card ≤ d := by omega
      have hmul2 : d * S1.card ≤ d * d := Nat.mul_le_mul_left _ hS1d
      calc d * ((range N).filter M).card
          ≤ d * ((H0 + d) + ((N / d) * S1.card + S1.card)) := Nat.mul_le_mul_left d (by omega)
        _ = d * (H0 + d) + d * ((N / d) * S1.card) + d * S1.card := by ring
        _ ≤ d * (H0 + d) + S1.card * N + d * d := by omega
        _ = S1.card * N + d * (H0 + 2 * d) := by ring
    let C0 : ℤ := (d : ℤ) * (3 * K + H0 + 2 * d)
    have hUM_bd (m : ℕ) : (d : ℤ) * (2 * (((range m).filter U).card : ℤ) - m) ≤
        (S1.card : ℤ) * m + C0 := by
      have a1 := abs_le.mp (hUY m)
      have a2 := abs_le.mp (hMYc m)
      have h1z : 2 * (((range m).filter U).card : ℤ) - m ≤ (((range m).filter M).card : ℤ) + 3 * K := by
        linarith only [a1.2, a2.1]
      have h2z : (d : ℤ) * (((range m).filter M).card : ℤ) ≤
          (S1.card : ℤ) * m + (d : ℤ) * (H0 + 2 * d) := by exact_mod_cast hM_bd m
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1z hd0
      dsimp [C0]; linarith only [hm1, h2z]
    have hP_bd (n : ℕ) : (d : ℤ) * (2 * (P n : ℤ) - (n : ℤ)^2) ≤
        (S1.card : ℤ) * (n : ℤ)^2 + (2 * C0 + 2 * (d : ℤ)) * (n + 1) := by
      have hP2 : (P n : ℤ) = 2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) := by
        dsimp [P]
        have he : (∑ i ∈ (range n).filter U, (n - i)) =
            ∑ x ∈ range n, (if U x then (1 : ℕ) else 0) * (n - x) := by simp [sum_filter]
        rw [he, ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _
        have : (∑ x ∈ range m, if U x then (1 : ℕ) else 0) = ((range m).filter U).card := by
          rw [← sum_filter]; simp
        exact_mod_cast this
      have htri : 2 * ∑ m ∈ range (n + 1), (m : ℤ) = (n : ℤ)^2 + n := by
        have heq_all : ∀ k : ℕ, 2 * ∑ m ∈ range (k + 1), m = k * (k + 1) := by
          intro k; induction k with
          | zero => simp
          | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
        have htz : ((2 * ∑ m ∈ range (n + 1), m : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) :=
          congrArg Nat.cast (heq_all n)
        push_cast at htz; linarith only [htz]
      have hsum : ∑ m ∈ range (n + 1), ((d : ℤ) * (2 * (((range m).filter U).card : ℤ) - m)) ≤
          ∑ m ∈ range (n + 1), ((S1.card : ℤ) * m + C0) := sum_le_sum (fun m _ => hUM_bd m)
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
        card_range, nsmul_eq_mul] at hsum
      have hsum2 : 2 * ((d : ℤ) * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) -
          ∑ m ∈ range (n + 1), (m : ℤ))) ≤
          2 * ((S1.card : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ) + (n + 1 : ℕ) * C0) := by
        linarith only [hsum]
      have hS1d : (S1.card : ℤ) ≤ d := by exact_mod_cast (by omega : S1.card ≤ d)
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have hsn : (S1.card : ℤ) * n ≤ (d : ℤ) * n := mul_le_mul_of_nonneg_right hS1d hn0
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
      push_cast at hsum2
      rw [hP2]
      have heq_l : 2 * ((d : ℤ) * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) -
          ∑ m ∈ range (n + 1), (m : ℤ))) =
          (d : ℤ) * (2 * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ))) -
          (d : ℤ) * (2 * ∑ m ∈ range (n + 1), (m : ℤ)) := by ring
      have heq_r : 2 * ((S1.card : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ) + ((n : ℤ) + 1) * C0) =
          (S1.card : ℤ) * (2 * ∑ m ∈ range (n + 1), (m : ℤ)) + 2 * C0 * ((n : ℤ) + 1) := by ring
      rw [heq_l, heq_r, htri] at hsum2
      nlinarith only [hsum2, hsn, hd0, hn0]
    let gap : ℝ := Real.sqrt 2 - 7 / 5
    have hgap : 0 < gap := by dsimp [gap]; linarith [sqrt_bounds_Q.1]
    obtain ⟨B, hB, hBbd⟩ := hP (gap / 4) (by positivity)
    let M0 : ℝ := 2 * (d : ℝ) * B + 2 * (C0 : ℝ) + 2 * (d : ℝ)
    have hM0_nn : 0 ≤ M0 := by dsimp [M0, C0]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * M0 / gap + 2)
    have hn1 : (1 : ℝ) ≤ n := by linarith only [hn, div_nonneg (show 0 ≤ 4 * M0 by linarith) hgap.le]
    have hPr := (abs_le.mp (hBbd n)).1
    have hPb : (d : ℝ) * (2 * (P n : ℝ) - (n : ℝ)^2) ≤
        (S1.card : ℝ) * (n : ℝ)^2 + (2 * (C0 : ℝ) + 2 * (d : ℝ)) * (n + 1) := by
      exact_mod_cast hP_bd n
    have hS1_le : (S1.card : ℝ) ≤ (2 / 5 : ℝ) * d := by
      have : 5 * S1.card ≤ 2 * d := by omega
      have : (5 : ℝ) * S1.card ≤ 2 * d := by exact_mod_cast this
      linarith
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hlo1 : (d : ℝ) * ((2 / 5 + gap / 2) * (n : ℝ)^2 - 2 * B * (n + 1)) ≤
        (d : ℝ) * (2 * (P n : ℝ) - (n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ hd_pos.le
      dsimp [gap] at *; linarith only [hPr]
    have hhi1 : (S1.card : ℝ) * (n : ℝ)^2 ≤ (2 / 5 : ℝ) * d * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hS1_le (sq_nonneg _)
    have hgap_n : 4 * M0 < gap * (n : ℝ) := by
      have := (div_lt_iff₀ hgap).mp (by linarith only [hn] : 4 * M0 / gap < n)
      linarith only [this]
    have hmul_gap : (d : ℝ) * (gap / 2) * (n : ℝ)^2 ≤ M0 * (n + 1) := by
      dsimp [M0]; linarith only [hlo1, hPb, hhi1]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hM_lt : M0 * ((n : ℝ) + 1) < (gap / 2) * (n : ℝ)^2 := by
      nlinarith only [hgap_n, hn1, hM0_nn, hgap]
    have hge1 : (gap / 2) * (n : ℝ)^2 ≤ (d : ℝ) * (gap / 2) * (n : ℝ)^2 := by
      have : (0 : ℝ) ≤ (gap / 2) * (n : ℝ)^2 := by positivity
      nlinarith only [hd1, this]
    linarith only [hmul_gap, hM_lt, hge1]
  exact ⟨H0 + d, K, s, q, hd, hq, hs_le, hs_per, hS_eq, h02, h10, hrig0, hrig2,
    fun x hx => hex x (by omega), fun x hx => hstep x (by omega), fun x hx => hMY x (by omega),
    hUY, hMYc, hF, hP⟩

end Sec_TwoOmissions

section Sec_Unified

private lemma set_low_nat (S : Finset ℕ) : S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  have h := set_low_Q S S.card rfl
  rcases hcard : S.card with _ | n
  · simp
  · rw [hcard] at h; simp only [Nat.add_sub_cancel]
    have htri : 2 * ∑ i ∈ range (n + 1), i = (n + 1) * n := by
      clear h hcard
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
    linarith

private lemma set_low_residue (R : Finset ℕ) (d : ℕ) (_hd : 0 < d) (_hr : 0 < R.card)
    (f : ℕ → ℕ) (fi : Function.Injective f)
    (hmem : ∀ i, f i % d ∈ R) (n : ℕ) :
    d * (n * (n - 1)) ≤ 2 * R.card * (∑ i ∈ range n, f i) + 2 * n * d * R.card := by
  let idx (x : ℕ) : ℕ := (R.filter (· < x)).card
  let g (i : ℕ) : ℕ := R.card * (f i / d) + idx (f i % d)
  have hidx_lt {x : ℕ} (hx : x ∈ R) : idx x < R.card := by
    have hss : R.filter (· < x) ⊂ R := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro heq
      have : x ∈ R.filter (· < x) := by rw [heq]; exact hx
      exact (mem_filter.mp this).2.false
    exact card_lt_card hss
  have hidx_inj : Set.InjOn idx ↑R := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : R.filter (· < x) ⊂ R.filter (· < y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => mem_filter.mpr
          ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hlt⟩, ?_⟩
        intro heq
        have hx1 : x ∈ R.filter (· < y) := mem_filter.mpr ⟨hx, hlt⟩
        rw [← heq] at hx1
        exact (mem_filter.mp hx1).2.false
      have hcard := card_lt_card hsub
      change idx x < idx y at hcard
      omega
    · have hsub : R.filter (· < y) ⊂ R.filter (· < x) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => mem_filter.mpr
          ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hlt⟩, ?_⟩
        intro heq
        have hy1 : y ∈ R.filter (· < x) := mem_filter.mpr ⟨hy, hlt⟩
        rw [← heq] at hy1
        exact (mem_filter.mp hy1).2.false
      have hcard := card_lt_card hsub
      change idx y < idx x at hcard
      omega
  have gi : Function.Injective g := by
    intro i j hij
    have h1 := hidx_lt (hmem i)
    have h2 := hidx_lt (hmem j)
    have hq : f i / d = f j / d := by
      rcases lt_trichotomy (f i / d) (f j / d) with hlt | heq | hgt
      · exfalso; dsimp [g] at hij; nlinarith
      · exact heq
      · exfalso; dsimp [g] at hij; nlinarith
    have hidx_eq : idx (f i % d) = idx (f j % d) := by
      dsimp [g] at hij; rw [hq] at hij; omega
    have hm : f i % d = f j % d := hidx_inj (hmem i) (hmem j) hidx_eq
    have hi_div := Nat.div_add_mod (f i) d
    have hj_div := Nat.div_add_mod (f j) d
    exact fi (by rw [← hi_div, ← hj_div, hq, hm])
  have hsum_g : n * (n - 1) ≤ 2 * ∑ i ∈ range n, g i := by
    have hlow := set_low_nat ((range n).image g)
    rwa [card_image_of_injective _ gi, card_range, sum_image gi.injOn] at hlow
  have hterm (i : ℕ) : d * g i ≤ R.card * f i + d * R.card := by
    have h1 := hidx_lt (hmem i)
    have hdiv := Nat.div_add_mod (f i) d
    have hdg : d * g i = d * (R.card * (f i / d)) + d * idx (f i % d) := by dsimp [g]; ring
    have hrf : R.card * f i = R.card * (d * (f i / d)) + R.card * (f i % d) := by
      conv_lhs => rw [← hdiv]
      ring
    have h1le : d * idx (f i % d) ≤ d * R.card := Nat.mul_le_mul_left d h1.le
    have hmul : d * (R.card * (f i / d)) = R.card * (d * (f i / d)) := by ring
    omega
  have hsum_term : d * ∑ i ∈ range n, g i ≤ R.card * ∑ i ∈ range n, f i + n * (d * R.card) := by
    rw [mul_sum, mul_sum]
    calc ∑ i ∈ range n, d * g i
        ≤ ∑ i ∈ range n, (R.card * f i + d * R.card) := sum_le_sum (fun i _ => hterm i)
      _ = ∑ i ∈ range n, R.card * f i + n * (d * R.card) := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hd_mul : d * (n * (n - 1)) ≤ 2 * (d * ∑ i ∈ range n, g i) := by
    have := Nat.mul_le_mul_left d hsum_g
    linarith
  linarith

/-- Parity balance of extreme residue classes for even omissions gap `d`. -/
theorem two_omissions_parity_balance {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (_hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v)
    {H : ℕ} {s : ℕ → ℕ}
    (hd : 0 < (e - c).toNat)
    (hs_le : ∀ t, s t ≤ 2)
    (_hs_per : ∀ t, s (t % (e - c).toNat) = s t)
    (hstep : ∀ x ≥ H, (if x + (e - c).toNat + (-c).toNat < r (x + (e - c).toNat) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i + (-c).toNat < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + 2 * (-c).toNat + i then 1 else 0) =
      s (x % (e - c).toNat))
    (heven : 2 ∣ (e - c).toNat) :
    ((range (e - c).toNat).filter (fun t => t % 2 = 0 ∧ s t = 0)).card =
      ((range (e - c).toNat).filter (fun t => t % 2 = 0 ∧ s t = 2)).card := by
  let J := (-c).toNat
  let C := c.toNat
  let d := (e - c).toNat
  have hd2 : d % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  have miss (x : ℕ) : r x + C ≠ x + J := fun h =>
    mc (occurs_at_Y r hr c x (by dsimp [J, C] at h; omega))
  have other (x : ℕ) : r x + (C + d) ≠ x + J := fun h =>
    me (occurs_at_Y r hr e x (by dsimp [J, C, d] at h; omega))
  obtain ⟨Hp, _, _, hphase⟩ := phase_period hr J C d hd hd2 miss other
  let x := d * (H + Hp + 1)
  have hxHp : Hp ≤ x := by dsimp [x]; nlinarith
  have hcnt := hphase 0 x hxHp
  have hdiff : count (retainPhase 0 (pair r J C d)) (x + d) -
      count (retainPhase 0 (pair r J C d)) x =
      ∑ i ∈ range d, (retainPhase 0 (pair r J C d) (x + i) : ℤ) := by
    unfold count
    rw [sum_range_add]
    omega
  rw [hdiff] at hcnt
  have hev : x % 2 = 0 := by
    dsimp [x]; rw [Nat.mul_mod, hd2]; norm_num
  have hpair (i : ℕ) (hi : i < d) :
      retainPhase 0 (pair r J C d) (x + i) = if i % 2 = 0 then s i else 1 := by
    have hxi : H ≤ x + i := by dsimp [x]; nlinarith
    have hs' := hstep (x + i) hxi
    have hmod : (x + i) % d = i := by
      dsimp [x]
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
    have hmod2 : (x + i) % 2 = i % 2 := by omega
    rw [hmod] at hs'
    unfold retainPhase pair src far
    rw [hmod2]
    by_cases h0 : i % 2 = 0
    · rw [if_pos h0, if_pos h0]; exact hs'
    · rw [if_neg h0, if_neg h0]
  have hsum_d : (∑ i ∈ range d, (if i % 2 = 0 then (s i : ℤ) else 1)) = d := by
    rw [← hcnt]
    apply sum_congr rfl
    intro i hi
    exact_mod_cast (hpair i (mem_range.mp hi)).symm
  have hsplit_ev : (∑ i ∈ range d, (if i % 2 = 0 then (s i : ℤ) else 1)) =
      (∑ i ∈ (range d).filter (· % 2 = 0), (s i : ℤ)) +
      ((range d).filter (fun i => i % 2 ≠ 0)).card := by
    have hpart : (range d).filter (· % 2 = 0) ⊆ range d := filter_subset _ _
    have hsd : range d \ (range d).filter (· % 2 = 0) = (range d).filter (fun i => i % 2 ≠ 0) := by
      ext i; simp only [mem_sdiff, mem_filter, mem_range]; omega
    rw [← sum_sdiff hpart, hsd]
    have h1 : ∑ i ∈ (range d).filter (· % 2 = 0), (if i % 2 = 0 then (s i : ℤ) else 1) =
        ∑ i ∈ (range d).filter (· % 2 = 0), (s i : ℤ) := by
      apply sum_congr rfl; intro i hi; rw [if_pos (mem_filter.mp hi).2]
    have h2 : ∑ i ∈ (range d).filter (fun i => i % 2 ≠ 0), (if i % 2 = 0 then (s i : ℤ) else 1) =
        ((range d).filter (fun i => i % 2 ≠ 0)).card := by
      rw [sum_congr rfl (fun i hi => if_neg (mem_filter.mp hi).2)]
      simp
    rw [add_comm, h1, h2]
  have heven_half : ((range d).filter (· % 2 = 0)).card = ((range d).filter (fun i => i % 2 ≠ 0)).card := by
    obtain ⟨m, hm⟩ := heven
    refine card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hir, hie⟩ := mem_filter.mp hi
      have := mem_range.mp hir
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · intro i _ j _ e; omega
    · intro j hj
      obtain ⟨hjr, hjo⟩ := mem_filter.mp hj
      have := mem_range.mp hjr
      exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
  have hcard_tot : ((range d).filter (· % 2 = 0)).card + ((range d).filter (fun i => i % 2 ≠ 0)).card = d := by
    have hsub : (range d).filter (· % 2 = 0) ⊆ range d := filter_subset _ _
    have hsd : range d \ (range d).filter (· % 2 = 0) = (range d).filter (fun i => i % 2 ≠ 0) := by
      ext i; simp only [mem_sdiff, mem_filter, mem_range]; omega
    have h := card_sdiff_add_card_eq_card hsub
    rw [hsd, card_range] at h; omega
  have hsum_ev : (∑ i ∈ (range d).filter (· % 2 = 0), (s i : ℤ)) =
      ((range d).filter (· % 2 = 0)).card := by omega
  let E0 := (range d).filter (fun t => t % 2 = 0 ∧ s t = 0)
  let E1 := (range d).filter (fun t => t % 2 = 0 ∧ s t = 1)
  let E2 := (range d).filter (fun t => t % 2 = 0 ∧ s t = 2)
  have hEc : E0.card + E1.card + E2.card = ((range d).filter (· % 2 = 0)).card := by
    have h : (∑ _t ∈ (range d).filter (· % 2 = 0), (1 : ℕ)) =
        ∑ t ∈ (range d).filter (· % 2 = 0),
          ((if s t = 0 then 1 else 0) + (if s t = 1 then 1 else 0) + (if s t = 2 then 1 else 0)) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at h
    have e0 : ((range d).filter (· % 2 = 0)).filter (fun t => s t = 0) = E0 := by
      ext t; simp [E0, and_assoc]
    have e1 : ((range d).filter (· % 2 = 0)).filter (fun t => s t = 1) = E1 := by
      ext t; simp [E1, and_assoc]
    have e2 : ((range d).filter (· % 2 = 0)).filter (fun t => s t = 2) = E2 := by
      ext t; simp [E2, and_assoc]
    rw [e0, e1, e2] at h; exact h.symm
  have hEs : E1.card + 2 * E2.card = ((range d).filter (· % 2 = 0)).card := by
    have h : (∑ t ∈ (range d).filter (· % 2 = 0), s t) =
        ∑ t ∈ (range d).filter (· % 2 = 0),
          ((if s t = 1 then 1 else 0) + 2 * (if s t = 2 then 1 else 0)) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    rw [sum_add_distrib, ← mul_sum] at h
    have h1 : (∑ t ∈ (range d).filter (· % 2 = 0), if s t = 1 then (1 : ℕ) else 0) = E1.card := by
      rw [← sum_filter]; simp [E1, filter_filter]
    have h2 : (∑ t ∈ (range d).filter (· % 2 = 0), if s t = 2 then (1 : ℕ) else 0) = E2.card := by
      rw [← sum_filter]; simp [E2, filter_filter]
    have hs_nat : ∑ t ∈ (range d).filter (· % 2 = 0), s t = ((range d).filter (· % 2 = 0)).card := by
      exact_mod_cast hsum_ev
    omega
  change E0.card = E2.card; omega

/-- Unified residue-density exclusion criterion for any gap `d > 0`:
if some residue `a` with `s a = 2` leaves `m` allowed distance classes `D mod d`
satisfying `m = 0` or `(d - k) * m < 2 * (d - k) + m` (where `k = #{s = 0}`),
no such two-omission configuration can exist. -/
theorem two_omissions_residue_exclusion {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (_hlt : c < e)
    {H : ℕ} {s : ℕ → ℕ}
    (hd : 0 < (e - c).toNat)
    (hs_le : ∀ t, s t ≤ 2)
    (hrig0 : ∀ x ≥ H, s (x % (e - c).toNat) = 0 →
      ¬ (x + (-c).toNat < r x + c.toNat) ∧
      ¬ (∃ i, i + (-c).toNat < r i + c.toNat ∧ r i + c.toNat = x + (-c).toNat) ∧
      ¬ (∃ i, i + (-c).toNat < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + 2 * (-c).toNat + i))
    (hrig2 : ∀ x ≥ H, s (x % (e - c).toNat) = 2 →
      (x + (-c).toNat < r x + c.toNat) ∧
      ¬ (∃ i, i + (-c).toNat < r i + c.toNat ∧ r i + c.toNat = x + (-c).toNat) ∧
      (∃ i, i + (-c).toNat < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + 2 * (-c).toNat + i))
    (h10 : 10 * ((range (e - c).toNat).filter (fun t => s t = 0)).card < 3 * (e - c).toNat)
    (a0 : ℕ) (ha0 : a0 < (e - c).toNat) (hsa : s a0 = 2)
    (hcrit : let d := (e - c).toNat
      let k := ((range d).filter (fun t => s t = 0)).card
      let RD := (range d).filter (fun D =>
        s ((a0 + d - D) % d) = 1 ∧ s ((a0 + 2 * d - (2 * D) % d) % d) ≠ 0)
      RD.card = 0 ∨ (d - k) * RD.card < 2 * (d - k) + RD.card) : False := by
  let J := (-c).toNat
  let C := c.toNat
  let d := (e - c).toNat
  let U (i : ℕ) := i + J < r i + C
  let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
  let k := ((range d).filter (fun t => s t = 0)).card
  let Rx := (range d).filter (fun t => s t ≠ 0)
  let RD := (range d).filter (fun D =>
    s ((a0 + d - D) % d) = 1 ∧ s ((a0 + 2 * d - (2 * D) % d) % d) ≠ 0)
  have hRx_card : Rx.card = d - k := by
    have hsub : (range d).filter (fun t => s t = 0) ⊆ range d := filter_subset _ _
    have hsd : range d \ (range d).filter (fun t => s t = 0) = Rx := by
      ext t; simp only [Rx, mem_sdiff, mem_filter, mem_range]; omega
    have h := card_sdiff_add_card_eq_card hsub
    rw [hsd, card_range] at h
    change Rx.card + k = d at h; omega
  have hRx_pos : 0 < Rx.card := by
    have h10d : 10 * k < 3 * d := h10
    rw [hRx_card]; omega
  let Q := H + d
  let MaxR := (range Q).sup r
  let T := a0 + d * (2 * (MaxR + C) + H + 1)
  have hT_mod : T % d = a0 := by
    dsimp [T]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
  have hpre (i : ℕ) : ∃ x, U x ∧ 2 * (r x + C) = T + d * i + 2 * J + x := by
    have hge : H ≤ T + d * i := by dsimp [T]; nlinarith
    have hmod : (T + d * i) % d = a0 := by
      rw [Nat.add_mul_mod_self_left, hT_mod]
    exact (hrig2 (T + d * i) hge (by rw [hmod, hsa])).2.2
  choose x hx using hpre
  let D (i : ℕ) := r (x i) + C - (x i + J)
  have heq (i : ℕ) : x i + 2 * D i = T + d * i := by
    have := hx i; dsimp [D]; omega
  have xi : Function.Injective x := by
    intro i j e
    have h1 := (hx i).2; rw [e] at h1
    have h2 := (hx j).2
    have heqT : T + d * i = T + d * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heqT)
  have di : Function.Injective D := by
    intro i j e
    have h1 := (hx i).1; have h2 := (hx j).1
    dsimp [U, D] at h1 h2 e
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  have hlarge (i : ℕ) : Q ≤ x i := by
    by_contra! hlt'
    have hle : r (x i) ≤ MaxR := le_sup (f := r) (mem_range.mpr hlt')
    have hxd := (hx i).2
    have hrx := (hr (x i)).1
    have hd1 : 1 ≤ d := hd
    dsimp [T] at hxd
    nlinarith
  have hx_mem (i : ℕ) : x i % d ∈ Rx := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), fun hs0 => ?_⟩
    have hl := hlarge i
    have hge : H ≤ x i := by dsimp [Q] at hl; omega
    exact (hrig0 (x i) hge hs0).1 (hx i).1
  have hM_mem (i : ℕ) : M (x i + D i) := ⟨x i, (hx i).1, by
    have := (hx i).1; dsimp [U, D] at *; omega⟩
  have hM_s1 (i : ℕ) : s ((x i + D i) % d) = 1 := by
    have hl := hlarge i
    have hxD_ge : H ≤ x i + D i := by dsimp [Q] at hl; omega
    have hs_le' := hs_le ((x i + D i) % d)
    rcases (show s ((x i + D i) % d) = 0 ∨ s ((x i + D i) % d) = 1 ∨
        s ((x i + D i) % d) = 2 by omega) with h0 | h1 | h2
    · exact ((hrig0 _ hxD_ge h0).2.1 (hM_mem i)).elim
    · exact h1
    · exact ((hrig2 _ hxD_ge h2).2.1 (hM_mem i)).elim
  have hD_mem (i : ℕ) : D i % d ∈ RD := by
    have hDm : D i % d < d := Nat.mod_lt _ hd
    have hsum_mod : (x i + 2 * D i) % d = a0 := by
      rw [heq, Nat.add_mul_mod_self_left, hT_mod]
    refine mem_filter.mpr ⟨mem_range.mpr hDm, ?_, ?_⟩
    · have hmod1 : (a0 + d - D i % d) % d = (x i + D i) % d := by
        let r1 := (x i + D i) % d
        have hr1 : r1 < d := Nat.mod_lt _ hd
        have hz : (r1 + D i % d) % d = a0 := by
          dsimp [r1]
          rw [Nat.mod_add_mod, Nat.add_mod_mod, show x i + D i + D i = x i + 2 * D i by omega]
          exact hsum_mod
        rcases lt_or_ge (r1 + D i % d) d with hlt1 | hge1
        · rw [Nat.mod_eq_of_lt hlt1] at hz
          change (a0 + d - D i % d) % d = r1
          rw [show a0 + d - D i % d = r1 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr1]
        · rw [show r1 + D i % d = (r1 + D i % d - d) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hz
          change (a0 + d - D i % d) % d = r1
          rw [show a0 + d - D i % d = r1 by omega, Nat.mod_eq_of_lt hr1]
      rw [hmod1]; exact hM_s1 i
    · have hmod2 : (a0 + 2 * d - (2 * (D i % d)) % d) % d = x i % d := by
        let r2 := x i % d
        have hr2 : r2 < d := Nat.mod_lt _ hd
        let m2 := (2 * (D i % d)) % d
        have hm2 : m2 < d := Nat.mod_lt _ hd
        have hdiv := Nat.div_add_mod (D i) d
        have hz : (r2 + m2) % d = a0 := by
          dsimp [r2, m2]
          rw [Nat.mod_add_mod, Nat.add_mod_mod]
          have h2d : x i + 2 * D i = (x i + 2 * (D i % d)) + d * (2 * (D i / d)) := by
            linarith [hdiv]
          rw [h2d, Nat.add_mul_mod_self_left] at hsum_mod
          exact hsum_mod
        rcases lt_or_ge (r2 + m2) d with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at hz
          change (a0 + 2 * d - m2) % d = r2
          rw [show a0 + 2 * d - m2 = r2 + 2 * d by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hr2]
        · rw [show r2 + m2 = (r2 + m2 - d) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hz
          change (a0 + 2 * d - m2) % d = r2
          rw [show a0 + 2 * d - m2 = r2 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr2]
      rw [hmod2]
      exact (mem_filter.mp (hx_mem i)).2
  change RD.card = 0 ∨ (d - k) * RD.card < 2 * (d - k) + RD.card at hcrit
  rcases hcrit with hm0 | hm_lt
  · have := hD_mem 0
    rw [card_eq_zero.mp hm0] at this
    exact (notMem_empty _ this).elim
  have hm_pos : 0 < RD.card := card_pos.mpr ⟨D 0 % d, hD_mem 0⟩
  let m := RD.card
  let A := 2 * (d - k) + m - (d - k) * m
  have hA : 1 ≤ A := by dsimp [A, m]; omega
  let N := 2 * (d - k) * m * T + 6 * d * (d - k) * m + 10
  have hlowX := set_low_residue Rx d hd hRx_pos x xi hx_mem N
  have hlowD := set_low_residue RD d hd hm_pos D di hD_mem N
  rw [hRx_card] at hlowX
  change d * (N * (N - 1)) ≤ 2 * m * (∑ i ∈ range N, D i) + 2 * N * d * m at hlowD
  have hsum_eq : ∑ i ∈ range N, (x i + 2 * D i) = ∑ i ∈ range N, (T + d * i) :=
    sum_congr rfl (fun i _ => heq i)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at hsum_eq
  have htri : 2 * ∑ i ∈ range N, i = N * (N - 1) := by
    clear hlowX hlowD hsum_eq
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; cases n with | zero => simp | succ k => simp; ring
  have hmulX := Nat.mul_le_mul_left m hlowX
  have hmulD := Nat.mul_le_mul_left (2 * (d - k)) hlowD
  have hsum_comb : 2 * (d - k) * m * ((∑ i ∈ range N, x i) + 2 * ∑ i ∈ range N, D i) =
      2 * (d - k) * m * (N * T) + (d - k) * m * (d * (N * (N - 1))) := by
    rw [hsum_eq]; linear_combination (d - k) * m * d * htri
  have hle_comb : d * (2 * (d - k) + m) * (N * (N - 1)) ≤
      2 * (d - k) * m * ((∑ i ∈ range N, x i) + 2 * ∑ i ∈ range N, D i) +
      2 * N * d * (d - k) * m * 2 + 2 * N * d * m * (d - k) := by
    linarith only [hmulX, hmulD]
  have hgap_nat : d * A * (N * (N - 1)) ≤
      N * (2 * (d - k) * m * T + 6 * d * (d - k) * m) := by
    have hAe : 2 * (d - k) + m = (d - k) * m + A := by dsimp [A]; omega
    rw [hAe, mul_add, add_mul] at hle_comb
    linarith only [hle_comb, hsum_comb]
  have h1 : N * (N - 1) ≤ d * A * (N * (N - 1)) := Nat.le_mul_of_pos_left _ (by nlinarith)
  have hN1 : 2 * (d - k) * m * T + 6 * d * (d - k) * m < N - 1 := by dsimp [N]; omega
  have h2 : N * (2 * (d - k) * m * T + 6 * d * (d - k) * m) < N * (N - 1) :=
    Nat.mul_lt_mul_of_pos_left hN1 (by dsimp [N]; omega)
  omega

private lemma finite_gap_le6_card :
    ∀ d ∈ ({4, 5, 6} : Finset ℕ), ∀ a ∈ range d, ∀ b ∈ range d,
      a ≠ b → (d = 6 → a % 2 = b % 2) →
      ((range d).filter (fun D => D ≠ 0 ∧ (a + d - D) % d ≠ b ∧
        (a + 2 * d - (2 * D) % d) % d ≠ b)).card ≤ 2 := by
  decide

/-- Collapse of the residue signature to `s ≡ 1` and elimination of `¬U x ∧ ¬U (x + d)`
past `H` for ALL spacings `d ∈ {1, 2, 3, 4, 5, 6}`, with no monotonicity assumption on `r i - i`. -/
theorem two_omissions_gap_le6_s_eq_one {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e) (hgap : (e - c).toNat ≤ 6)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ H : ℕ, ∀ x ≥ H,
      (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = 1 ∧
      (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = 1 ∧
      ¬ (¬ U x ∧ ¬ U (x + d)) := by
  intro J C d U M Y
  obtain ⟨H, _, s, _, hd, _, hs_le, hs_per, _, h02, h10, hrig0, hrig2, hex, hstep, hMY, _, _, _, _⟩ :=
    two_omissions_residue_rigidity r hr c e hlt mc me
  change 0 < d at hd
  change ∀ t, s (t % d) = s t at hs_per
  change ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card at h02
  change 10 * ((range d).filter (fun t => s t = 0)).card < 3 * d at h10
  have hs0_zero : ((range d).filter (fun t => s t = 0)).card = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < ((range d).filter (fun t => s t = 0)).card := Nat.pos_of_ne_zero hk_ne
    have hd46 : d ∈ ({4, 5, 6} : Finset ℕ) := by
      have : 4 ≤ d := by omega
      simp only [mem_insert, mem_singleton]; omega
    have hk1 : ((range d).filter (fun t => s t = 0)).card = 1 := by omega
    have hk2 : ((range d).filter (fun t => s t = 2)).card = 1 := by omega
    obtain ⟨b0, hb0_mem⟩ := card_pos.mp hk_pos
    obtain ⟨a0, ha0_mem⟩ := card_pos.mp (by omega : 0 < ((range d).filter (fun t => s t = 2)).card)
    obtain ⟨hb0_lt, hsb0⟩ := mem_filter.mp hb0_mem
    obtain ⟨ha0_lt, hsa0⟩ := mem_filter.mp ha0_mem
    have ha0_r : a0 < d := mem_range.mp ha0_lt
    have hb0_r : b0 < d := mem_range.mp hb0_lt
    have hab : a0 ≠ b0 := by intro he; rw [he] at hsa0; omega
    have hpar6 : d = 6 → a0 % 2 = b0 % 2 := by
      intro hd6
      have hbal := two_omissions_parity_balance r hr c e hlt mc me hd hs_le hs_per hstep (by change 2 ∣ d; rw [hd6]; decide)
      change ((range d).filter (fun t => t % 2 = 0 ∧ s t = 0)).card =
        ((range d).filter (fun t => t % 2 = 0 ∧ s t = 2)).card at hbal
      by_cases hb0e : b0 % 2 = 0
      · have hb_ev : 0 < ((range d).filter (fun t => t % 2 = 0 ∧ s t = 0)).card :=
          card_pos.mpr ⟨b0, mem_filter.mpr ⟨hb0_lt, hb0e, hsb0⟩⟩
        rw [hbal] at hb_ev
        obtain ⟨a1, ha1⟩ := card_pos.mp hb_ev
        obtain ⟨ha1_lt, ha1e, hsa1⟩ := mem_filter.mp ha1
        have ha1_eq : a1 = a0 := by
          have hsub : ({a0, a1} : Finset ℕ) ⊆ (range d).filter (fun t => s t = 2) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have hc := card_le_card hsub
          by_contra hne; rw [card_pair (Ne.symm hne)] at hc; omega
        omega
      · by_contra hne
        have ha0e : a0 % 2 = 0 := by omega
        have ha_ev : 0 < ((range d).filter (fun t => t % 2 = 0 ∧ s t = 2)).card :=
          card_pos.mpr ⟨a0, mem_filter.mpr ⟨ha0_lt, ha0e, hsa0⟩⟩
        rw [← hbal] at ha_ev
        obtain ⟨b1, hb1⟩ := card_pos.mp ha_ev
        obtain ⟨hb1_lt, hb1e, hsb1⟩ := mem_filter.mp hb1
        have hb1_eq : b1 = b0 := by
          have hsub : ({b0, b1} : Finset ℕ) ⊆ (range d).filter (fun t => s t = 0) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have hc := card_le_card hsub
          by_contra hne'; rw [card_pair (Ne.symm hne')] at hc; omega
        omega
    let RD := (range d).filter (fun D =>
      s ((a0 + d - D) % d) = 1 ∧ s ((a0 + 2 * d - (2 * D) % d) % d) ≠ 0)
    have hRD_sub : RD ⊆ (range d).filter (fun D => D ≠ 0 ∧ (a0 + d - D) % d ≠ b0 ∧
        (a0 + 2 * d - (2 * D) % d) % d ≠ b0) := by
      intro D hD
      obtain ⟨hDr, hs1, hs2⟩ := mem_filter.mp hD
      have hDlt := mem_range.mp hDr
      refine mem_filter.mpr ⟨hDr, ?_, ?_, ?_⟩
      · intro h0; subst h0
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha0_r, hsa0] at hs1
        omega
      · intro hb; rw [hb, hsb0] at hs1; omega
      · intro hb; rw [hb, hsb0] at hs2; omega
    have hRD_le : RD.card ≤ 2 :=
      (card_le_card hRD_sub).trans (finite_gap_le6_card d hd46 a0 ha0_lt b0 hb0_lt hab hpar6)
    exact two_omissions_residue_exclusion r hr c e hlt hd hs_le hrig0 hrig2 h10 a0 ha0_r hsa0 (Or.inr (by
      change (d - ((range d).filter (fun t => s t = 0)).card) * RD.card <
        2 * (d - ((range d).filter (fun t => s t = 0)).card) + RD.card
      rw [hk1]
      have hd4 : 4 ≤ d := by omega
      rcases Nat.eq_zero_or_pos RD.card with h0 | hpos
      · rw [h0]; omega
      · nlinarith))
  have hs2_zero : ((range d).filter (fun t => s t = 2)).card = 0 := by omega
  have hs1 (t : ℕ) : s t = 1 := by
    have hm := Nat.mod_lt t hd
    rw [← hs_per t]
    have hle := hs_le (t % d)
    have hne0 : s (t % d) ≠ 0 := fun h0 => by
      have : 0 < ((range d).filter (fun u => s u = 0)).card :=
        card_pos.mpr ⟨t % d, mem_filter.mpr ⟨mem_range.mpr hm, h0⟩⟩
      omega
    have hne2 : s (t % d) ≠ 2 := fun h2 => by
      have : 0 < ((range d).filter (fun u => s u = 2)).card :=
        card_pos.mpr ⟨t % d, mem_filter.mpr ⟨mem_range.mpr hm, h2⟩⟩
      omega
    omega
  refine ⟨H, fun x hx => ?_⟩
  have h1 := hstep x hx
  have h2 := hMY x hx
  rw [hs1] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rintro ⟨hux, huxd⟩
  have he := hex x hx
  rw [if_neg hux] at he
  rw [if_neg huxd] at h1
  omega

private lemma flux_eq_F (r : ℕ → ℕ) (n : ℕ) :
    flux r 0 0 n = ∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 := by
  unfold flux term
  apply sum_congr rfl
  intro i _
  by_cases h : i < r i
  · simp only [if_pos h, add_zero]
    have h1 : i + (r i - i) = r i := by omega
    have h2 : i + 2 * (r i - i) = 2 * r i - i := by omega
    rw [h1, h2]
  · simp [h]

/-- Refute any surviving balanced, parity-balanced, residue-rigid two-omissions
structure for `v ≥ 1` (with `1 ≤ c` when `v = 1`, `1 ≤ e` when `v = 2`,
`s ≡ 1` and `¬(¬U x ∧ ¬U (x + d))` already proved for all `d ≤ 6`,
bounded tilt and positive integer flux at `0`). -/
def H1 : Prop := ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ c e : ℤ, c < e →
  (v = 1 → 1 ≤ c) → (v = 2 → 1 ≤ e) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let F (n : ℕ) : ℤ := ∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0
    let T (n : ℕ) : ℤ := (∑ i ∈ range n, if i < r i then
      (if r i < n then (1 : ℤ) else 0) + (if 2 * r i - i < n then 2 else 0) else 0) - n
    (∃ (H K : ℕ) (s : ℕ → ℕ) (q0 : ℤ),
      0 < d ∧ 1 ≤ q0 ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card ∧
      10 * ((range d).filter (fun t => s t = 0)).card < 3 * d ∧
      (2 ∣ d → ((range d).filter (fun t => t % 2 = 0 ∧ s t = 0)).card =
        ((range d).filter (fun t => t % 2 = 0 ∧ s t = 2)).card) ∧
      (d ≤ 6 → (∀ t, s t = 1) ∧ ∀ x ≥ H, ¬ (¬ U x ∧ ¬ U (x + d))) ∧
      (∀ x ≥ H, s (x % d) = 0 → ¬ U x ∧ ¬ M x ∧ ¬ Y x) ∧
      (∀ x ≥ H, s (x % d) = 2 → U x ∧ ¬ M x ∧ Y x) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |T n| ≤ K ∧ |F n - q0 * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(2 * ∑ i ∈ (range n).filter U, (n - i) : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤
          ε * n^2 + B * (n + 1))) →
    False

/-- Unified least-omission non-integrality test for every `v ≥ 1`:
if `c` is the unique omitted column of `v` (with `1 ≤ c` for `v = 1`),
then the zero-cut strictly-negative flux `F n` stays bounded away from `q * n`
for every integer `1 ≤ q` (and only `q = 2` need be tested when `v = 2` and `c < 0`). -/
def H2 : Prop := ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ c : ℤ, (∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) →
  (v = 1 → 1 ≤ c) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
    let F (n : ℕ) : ℤ := ∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0
    ∀ q : ℤ, 1 ≤ q → (v = 2 → c < 0 → q = 2) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H,
      ε * (n : ℝ) < |(F n : ℝ) - (q : ℝ) * (n : ℝ)|

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1.H2 := by
  intro h₁ h₂
  have all_cols (v : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c = v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hv0 : v = 0
      · subst v; exact all_zero_columns_Q
      have hv1 : 1 ≤ v := by omega
      obtain ⟨c0, d0, hpartial⟩ := all_but_two_Y v
      choose r hr using fun i => actual_left_rays i v
      have refute_two (a0 b0 : ℤ) (hlt : a0 < b0)
          (ma : ¬ ∃ n : ℕ, |a0| ≤ n ∧ V n a0 = v)
          (mb : ¬ ∃ n : ℕ, |b0| ≤ n ∧ V n b0 = v) : False := by
        have ha1 : v = 1 → 1 ≤ a0 := by
          intro hv; subst v; by_contra! hle
          exact ma (nonpositive_one_Y a0 (by omega))
        have hb2 : v = 2 → 1 ≤ b0 := by
          intro hv; subst v; by_contra! hle
          exact (two_nonpositive a0 b0 hlt (by omega)).elim ma mb
        obtain ⟨H, K, s, _, hd, _, hs_le, hs_per, hS_eq, h02, h10, hrig0, hrig2,
          hex, hstep, _, hUY, hMYc, _, hP⟩ :=
          two_omissions_residue_rigidity r hr a0 b0 hlt ma mb
        obtain ⟨q0, hq0, K0, hlines⟩ := two_lines hr a0 b0 hlt.ne ma mb
        let J := (-a0).toNat
        let C := a0.toNat
        let d := (b0 - a0).toNat
        have hpar : 2 ∣ d → ((range d).filter (fun t => t % 2 = 0 ∧ s t = 0)).card =
            ((range d).filter (fun t => t % 2 = 0 ∧ s t = 2)).card :=
          two_omissions_parity_balance r hr a0 b0 hlt ma mb hd hs_le hs_per hstep
        have hle6 : d ≤ 6 → (∀ t, s t = 1) ∧ ∀ x ≥ H, ¬ (¬ (x + J < r x + C) ∧ ¬ (x + d + J < r (x + d) + C)) := by
          intro hgap
          obtain ⟨H6, h6⟩ := two_omissions_gap_le6_s_eq_one r hr a0 b0 hlt hgap ma mb
          have hmul_d : H + H6 + 1 ≤ d * (H + H6 + 1) := Nat.le_mul_of_pos_left _ hd
          have hs1 : ∀ t, s t = 1 := by
            intro t
            let x0 := d * (H + H6 + 1) + t % d
            have hx0H : H ≤ x0 := by dsimp [x0]; omega
            have hx0H6 : H6 ≤ x0 := by dsimp [x0]; omega
            have hmod : x0 % d = t % d := by
              dsimp [x0]
              rw [Nat.mul_add_mod, Nat.mod_mod]
            have hst := hstep x0 hx0H
            have h6t := (h6 x0 hx0H6).1
            rw [← hs_per t, ← hmod]
            exact hst.symm.trans h6t
          refine ⟨hs1, fun x hx => ?_⟩
          rintro ⟨hux, huxd⟩
          have he := hex x hx
          have h1 := hstep x hx
          rw [hs1] at h1
          rw [if_neg hux] at he
          rw [if_neg huxd] at h1
          omega
        let K' := max K K0.natAbs
        have hK_le : (K : ℤ) ≤ K' := by exact_mod_cast le_max_left K K0.natAbs
        have hK0_le : K0 ≤ K' := by
          have h1 : K0 ≤ (K0.natAbs : ℤ) := Int.le_natAbs
          have h2 : (K0.natAbs : ℤ) ≤ K' := by exact_mod_cast le_max_right K K0.natAbs
          exact h1.trans h2
        exact h₁ v hv1 (fun w hw => ih w hw) a0 b0 hlt ha1 hb2 r hr
          ⟨H, K', s, q0, hd, hq0, hs_le, hs_per, hS_eq, h02, h10, hpar, hle6,
            hrig0, hrig2, hex, hstep,
            fun N => (hUY N).trans hK_le,
            fun N => (hMYc N).trans hK_le,
            fun n => ⟨(hlines n).1.trans hK0_le, by dsimp only; rw [← flux_eq_F r n]; exact (hlines n).2.trans hK0_le⟩,
            fun ε hε => by
              obtain ⟨B, hB, hb⟩ := hP ε hε
              exact ⟨B, hB, fun n => by simpa [Nat.cast_mul] using hb n⟩⟩
      intro c
      by_contra miss
      have covered (t : ℤ) (ht : t ≠ c) : ∃ n : ℕ, |t| ≤ n ∧ V n t = v := by
        by_cases htc : t = c0
        · by_contra absent
          rcases lt_or_gt_of_ne ht with hlt | hlt
          · exact refute_two t c hlt absent miss
          · exact refute_two c t hlt miss absent
        by_cases htd : t = d0
        · by_contra absent
          rcases lt_or_gt_of_ne ht with hlt | hlt
          · exact refute_two t c hlt absent miss
          · exact refute_two c t hlt miss absent
        exact hpartial t htc htd
      have hc1 : v = 1 → 1 ≤ c := by
        intro hv; subst v; by_contra! hle
        exact miss (nonpositive_one_Y c (by omega))
      obtain ⟨q, hq, hlim, _⟩ := integer_slope hr c miss
      have hq2 : v = 2 → c < 0 → q = 2 := by
        intro hv hc_neg
        subst v
        have hlim2 : Slope r 2 := by
          intro ε he
          have hmiss_neg (i : ℕ) : r i ≠ i + (-c).toNat := by
            intro e; exact miss (occurs_at_Y r hr c i (by omega))
          exact two_negative_limit hr (-c).toNat (by omega) hmiss_neg ε he
        exact unique_slope hlim hlim2
      obtain ⟨ε, he, hw⟩ := h₂ v hv1 (fun w hw' => ih w hw') c covered hc1 r hr q hq hq2
      obtain ⟨H, hH⟩ := hlim ε he
      obtain ⟨n, hn, hb⟩ := hw H
      dsimp only at hb
      rw [← flux_eq_F r n] at hb
      exact (hH n hn).not_gt hb
  refine ⟨fun c v _ => all_cols v c, fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
    fun s hs => (actual_left_diagonals s hs).2.2⟩

end Sec_Unified

end OMA.R_oeis_a286297_R1_H2_R2
