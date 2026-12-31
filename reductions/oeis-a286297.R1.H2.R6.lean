import OMAReductions.R_oeis_a286297_R1

-- Reduction oeis-a286297.R1.H2.R6 of the column-and-diagonal surjectivity core
-- Credit: @Magicalliuning (with parent lemmas from R1.H2.R1)
-- Liuning Peng with Antigravity (Gemini)

/-!
# Cesàro-average early bound and upper-slope-free two-sided `Φ`-energy reduction for ALL `v ≥ 1`

Strictly weakens BOTH hypotheses of `oeis-a286297.R1.H2.R4` and `oeis-a286297.R1.H2.R5`
simultaneously, unifying every value `v ≥ 1` via automatic least-omission selection:

1. **`H1` (Pure Cesàro-average one-sided early bound, zero pointwise bound!)**:
   For every `v ≥ 1` whose smaller values `w < v` cover every column, for the `v`-rays `r`:
   `∃ C : ℝ, ∀ s ≥ 2, ∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`.
   Generalizes `D_integral_tel` to `D_integral_tel_cesaro`, allowing arbitrary sparse early spikes
   while remaining 100% shift-free for every omitted column `c : ℤ`.

2. **`H2` (Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy)**:
   For every `v ≥ 1` whose smaller values cover every column, for `r`, `g₀`, `x` (`V (x g + g) (-g) = v`),
   `∀ ε > 0, ∀ M₁, ∃ M ≥ M₁`:
   `(∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2(r i - i))² / ((r i - i) * i))) +`
   `(∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`.
   Eliminates BOTH the worst-case upper slope `x(g) ≤ (1 + δ) √2 g` of `R5` AND the fixed numerical
   constant `1 / 20` of `R4` via a single universal two-sided pointwise bound (`phi_shift_free_two_sided`).

Both hypotheses `H1` and `H2` remain OPEN. Only the merged parent `OMAReductions.R_oeis_a286297_R1` is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R6
open Finset MeasureTheory intervalIntegral OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1
open scoped Classical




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
private theorem left_ray_surjective (f : ℕ → ℕ → ℕ)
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
private theorem right_ray_surjective (f : ℕ → ℕ → ℕ)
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


private theorem sqrt_flat {r s : ℕ} (h : s ≤ 2*r) : Nat.sqrt ((r*r+s : ℕ)) = r := by
  exact Nat.sqrt_add_eq r (by omega)

private theorem cell_flat {r s : ℕ} (h : s ≤ 2*r) : cell ((r*r+s : ℕ)) = (r,(s:ℤ)-r) := by
  rw [cell, sqrt_flat h]
  simp only [ Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, true_and]
  ring

private theorem unflat (i : ℕ) : ∃ r s, s ≤ 2*r ∧ (r*r+s : ℕ)=i := by
  let r := Nat.sqrt i
  have h₁ : r*r ≤ i := Nat.sqrt_le _
  have h₂ : i < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  let s := i-r*r
  have hi : (r*r+s : ℕ)=i := by dsimp [s]; omega
  refine ⟨r,s,?_,hi⟩
  nlinarith

private theorem fill_entries (n : ℕ) (e : (ℕ × ℤ) × ℕ) :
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

private theorem greedy_allowed (i : ℕ) :
    ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ a i := by
  classical
  change a i ∈ {v : ℕ | ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ v}
  apply Nat.sInf_mem
  let maximum := (fill i).toFinset.sup Prod.snd
  refine ⟨maximum+1,?_⟩
  intro e he _
  have h : e.2 ≤ maximum := Finset.le_sup (f:=Prod.snd) (List.mem_toFinset.mpr he)
  omega

private theorem previous_blocks {i k : ℕ} (h : k < a i) :
    ∃ j < i, a j=k ∧ Conflict (cell i) (cell j) := by
  have hn : ¬ (∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ k) := by
    intro ha
    have hle : a i ≤ k := Nat.sInf_le ha
    omega
  push Not at hn
  obtain ⟨e,he,hc,hk⟩ := hn
  obtain ⟨j,hj,rfl⟩ := (fill_entries i e).mp he
  exact ⟨j,hj,hk,hc⟩

private theorem flat_before {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (h : (t*t+u : ℕ) < (r*r+s : ℕ)) :
    t < r ∨ t=r ∧ u<s := by
  by_cases ht' : t=r
  · subst t
    right
    exact ⟨rfl,by omega⟩
  · left
    by_contra! hn
    have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

private theorem flat_lt_of_row {r s t u : ℕ} (hr : s ≤ 2*r) (h : r<t) : (r*r+s : ℕ) < (t*t+u : ℕ) := by
  have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

private theorem distinct_on_conflict {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hne : r≠t)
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

private theorem actual_left_injective {r t s : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t)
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

private theorem actual_left_rays (s : ℕ) (k : ℕ) : ∃ r, s ≤ 2*r ∧ a ((r*r+s : ℕ))=k := by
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

private theorem actual_left_diagonals (s : ℤ) (hs : 0 ≤ s) :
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


private theorem right_unique {r t q : ℕ} (hr : q ≤ 2*r) (ht : q ≤ 2*t)
    (he : a (r*r+(2*r-q)) = a (t*t+(2*t-q))) : r=t := by
  by_contra hne
  apply distinct_on_conflict (r:=r) (s:=2*r-q) (t:=t) (u:=2*t-q) ?_ ?_ hne ?_ he
  · omega
  · omega
  · right; right; left
    dsimp
    omega

private theorem right_previous {r q k : ℕ} (hr : q ≤ 2*r) (h : k < a (r*r+(2*r-q))) :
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

private theorem actual_right_diagonals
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

private theorem prefix_sum_with_excess (x : ℕ → ℕ) (hx : Function.Injective x) (n : ℕ) :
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

private theorem prefix_excess_bound (B : ℕ) (u v : ℕ → ℕ) (hu : Function.Injective u)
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

private theorem no_full_rows (B : ℕ) (c : ℕ → ℤ) (u v : ℕ → ℕ)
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

private theorem blank_rows (k B : ℕ) : ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k := by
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

private lemma row_inj_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma projection_inj_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (s t : ℕ)
    (h : s+r t=t+r s ∨ s+2*r t=t+2*r s) : s=t := by
  by_contra hn
  have he := (hr s).2.trans (hr t).2.symm
  apply distinct_on_conflict (hr s).1 (hr t).1 (by omega) _ he
  unfold Conflict
  dsimp
  omega

private lemma earlier_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma earlier_zero_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (n s : ℕ) (hs : s ≤ 2*n) (hne : n < r s) :
    ∃ t, (r t < n ∨ r t=n ∧ t < s) ∧
      (r t=n ∨ t+n=s+r t ∨ t+2*n=s+2*r t) := by
  exact earlier_Y r hr n s hs hne (Nat.zero_le _)

private lemma unbounded_drop_Q {r : ℕ → ℕ} (ri : Function.Injective r)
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
private lemma earlier_column_Q (r : ℕ → ℕ)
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

private lemma nonpositive_Q (r : ℕ → ℕ)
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
private lemma count_stream_Q (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ U : ℕ → ℕ, ∀ n i, i < U n ↔ f i < n := by
  have h (n : ℕ) : ∃ j, n ≤ f j := ⟨n,hf.id_le n⟩
  refine ⟨fun n => Nat.find (h n),fun n i => ?_⟩
  constructor
  · intro hi
    exact Nat.lt_of_not_ge (Nat.find_min (h n) hi)
  · intro hi
    by_contra! hle
    exact (hi.not_ge ((Nat.find_spec (h n)).trans (hf.monotone hle)))

private lemma count_unit_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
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

private lemma prefix_indicator_Q (B k : ℕ) (hk : k ≤ B) :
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

private lemma layers_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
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
private lemma cut_merge_Q {l v L V : ℕ → ℕ}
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

private lemma sum_bounded_head_Q (f g : ℕ → ℕ) (H B : ℕ) (hh : H ≤ B)
    (h : ∀ t, H ≤ t → f t ≤ g t) :
    (∑ t ∈ range B, f t) ≤ (∑ t ∈ range B, g t) + ∑ t ∈ range H, f t := by
  induction B,hh using Nat.le_induction with
  | base => omega
  | succ B hb ih =>
    rw [sum_range_succ, sum_range_succ g]
    have := h B hb
    omega

private lemma crowded_sum_Q {u l v U L V : ℕ → ℕ}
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

private lemma sparse_sum_Q {u l v U L V : ℕ → ℕ}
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

private lemma twice_tri_Q (n : ℕ) : 2*(∑ i ∈ range n, i)+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

private lemma stream_cost_Q (u : ℕ → ℕ) (n k : ℕ) :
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
private lemma stream_cases_Q {u l v U L V : ℕ → ℕ}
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

private lemma stream_gap_Q {u : ℕ → ℕ} (u' : StrictMono u)
    {a b : ℕ} (h : a ≤ b) : u a+b ≤ u b+a := by
  induction b,h using Nat.le_induction with
  | base => omega
  | succ b h ih => have := u' (by omega : b < b+1); omega

/-- B in the previous lemma rules out coincidences between v and l late
enough. The gap from v(i) to v(i+1) is h+2 with h=u(i+1)-u(i) ≥ 1.
At most h terms of l fit strictly between them, since their spacing is two
or more. -/
private lemma disjoint_bound_Q (u L : ℕ → ℕ) (u' : StrictMono u)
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

private lemma count_below_Q (m n : ℕ) : (∑ i ∈ range n, if i < m then (1:ℕ) else 0) ≤ m := by
  have h : (range n).filter (fun i => i < m) ⊆ range m :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_filter]
  simpa using card_le_card h

private lemma rectangle_Q (u : ℕ → ℕ) (C : ℕ)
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
private lemma set_low_Q (S : Finset ℕ) (N : ℕ) (hN : S.card=N) :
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
private lemma packing_Q (u g : ℕ → ℕ) (u' : StrictMono u) (gi : Function.Injective g)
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
private lemma shifted_Q (r a₀ : ℕ → ℕ)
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

private lemma sqrt_bounds_Q : (7:ℝ)/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

private lemma lower_quadratic_Q (s b d : ℝ) (hs : s^2 = 2) :
    s*(b+d)^2 ≤ s*b^2+s*d^2+b^2+2*d^2 := by
  have h := sq_nonneg (b-s*d)
  linear_combination h + d^2 * hs

private lemma rounded_quadratic_Q (s : ℝ) (hs : s^2 = 2)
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

private lemma upper_quadratic_Q (s : ℝ) (hs : s^2=2)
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

private lemma prefix_upper_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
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
private lemma crowded_Q (P : ℕ → ℝ) (h0 : P 0 = 0) (hP : ∀ n, 0 ≤ P n)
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

private lemma rect_lower_Q (P : ℕ → ℝ)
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
private lemma sparse_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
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
private lemma impossible_stream_Q (u : ℕ → ℕ) (u' : StrictMono u)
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

private lemma finite_band_Q (r : ℕ → ℕ)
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
private lemma missing_cover_Q (r a₀ u : ℕ → ℕ)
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

private lemma all_zero_columns_Q (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=0 := by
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
private lemma rounding_Y (n : ℕ) :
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
private lemma contradictory_Y (F : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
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

private lemma moment_Y (P Q R : ℕ → ℕ) (J M C : ℕ)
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

private lemma weight_full_Y (N : ℕ) : 2*(∑ s ∈ range N, (N-s)) = N*N+N := by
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

private lemma weight_cap_Y (S : Finset ℕ) (N : ℕ) :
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

private lemma positive_cap_Y (S D : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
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

private lemma cut_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (p a : ℕ) : (∑ i ∈ U (p+a), (p-i)) = ∑ i ∈ U p, (p-i) := by
  symm
  apply sum_subset
  · intro i hi
    exact (hu _ _).mpr ⟨(hu _ _ |>.mp hi).1.trans_le (Nat.le_add_right _ _),(hu _ _ |>.mp hi).2⟩
  intro i hi hn
  exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hn ((hu _ _).mpr ⟨h,((hu _ _).mp hi).2⟩)))

private lemma left_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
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

private lemma right_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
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

private lemma periodic_mass_Y (U : ℕ → Prop) (H q : ℕ) (hq : 0 < q)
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
private lemma principal_Y (A B C D : ℕ)
    (h : ∀ k : ℕ, A*k*k ≤ B*k*k+C*k+D) : A ≤ B := by
  by_contra! hn
  let k := C+D+2
  have hk : C+1 ≤ k := by dsimp [k]; omega
  have h₀ : D < k := by dsimp [k]; omega
  have h₁ := Nat.mul_le_mul_right k hk
  have h₂ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right k
    (show B+1 ≤ A by omega))
  nlinarith [h k]

private lemma equal_squares_Y (q m : ℕ) (hq : 0 < q)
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

private lemma irrational_Y (P Q R : ℕ → ℕ) (J C : ℕ)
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

private lemma weight_image_Y (U : ℕ → Prop) (f : ℕ → ℕ) (hf : ∀ s, s ≤ f s)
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

private lemma weight_exception_Y (E : Finset ℕ) (N : ℕ) :
    (∑ x ∈ range N, (if x ∈ E then N-x else 0)) ≤ E.card*N := by
  rw [← sum_filter]
  have h : (range N).filter (fun x => x ∈ E) ⊆ E := fun _ hi => (mem_filter.mp hi).2
  calc
    _ ≤ ∑ x ∈ E, (N-x) := sum_le_sum_of_subset h
    _ ≤ ∑ _x ∈ E, N := by apply sum_le_sum; intros; omega
    _ = _ := by simp

private lemma weight_bonus_Y (T : Finset ℕ) (N : ℕ) :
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

private lemma charge_Y (U : ℕ → Prop) (f : ℕ → ℕ) (D E T : Finset ℕ)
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
private lemma unsorted_Y (U : ℕ → Prop) (f g q : ℕ → ℕ) (J : ℕ)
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

private lemma resources_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma cover_Y {v : ℕ} (r : ℕ → ℕ)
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
private lemma exact_one_Y (r : ℕ → ℕ)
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
private lemma candidate_Y (r : ℕ → ℕ)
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
private lemma zero_delay_Y (j : ℕ) : ∃ z : ℕ,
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
private lemma one_collision_Y (r : ℕ → ℕ)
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

private lemma nonpositive_one_Y (c : ℤ) (hc : c ≤ 0) :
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

private lemma bounded_values_Y (f : ℕ → ℕ) (B : ℕ)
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

private lemma tail_cells_Y (J C v : ℕ) :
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

private lemma eventually_small_Y (P : ℕ → Prop) (B : ℕ)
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
private lemma exact_tail_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma narrow_band_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma shifted_tail_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma difference_Y (U L V : ℕ → ℕ) (H d : ℕ)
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
private lemma periodic_Y (U L V : ℕ → ℕ) (a b : ℕ) (ha : 0 < a) (hab : a < b)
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
private lemma aperiodic_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J) :
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (x+l+J < r (x+l)+C ↔ x+J < r x+C)) := by
  obtain ⟨B,hb⟩ := tail_cells_Y J C v
  refine (resources_Y r hr J C miss ∅ (range B) ∅ (notMem_empty _) (by simp) ?_).2
  intro x
  simp only [notMem_empty,if_false,add_zero]
  exact cover_Y r hr J C miss (range B) (fun t ht => hb t (by simpa using ht)) x

private lemma three_offsets_Y {v : ℕ} (r : ℕ → ℕ)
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

private lemma occurs_at_Y {v : ℕ} (r : ℕ → ℕ)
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
private lemma three_columns_Y (v : ℕ) (c d e : ℤ) (hcd : c < d) (hde : d < e) :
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
private lemma all_but_two_Y (v : ℕ) : ∃ c d : ℤ, ∀ t : ℤ, t ≠ c → t ≠ d →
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


section Sec_TwoOmissionsCore
open Diag

private lemma split_bound (G : ℕ → ℝ) (A : ℝ) (_ha : 0 ≤ A)
    (h : ∀ n : ℕ, 24 ≤ n → ∃ i j : ℕ, i + j ≤ n ∧ 3 * i ≤ 2 * n ∧ 3 * j ≤ 2 * n ∧
      |G n| ≤ |G i| + |G j| + A * n)
    (h0 : G 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |G n| ≤ ε * n^2 + B * n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * A / ε)
  let B := ∑ n ∈ range (K + 24), |G n|
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B, hb, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K + 24
    · by_cases hz : n = 0
      · simp [hz, h0]
      have h₁ : |G n| ≤ B :=
        single_le_sum (f := fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have h₂ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg he.le (sq_nonneg (n : ℝ))]
    obtain ⟨i, j, hij, hi, hj, hg⟩ := h n (by omega)
    have hn' : 3 * A ≤ ε * n := by
      have hp := (div_lt_iff₀ he).mp hK
      have hk : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    have hsum : (i : ℝ) + j ≤ n := by exact_mod_cast hij
    have hi' : 3 * (i : ℝ) ≤ 2 * n := by exact_mod_cast hi
    have hj' : 3 * (j : ℝ) ≤ 2 * n := by exact_mod_cast hj
    have hs : 3 * ((i : ℝ)^2 + j^2) ≤ 2 * (n : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) i),
        mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) n)]
    linarith [ih i (by omega), ih j (by omega), mul_le_mul_of_nonneg_left hs he.le,
      mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)]

private lemma sqrt_split (a d : ℝ) (h : 0 ≤ a - Real.sqrt 2 * d)
    (hh : a - Real.sqrt 2 * d ≤ 4) :
    Real.sqrt 2 / 2 * (2 * d)^2 + a^2 ≤ (Real.sqrt 2 - 1) * (a + 2 * d)^2 + 16 ∧
    Real.sqrt 2 / 2 * a^2 + 2 * d^2 ≤ (1 - Real.sqrt 2 / 2) * (a + 2 * d)^2 + 16 := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7 / 5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3 / 2 := sqrt_bounds_Q.2
  change 0 ≤ a - s * d at h
  change a - s * d ≤ 4 at hh
  have h₃ : (a - s * d)^2 ≤ 16 := by nlinarith
  change s / 2 * (2 * d)^2 + a^2 ≤ (s - 1) * (a + 2 * d)^2 + 16 ∧
    s / 2 * a^2 + 2 * d^2 ≤ (1 - s / 2) * (a + 2 * d)^2 + 16
  constructor
  · have hm : (2 - s) * (a - s * d)^2 ≤ 16 := by nlinarith [sq_nonneg (a - s * d)]
    linear_combination hm + (-2 * a * d - (2 - s) * d^2) * hs
  · have hm : (s - 1) * (a - s * d)^2 ≤ 16 := by nlinarith [sq_nonneg (a - s * d)]
    linear_combination hm + (2 * a * d - (s - 1) * d^2) * hs

/-- General-offset version of the quadratic projection asymptotic. -/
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

private lemma image_hinge (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i = t then n - t else 0)) =
      ∑ i ∈ (range n).filter U, (n - g i) := by
  refine le_antisymm (weight_image_Y U g hg gi n) ?_
  let F := (range n).filter U
  have hi : Set.InjOn g ↑F := gi.mono (fun _ h => (mem_filter.mp h).2)
  rw [← sum_image (f := fun t => n - t) hi, ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset (f := fun t => n - t)
    (show ((F.image g).filter (· < n)) ⊆ _ from ?_))
  · refine le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_))
    intro t ht h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' => h (mem_filter.mpr ⟨ht, h'⟩))
  · intro t h
    obtain ⟨hm, ht⟩ := mem_filter.mp h
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ht, i, (mem_filter.mp hi').2, rfl⟩

private lemma double_sum_eq_hinge (f : ℕ → ℕ) (n : ℕ) :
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

private lemma count_succ (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (f j : ℤ)) = (∑ j ∈ range n, (f j : ℤ)) + f n := by
  simp [sum_range_succ]

private lemma affine_tail (b : ℕ → ℤ) (H : ℕ) (h : ∀ x, H ≤ x → b x = 0) :
    ∃ q z : ℤ, ∀ n : ℕ, H ≤ n →
      (∑ x ∈ range n, b x * ((n - x : ℕ) : ℤ)) = q * n + z := by
  refine ⟨∑ x ∈ range H, b x, -(∑ x ∈ range H, b x * (x : ℤ)), fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn) (by
    intro i _ hi
    rw [h i (by simp at hi; omega), zero_mul]), sum_mul, ← sub_eq_add_neg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn), mul_sub]

/-- Exact tail for a single omitted column yields projection moments and positive slope. -/
private lemma single_omission_props {v : ℕ} (r : ℕ → ℕ)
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


end Sec_TwoOmissionsCore

section Sec_TriangleSlackCore
open Diag

section Sec_Elem

private noncomputable def s2 : ℝ := Real.sqrt 2
private noncomputable def u0 : ℝ := s2 - 1
private noncomputable def v0 : ℝ := 2 - s2

private lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma s2_pos : 0 < s2 := by unfold s2; positivity
private lemma s2_gt : (7 : ℝ) / 5 < s2 := sqrt_bounds_Q.1
private lemma s2_lt : s2 < 3 / 2 := sqrt_bounds_Q.2
private lemma u0_pos : 0 < u0 := by unfold u0; linarith [s2_gt]
private lemma v0_pos : 0 < v0 := by unfold v0; linarith [s2_lt]
private lemma u0_lt_one : u0 < 1 := by unfold u0; linarith [s2_lt]
private lemma v0_lt_one : v0 < 1 := by unfold v0; linarith [s2_gt]
private lemma u0_add_v0 : u0 + v0 = 1 := by unfold u0 v0; ring
private lemma v0_eq_s2_mul_u0 : v0 = s2 * u0 := by
  unfold u0 v0; nlinarith [s2_sq]
private lemma u0_sq_eq : u0 ^ 2 = 3 - 2 * s2 := by
  unfold u0; linear_combination s2_sq
private lemma v0_sq_eq : v0 ^ 2 = 6 - 4 * s2 := by
  unfold v0; linear_combination s2_sq
private lemma future_coeff_eq : u0 + u0 ^ 2 + 2 * v0 - v0 ^ 2 = s2 := by
  unfold u0 v0; ring
private lemma quad_cancel_1 : (v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_2 : u0 ^ 2 / (2 * s2) + v0 ^ 2 / 4 - v0 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_3 : 1 / (2 * s2) + v0 / 4 = 1 / 2 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold v0
  nlinarith [s2_sq]

/-- Nonnegative triangle slack `Δ(a, b) = max 0 a + max 0 b - max 0 (a + b)`. -/
private def tri (a b : ℝ) : ℝ := max 0 a + max 0 b - max 0 (a + b)

private lemma tri_nonneg (a b : ℝ) : 0 ≤ tri a b := by
  unfold tri
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]
  · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]

private lemma tri_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : tri a b = 0 := by
  unfold tri
  have hab : a + b ≤ 0 := by linarith
  simp [max_eq_left ha, max_eq_left hb, max_eq_left hab]

private lemma tri_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : tri a b = 0 := by
  unfold tri
  have hab : 0 ≤ a + b := by linarith
  simp [max_eq_right ha, max_eq_right hb, max_eq_right hab]

private lemma tri_eq_of_neg_pos {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a + b ≤ 0) :
    tri a b = b := by
  unfold tri
  simp [max_eq_left ha, max_eq_right hb, max_eq_left hab]

private lemma tri_le_height (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tri (a * t - x) (b * t - y) ≤ |b * x - a * y| / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  unfold tri
  rcases le_total 0 (a * t - x) with h1 | h1 <;>
    rcases le_total 0 (b * t - y) with h2 | h2 <;>
    rcases le_total 0 ((a * t - x) + (b * t - y)) with h3 | h3
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]
    have h4 : (a + b) * (-(b * t - y)) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]
    have h4 : (a + b) * (a * t - x) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
    have h4 : (a + b) * (-(a * t - x)) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]
    have h4 : (a + b) * (b * t - y) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith

private lemma tri_support_zero {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t ≤ min (x / a) (y / b) ∨ max (x / a) (y / b) ≤ t) :
    tri (a * t - x) (b * t - y) = 0 := by
  rcases h with hle | hge
  · have h1 : a * t ≤ x := (le_div_iff₀ ha).mp (hle.trans (min_le_left _ _)) |> fun h => by linarith
    have h2 : b * t ≤ y := (le_div_iff₀ hb).mp (hle.trans (min_le_right _ _)) |> fun h => by linarith
    exact tri_zero_of_nonpos (by linarith) (by linarith)
  · have h1 : x ≤ a * t := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hge) |> fun h => by linarith
    have h2 : y ≤ b * t := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hge) |> fun h => by linarith
    exact tri_zero_of_nonneg (by linarith) (by linarith)

/-- Exact grid-sum upper bound for a single triangle on `k * δ` (`k ∈ range M`). -/
private lemma grid_sum_tri_le (a b x y δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (k : ℕ) : Prop := L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R
  let S := (range M).filter P
  have hsum_eq : ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) =
      ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) := by
    rw [← sum_subset (filter_subset P (range M))]
    intro k hk hnot
    have hout : (k : ℝ) * δ ≤ L ∨ R ≤ (k : ℝ) * δ := by
      have hnp : ¬ (L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R) := fun hp => hnot (mem_filter.mpr ⟨hk, hp⟩)
      push Not at hnp
      rcases le_or_gt ((k : ℝ) * δ) L with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (hnp hgt)
    exact tri_support_zero ha hb hout
  have hcard : (S.card : ℝ) ≤ (R - L) / δ + 1 := by
    by_cases hne : S.Nonempty
    · let kmin := S.min' hne
      let kmax := S.max' hne
      have hmin_mem : kmin ∈ S := min'_mem S hne
      have hmax_mem : kmax ∈ S := max'_mem S hne
      have hsub : S ⊆ Icc kmin kmax := fun k hk =>
        mem_Icc.mpr ⟨min'_le S k hk, le_max' S k hk⟩
      have hcle : S.card ≤ kmax - kmin + 1 := by
        have := card_le_card hsub
        rw [Nat.card_Icc] at this
        have : kmin ≤ kmax := min'_le S kmax hmax_mem
        omega
      have hmin_p := (mem_filter.mp hmin_mem).2
      have hmax_p := (mem_filter.mp hmax_mem).2
      have hdiff : ((kmax - kmin : ℕ) : ℝ) * δ < R - L := by
        have hk : kmin ≤ kmax := min'_le S kmax hmax_mem
        rw [Nat.cast_sub hk]
        linarith [hmin_p.1, hmax_p.2]
      have hdiv : ((kmax - kmin : ℕ) : ℝ) ≤ (R - L) / δ :=
        le_of_lt ((lt_div_iff₀ hδ).mpr hdiff)
      have hcR : (S.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      have : 0 ≤ (R - L) / δ := div_nonneg (by rw [hRL]; positivity) hδ.le
      linarith
  have hbound : ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
    calc ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y)
        ≤ ∑ _k ∈ S, (|b * x - a * y| / (a + b)) :=
          sum_le_sum (fun k _ => tri_le_height a b x y (k * δ) ha hb)
      _ = (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
          rw [sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hH_nn : 0 ≤ |b * x - a * y| / (a + b) := by positivity
  have h1 : δ * ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) := by
    have := mul_le_mul_of_nonneg_right hcard hH_nn
    have := hbound.trans this
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  have h2 : δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) =
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
    rw [hRL]
    have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
    have hsum : a + b ≠ 0 := (by linarith : 0 < a + b).ne'
    have hsq : |b * x - a * y| * |b * x - a * y| = (b * x - a * y) ^ 2 := by
      rw [← sq, sq_abs]
    field_simp [hδ.ne', hab, hsum]
    nlinarith [hsq]
  linarith

/-- Norm lower bound in `ℤ[√2]` away from any strict half-integer multiple of `√2`. -/
private lemma norm_sqrt2_half_int (a b E : ℤ) :
    (1 : ℝ) / (2 * |2 * (a : ℝ) - (2 * b - 2 * E + 1) * s2|) ≤
      |((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2| := by
  let p : ℤ := 2 * a
  let q : ℤ := 2 * b - 2 * E + 1
  have hnorm_int : 2 ≤ |p ^ 2 - 2 * q ^ 2| := by
    have hp4 : p ^ 2 % 4 = 0 := by
      have : p ^ 2 = 4 * a ^ 2 := by dsimp [p]; ring
      omega
    have hq4 : (2 * q ^ 2) % 4 = 2 := by
      have : 2 * q ^ 2 = 4 * (2 * (b - E) ^ 2 + 2 * (b - E)) + 2 := by dsimp [q]; ring
      omega
    have hmod : (p ^ 2 - 2 * q ^ 2) % 4 = 2 := by omega
    by_contra! hlt
    have h1 : p ^ 2 - 2 * q ^ 2 = -1 ∨ p ^ 2 - 2 * q ^ 2 = 0 ∨ p ^ 2 - 2 * q ^ 2 = 1 := by
      have := abs_lt.mp hlt; omega
    rcases h1 with h | h | h <;> omega
  have hnorm_real : (2 : ℝ) ≤ |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| := by
    exact_mod_cast hnorm_int
  have hfac : ((p : ℝ) + (q : ℝ) * s2) * ((p : ℝ) - (q : ℝ) * s2) =
      (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 := by
    linear_combination -(q : ℝ) ^ 2 * s2_sq
  have habs_prod : |(p : ℝ) + (q : ℝ) * s2| * |(p : ℝ) - (q : ℝ) * s2| =
      |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
    rw [← abs_mul, hfac]
  have hconj_pos : 0 < |(p : ℝ) - (q : ℝ) * s2| := by
    by_contra! hle
    have h0 : |(p : ℝ) - (q : ℝ) * s2| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero] at habs_prod
    linarith
  have hrew : ((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2 =
      ((p : ℝ) + (q : ℝ) * s2) / 2 := by
    dsimp [p, q]; push_cast; ring
  have hconj_eq : 2 * (a : ℝ) - (2 * (b : ℝ) - 2 * (E : ℝ) + 1) * s2 =
      (p : ℝ) - (q : ℝ) * s2 := by
    dsimp [p, q]; push_cast; ring
  rw [hrew, hconj_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [habs_prod, hnorm_real]

/-- Exact bound for the complete-distance hinge sum `FJ(z) = ∑_{k=1}^{⌊z⌋} (z - k)`. -/
private noncomputable def FJ (z : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊z⌋₊, (z - (k : ℝ))

private lemma FJ_approx {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ FJ z - (z ^ 2 / 2 - z / 2) ∧ FJ z - (z ^ 2 / 2 - z / 2) ≤ 1 / 8 := by
  let m := ⌊z⌋₊
  let f := z - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hz)
  have hf1 : f < 1 := by
    have := Nat.lt_floor_add_one z
    dsimp [f, m]; linarith
  have hsum : FJ z = (m : ℝ) * z - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    unfold FJ
    change ∑ k ∈ Icc 1 m, (z - (k : ℝ)) = _
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have htri : ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      clear hf0 hf1
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih]
        push_cast; ring
    rw [htri]
  have hdiff : FJ z - (z ^ 2 / 2 - z / 2) = f * (1 - f) / 2 := by
    rw [hsum]
    have hz' : z = (m : ℝ) + f := by dsimp [f]; ring
    rw [hz']; ring
  rw [hdiff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (f - 1 / 2)]

private lemma FJ_eq_sum_range {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : ⌊z⌋₊ < N) :
    FJ z = ∑ k ∈ Ico 1 N, max 0 (z - (k : ℝ)) := by
  unfold FJ
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Ico 1 N := by
    intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    have hkle : (k : ℝ) ≤ z := by
      have h1 : (k : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
      exact h1.trans (Nat.floor_le hz)
    exact (max_eq_right (sub_nonneg.mpr hkle)).symm
  · intro k hk hnot
    have hkgt : ⌊z⌋₊ < k := by
      simp only [mem_Ico, mem_Icc] at hk hnot; omega
    have hkz : z < (k : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hkz.le)

/-- Future-mark contribution upper bound `f(j) ≤ √2 * t` (exact because `u₀² = v₀²/2`). -/
private lemma future_tri_le (t j : ℝ) (ht : 0 ≤ t) (hj : 0 ≤ j) :
    max 0 (u0 * t - j) + max 0 (u0 ^ 2 * t - j) +
      2 * max 0 (v0 * t - 2 * j) - max 0 (v0 ^ 2 * t - 2 * j) ≤ s2 * t := by
  have huv2 : v0 ^ 2 * t - 2 * j = 2 * (u0 ^ 2 * t - j) := by
    rw [u0_sq_eq, v0_sq_eq]; ring
  have h2max : max 0 (v0 ^ 2 * t - 2 * j) = 2 * max 0 (u0 ^ 2 * t - j) := by
    rw [huv2, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  rw [h2max]
  have hsum : u0 + 2 * v0 - u0 ^ 2 = s2 := by
    rw [u0_sq_eq]; unfold u0 v0; ring
  have hu2_nn : 0 ≤ u0 ^ 2 * t := mul_nonneg (sq_nonneg u0) ht
  rcases le_total j (u0 ^ 2 * t) with h1 | h1
  · have ha : 0 ≤ u0 * t - j := by
      have : u0 ^ 2 ≤ u0 := by nlinarith [u0_pos, u0_lt_one]
      nlinarith
    have hb : 0 ≤ v0 * t - 2 * j := by
      have : 2 * u0 ^ 2 ≤ v0 := by rw [u0_sq_eq]; unfold v0; linarith [s2_gt, s2_lt]
      nlinarith
    have hc : 0 ≤ u0 ^ 2 * t - j := by linarith
    rw [max_eq_right ha, max_eq_right hb, max_eq_right hc]
    nlinarith [hsum]
  · have hc : u0 ^ 2 * t - j ≤ 0 := by linarith
    rw [max_eq_left hc]
    rcases le_total (2 * j) (v0 * t) with h2 | h2
    · have hb : 0 ≤ v0 * t - 2 * j := by linarith
      have ha : max 0 (u0 * t - j) ≤ u0 * t - j := by
        have h' : 0 ≤ u0 * t - j := by
          have : v0 ≤ 2 * u0 := by unfold u0 v0; linarith [s2_gt]
          nlinarith
        rw [max_eq_right h']
      rw [max_eq_right hb]
      nlinarith [hsum, h1, ha]
    · have hb : v0 * t - 2 * j ≤ 0 := by linarith
      rw [max_eq_left hb]
      have ha : max 0 (u0 * t - j) ≤ u0 * t := by
        rcases le_total 0 (u0 * t - j) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; exact mul_nonneg u0_pos.le ht
      have hus : u0 ≤ s2 := by unfold u0; linarith
      nlinarith

end Sec_Elem

section Sec_Hsum

/-- Real-valued hinge sum of a subset `P ⊆ ℕ` evaluated at `t ≥ 0`. -/
private noncomputable def Hsum (P : ℕ → Prop) (t : ℝ) : ℝ :=
  ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))

private lemma filter_congr_dec {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    @Finset.filter α P (Classical.decPred P) s = s.filter P := by
  ext x; simp

private lemma Hsum_eq_sum_range_max (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ x ∈ (range N).filter P, max 0 (t - (x : ℝ)) := by
  unfold Hsum
  rw [filter_congr_dec]
  have hsub : (range (⌊t⌋₊ + 1)).filter P ⊆ (range N).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxle : (x : ℝ) ≤ t := by
      have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht)
    exact (max_eq_right (sub_nonneg.mpr hxle)).symm
  · intro x hx hnot
    have hxgt : ⌊t⌋₊ < x := by
      have hxP := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, hxP, and_true] at hnot
      omega
    have hxt : t < (x : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hxgt
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr hxt.le)

private lemma Hsum_nat (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    rw [Nat.cast_sub hxn.le]
  · intro x hx hnot
    have hxn : x = n := by
      have h1 := mem_range.mp (mem_filter.mp hx).1
      have h2 := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, h2, and_true] at hnot
      omega
    subst hxn; simp

private lemma Hsum_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (_ht : 0 ≤ t) :
    Hsum P t = Hsum P (⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsplit : ∀ x ∈ (range (⌊t⌋₊ + 1)).filter P,
      (t - (x : ℝ)) = ((⌊t⌋₊ : ℝ) - (x : ℝ)) + (t - (⌊t⌋₊ : ℝ)) := fun x _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

private lemma Hsum_subgradient (P : ℕ → Prop) [DecidablePred P] {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Hsum P t + (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) ≤ Hsum P x := by
  let N := max ⌊t⌋₊ ⌊x⌋₊ + 1
  rw [Hsum_eq_sum_range_max P ht (N := N) (by dsimp [N]; omega),
      Hsum_eq_sum_range_max P hx (N := N) (by dsimp [N]; omega)]
  have hcard : (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) =
      ∑ k ∈ (range N).filter P, if k ≤ ⌊t⌋₊ then (x - t) else 0 := by
    rw [← sum_filter]
    have heq : ((range N).filter P).filter (fun k => k ≤ ⌊t⌋₊) = (range (⌊t⌋₊ + 1)).filter P := by
      ext k; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hP⟩, hk⟩; exact ⟨by omega, hP⟩
      · rintro ⟨hk, hP⟩; exact ⟨⟨by omega, hP⟩, by omega⟩
    rw [heq, sum_const, nsmul_eq_mul]
  rw [hcard, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ ⌊t⌋₊
  · rw [if_pos hk]
    have hkt : (k : ℝ) ≤ t := (Nat.cast_le.mpr hk).trans (Nat.floor_le ht)
    rw [max_eq_right (sub_nonneg.mpr hkt)]
    linarith [le_max_right (0 : ℝ) (x - (k : ℝ))]
  · rw [if_neg hk, add_zero]
    have htk : t < (k : ℝ) := by
      have : (⌊t⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ k by omega)
      linarith [Nat.lt_floor_add_one t]
    rw [max_eq_left (sub_nonpos.mpr htk.le)]
    exact le_max_left 0 _

private lemma Hsum_shift_diff (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t ∧
    Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
  have htd : 0 ≤ t + (d : ℝ) := by positivity
  have hlo : (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t := by
    have := Hsum_subgradient P ht htd
    linarith
  have hhi : Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
    have hsub := Hsum_subgradient P htd ht
    have hfl : ⌊t + (d : ℝ)⌋₊ = ⌊t⌋₊ + d := Nat.floor_add_natCast ht d
    have hcard_diff : ((range (⌊t⌋₊ + d + 1)).filter P).card ≤
        ((range (⌊t⌋₊ + 1)).filter P).card + d := by
      have hss : (range (⌊t⌋₊ + d + 1)).filter P ⊆
          (range (⌊t⌋₊ + 1)).filter P ∪ Ico (⌊t⌋₊ + 1) (⌊t⌋₊ + d + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        have hklt := mem_range.mp hk1
        by_cases hle : k < ⌊t⌋₊ + 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hle, hk2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hklt⟩)
      have hc := (card_le_card hss).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc; omega
    have hcR : (((range (⌊t + (d : ℝ)⌋₊ + 1)).filter P).card : ℝ) ≤
        (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) := by
      rw [hfl]; exact_mod_cast hcard_diff
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact ⟨hlo, hhi⟩

private lemma Hsum_nonneg (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Hsum P t := by
  unfold Hsum
  apply sum_nonneg
  intro x hx
  have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
  linarith [(Nat.cast_le.mpr h1).trans (Nat.floor_le ht)]

private lemma Hsum_le_sq (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : Hsum P t ≤ t * (t + 1) := by
  unfold Hsum
  calc ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))
      ≤ ∑ _x ∈ (range (⌊t⌋₊ + 1)).filter P, t :=
        sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
    _ = (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
    _ ≤ (t + 1) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        push_cast; linarith [Nat.floor_le ht]
    _ = t * (t + 1) := by ring

private lemma Hsum_nat_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P ((n + 1 : ℕ) : ℝ) = Hsum P (n : ℝ) + (((range (n + 1)).filter P).card : ℝ) := by
  rw [Hsum_nat, Hsum_nat]
  have h1 : ∑ x ∈ (range (n + 1)).filter P, ((n + 1 - x : ℕ) : ℝ) =
      ∑ x ∈ (range (n + 1)).filter P, (((n - x : ℕ) : ℝ) + 1) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x ≤ n := by have := mem_range.mp (mem_filter.mp hx).1; omega
    have hsub : n + 1 - x = (n - x) + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  intro x hx hnot
  have hxn : x = n := by
    have h1 := mem_range.mp (mem_filter.mp hx).1
    have h2 := (mem_filter.mp hx).2
    simp only [mem_filter, mem_range, h2, and_true] at hnot; omega
  subst hxn; simp

end Sec_Hsum

private lemma Hsum_image_eq (U P : ℕ → Prop) [DecidablePred U] [DecidablePred P] (f : ℕ → ℕ)
    (hge : ∀ i, U i → i ≤ f i)
    (hinj : ∀ i1 i2, U i1 → U i2 → f i1 = f i2 → i1 = i2)
    (hiff : ∀ x, P x ↔ ∃ i, U i ∧ f i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) := by
  rw [Hsum_eq_sum_range_max P ht hN]
  let Q (i : ℕ) : Prop := f i < N
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) =
      ∑ i ∈ S1, max 0 (t - (f i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hfi : N ≤ f i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have htlt : t < (f i : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ f i by omega)
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr htlt.le)
  rw [hsplit]
  symm
  refine sum_nbij f ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiU, hfi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hfi, (hiff (f i)).mpr ⟨i, (mem_filter.mp hiU).2, rfl⟩⟩
  · intro i1 hi1 i2 hi2 he
    exact hinj i1 i2 (mem_filter.mp (mem_filter.mp hi1).1).2 (mem_filter.mp (mem_filter.mp hi2).1).2 he
  · intro x hx
    obtain ⟨hxr, hPx⟩ := mem_filter.mp hx
    obtain ⟨i, hiU, hfi⟩ := (hiff x).mp hPx
    have hxN := mem_range.mp hxr
    have hfiN : f i < N := by rw [hfi]; exact hxN
    have hiN : i < N := lt_of_le_of_lt (hge i hiU) hfiN
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hiN, hiU⟩, hfiN⟩, hfi⟩
  · intro i _; rfl

/-- Reindex `FJ z` as a sum over `(range N).filter U` via a bijection `j : U → ℕ₊` with inverse `invJ`. -/
private lemma FJ_eq_sum_U (U : ℕ → Prop) [DecidablePred U] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    {t z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    FJ z = ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) := by
  have hfl : ⌊z⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hzt
  rw [FJ_eq_sum_range hz (N := ⌊t⌋₊ + 2) (by omega)]
  let Q (i : ℕ) : Prop := j i < ⌊t⌋₊ + 2
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) =
      ∑ i ∈ S1, max 0 (z - (j i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hge : ⌊t⌋₊ + 2 ≤ j i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have hzlt : z < (j i : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (j i : ℝ) := by exact_mod_cast (show ⌊z⌋₊ + 1 ≤ j i by omega)
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hzlt.le)
  rw [hsplit]
  refine sum_nbij invJ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hi := hinv k hk1
    have hsup : invJ k ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
      le_sup (f := invJ) (mem_Icc.mpr ⟨hk1, by omega⟩)
    have hNlt : invJ k < N := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hNlt, hi.1⟩, by dsimp [Q]; omega⟩
  · intro k1 hk1 k2 hk2 he
    have h1 := hinv k1 (mem_Ico.mp hk1).1
    have h2 := hinv k2 (mem_Ico.mp hk2).1
    rw [← h1.2, ← h2.2, he]
  · intro i hi
    obtain ⟨hiU, hilt⟩ := mem_filter.mp hi
    have hUi := (mem_filter.mp hiU).2
    have hj1 : 1 ≤ j i := hj_pos i hUi
    have hi' := hinv (j i) hj1
    exact ⟨j i, mem_Ico.mpr ⟨hj1, hilt⟩, hj_inj _ _ hi'.1 hUi hi'.2⟩
  · intro k hk
    rw [(hinv k (mem_Ico.mp hk).1).2]

/-- Exact `CA` and `CB` identities for opaque predicates `U, M, Y` and bijection `j : U → ℕ₊`. -/
private lemma CA_sum_identity (U M : ℕ → Prop) [DecidablePred U] [DecidablePred M] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hM_inj : ∀ i1 i2, U i1 → U i2 → i1 + j i1 = i2 + j i2 → i1 = i2)
    (hM_iff : ∀ x, M x ↔ ∃ i, U i ∧ i + j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) =
      Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊v0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hvt) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  rw [Hsum_eq_sum_range_max U (mul_nonneg v0_pos.le ht) hN1,
      FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (mul_nonneg u0_pos.le ht) hut hN,
      Hsum_image_eq U M (fun i => i + j i) (fun _ _ => by omega) hM_inj hM_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (v0 * t - (i : ℝ)) + (u0 * t - (j i : ℝ)) = t - ((i + j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]

private lemma CB_sum_identity (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hY_inj : ∀ i1 i2, U i1 → U i2 → i1 + 2 * j i1 = i2 + 2 * j i2 → i1 = i2)
    (hY_iff : ∀ x, Y x ↔ ∃ i, U i ∧ i + 2 * j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) =
      Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊u0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hut) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  have h2 : 2 * FJ (v0 * t / 2) = ∑ i ∈ (range N).filter U, max 0 (v0 * t - 2 * (j i : ℝ)) := by
    rw [FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num))
        (by linarith) hN, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]; congr 1; ring
  rw [Hsum_eq_sum_range_max U (mul_nonneg u0_pos.le ht) hN1, h2,
      Hsum_image_eq U Y (fun i => i + 2 * j i) (fun _ _ => by omega) hY_inj hY_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (u0 * t - (i : ℝ)) + (v0 * t - 2 * (j i : ℝ)) = t - ((i + 2 * j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]


end Sec_TriangleSlackCore

section Sec_LogCostAll
open Diag MeasureTheory intervalIntegral

section Sec_LogCostElem

/-- Exact logarithmic triangle cost `Φ(z) = log(1 + u0 * v0 * (z - 1)² / z)`. -/
private noncomputable def Phi (z : ℝ) : ℝ :=
  Real.log (1 + u0 * v0 * (z - 1) ^ 2 / z)

/-- Entropy constant `μ = - u0 * log u0 - v0 * log v0 ≈ 0.67836`. -/
private noncomputable def muLog : ℝ :=
  - u0 * Real.log u0 - v0 * Real.log v0

private lemma Phi_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Phi z := by
  unfold Phi
  apply Real.log_nonneg
  have h1 : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  linarith

private lemma s2_gt_1414 : (1414 / 1000 : ℝ) < s2 := by
  have hsq : ((1414 / 1000 : ℝ)) ^ 2 < s2 ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma s2_lt_1415 : s2 < (1415 / 1000 : ℝ) := by
  have hsq : s2 ^ 2 < ((1415 / 1000 : ℝ)) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma neg_log_u0_lt : - Real.log u0 < 89 / 100 := by
  have h1 : - Real.log u0 = Real.log (1 / u0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr u0_pos)]
  have hinv : 1 / u0 = s2 + 1 := by
    rw [div_eq_iff u0_pos.ne']; unfold u0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (89 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hnum : (2415 / 1000 : ℝ) < ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma neg_log_v0_lt : - Real.log v0 < 54 / 100 := by
  have h1 : - Real.log v0 = Real.log (1 / v0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr v0_pos)]
  have hinv : 1 / v0 = 1 + s2 / 2 := by
    rw [div_eq_iff v0_pos.ne']; unfold v0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (54 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hnum : (1708 / 1000 : ℝ) < ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma muLog_pos : 0 < muLog := by
  unfold muLog
  have hu : Real.log u0 < 0 := Real.log_neg u0_pos u0_lt_one
  have hv : Real.log v0 < 0 := Real.log_neg v0_pos v0_lt_one
  have := u0_pos; have := v0_pos
  nlinarith

private lemma muLog_div_s2_lt : muLog / s2 < 49 / 100 := by
  rw [div_lt_iff₀ s2_pos]
  have hu_ub : u0 < 415 / 1000 := by unfold u0; linarith [s2_lt_1415]
  have hv_ub : v0 < 586 / 1000 := by unfold v0; linarith [s2_gt_1414]
  have hu_log_pos : 0 < - Real.log u0 := by linarith [Real.log_neg u0_pos u0_lt_one]
  have hv_log_pos : 0 < - Real.log v0 := by linarith [Real.log_neg v0_pos v0_lt_one]
  have hmu : muLog < (415 / 1000 : ℝ) * (89 / 100) + (586 / 1000 : ℝ) * (54 / 100) := by
    unfold muLog
    have h1 : u0 * (- Real.log u0) < (415 / 1000 : ℝ) * (89 / 100) :=
      mul_lt_mul'' hu_ub neg_log_u0_lt u0_pos.le hu_log_pos.le
    have h2 : v0 * (- Real.log v0) < (586 / 1000 : ℝ) * (54 / 100) :=
      mul_lt_mul'' hv_ub neg_log_v0_lt v0_pos.le hv_log_pos.le
    linarith
  nlinarith [s2_gt_1414]

/-- Exact integral of a single triangle `(tri (a t - x) (b t - y)) / t²` over its support
`[x/a, y/b]` when `x/a ≤ y/b`. -/
private lemma tri_div_sq_integral_ordered {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / a ≤ y / b) :
    ∫ t in (x / a)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  have hp_pos : 0 < x / a := div_pos hx ha
  have hq_pos : 0 < y / b := div_pos hy hb
  have hm_pos : 0 < x + y := by linarith
  have hpm : x / a ≤ x + y := by
    rw [div_le_iff₀ ha]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hmq : x + y ≤ y / b := by
    rw [le_div_iff₀ hb]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hcont : ContinuousOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
      (Set.uIcc (x / a) (y / b)) := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri
      fun_prop
    · intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp_pos ht.1
      positivity
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x / a) (x + y) :=
    (hcont.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x + y) (y / b) :=
    (hcont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩) (Set.right_mem_uIcc))).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  -- Part 1: on `[x/a, x+y]`, `tri (a t - x) (b t - y) = a t - x`.
  have hpart1 : ∫ t in (x / a)..(x + y), tri (a * t - x) (b * t - y) / t ^ 2 =
      (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) := by
    have heq1 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (a * t - x) / t ^ 2) (Set.uIcc (x / a) (x + y)) := by
      intro t ht
      rw [Set.uIcc_of_le hpm] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp ht.1; linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp (ht.2.trans hmq); linarith
      have h3 : (a * t - x) + (b * t - y) ≤ 0 := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.2]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]; ring
    rw [integral_congr heq1]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => a * Real.log t + x / t)
      (f' := fun t : ℝ => (a * t - x) / t ^ 2) (a := x / a) (b := x + y)
      (fun t ht => by
        rw [Set.uIcc_of_le hpm] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hp_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => a * Real.log s) (a * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul a
        have hd2 : HasDerivAt (fun s : ℝ => x / s) (x * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul x
        exact (hd1.add hd2).congr_deriv (by field_simp [ht0]; ring))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hpm] at ht
        have := lt_of_lt_of_le hp_pos ht.1; positivity)
    rw [hftc]
    have hxa : x / (x / a) = a := by field_simp [ha.ne', hx.ne']
    rw [hxa]
  -- Part 2: on `[x+y, y/b]`, `tri (a t - x) (b t - y) = y - b t`.
  have hpart2 : ∫ t in (x + y)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      (- b - b * Real.log (y / b)) - (- y / (x + y) - b * Real.log (x + y)) := by
    have heq2 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (y - b * t) / t ^ 2) (Set.uIcc (x + y) (y / b)) := by
      intro t ht
      rw [Set.uIcc_of_le hmq] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp (hpm.trans ht.1); linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp ht.2; linarith
      have h3 : 0 ≤ (a * t - x) + (b * t - y) := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.1]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]; ring
    rw [integral_congr heq2]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => - y / t - b * Real.log t)
      (f' := fun t : ℝ => (y - b * t) / t ^ 2) (a := x + y) (b := y / b)
      (fun t ht => by
        rw [Set.uIcc_of_le hmq] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hm_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => - y / s) ((-y) * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul (-y)
        have hd2 : HasDerivAt (fun s : ℝ => b * Real.log s) (b * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul b
        exact (hd1.sub hd2).congr_deriv (by field_simp [ht0]))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hmq] at ht
        have := lt_of_lt_of_le hm_pos ht.1; positivity)
    rw [hftc]
    have hyb : - y / (y / b) = - b := by field_simp [hb.ne', hy.ne']
    rw [hyb]
  rw [hpart1, hpart2]
  have hxy_cancel : x / (x + y) - a + (-b - (- y / (x + y))) = 0 := by
    have hdiv : x / (x + y) - (-y / (x + y)) = 1 := by field_simp [hm_pos.ne']; ring
    linarith [hab, hdiv]
  have hlog_lhs : (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) +
      ((-b - b * Real.log (y / b)) - (-y / (x + y) - b * Real.log (x + y))) =
      Real.log (x + y) - a * Real.log (x / a) - b * Real.log (y / b) := by
    have h1 : a * Real.log (x + y) + b * Real.log (x + y) = Real.log (x + y) := by
      linear_combination Real.log (x + y) * hab
    linarith
  rw [hlog_lhs]
  have hz_pos : 0 < b * x / (a * y) := by positivity
  have harg : a * (b * x / (a * y)) + b = b * (x + y) / y := by
    field_simp [ha.ne', hy.ne']
  rw [harg, Real.log_div (by positivity) hy.ne', Real.log_mul hb.ne' hm_pos.ne',
      Real.log_div hx.ne' ha.ne', Real.log_div hy.ne' hb.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hb.ne' hx.ne', Real.log_mul ha.ne' hy.ne']
  linear_combination (Real.log b - Real.log y) * hab

/-- Exact upper bound on `∫_L^R tri(a t - x, b t - y) / t² dt` for ANY `0 < L ≤ R` and
ANY `x, y > 0` (`a + b = 1`). -/
private lemma tri_div_sq_integral_le {a b x y L R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, tri (a * t - x) (b * t - y) / t ^ 2 ≤
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  let p := min (x / a) (y / b)
  let q := max (x / a) (y / b)
  let L' := min L p
  let R' := max R q
  have hp_pos : 0 < p := lt_min (div_pos hx ha) (div_pos hy hb)
  have hL'_pos : 0 < L' := lt_min hL hp_pos
  have hpq : p ≤ q := min_le_max
  have hL'p : L' ≤ p := min_le_right _ _
  have hqR' : q ≤ R' := le_max_right _ _
  have hL'L : L' ≤ L := min_le_left _ _
  have hRR' : R ≤ R' := le_max_left _ _
  let f : ℝ → ℝ := fun t => tri (a * t - x) (b * t - y) / t ^ 2
  have hf_nn (t : ℝ) : 0 ≤ f t := div_nonneg (tri_nonneg _ _) (sq_nonneg _)
  have hf_cont : ContinuousOn f (Set.uIcc L' R') := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri; fun_prop
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      have := lt_of_lt_of_le hL'_pos ht.1; positivity
  have hint_full : IntervalIntegrable f volume L' R' := hf_cont.intervalIntegrable
  have hsub_int : ∫ t in L..R, f t ≤ ∫ t in L'..R', f t :=
    integral_mono_interval hL'L hLR hRR' (Filter.Eventually.of_forall hf_nn) hint_full
  have hf_zero_lo : ∀ t ∈ Set.uIcc L' p, f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hL'p] at ht
    have h1 : a * t - x ≤ 0 := by
      have : t ≤ x / a := ht.2.trans (min_le_left _ _)
      linarith [(le_div_iff₀ ha).mp this]
    have h2 : b * t - y ≤ 0 := by
      have : t ≤ y / b := ht.2.trans (min_le_right _ _)
      linarith [(le_div_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith)]; ring
  have hf_zero_hi : ∀ t ∈ Set.uIcc q R', f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hqR'] at ht
    have h1 : 0 ≤ a * t - x := by
      have : x / a ≤ t := (le_max_left _ _).trans ht.1
      linarith [(div_le_iff₀ ha).mp this]
    have h2 : 0 ≤ b * t - y := by
      have : y / b ≤ t := (le_max_right _ _).trans ht.1
      linarith [(div_le_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]; ring
  have hint1 : IntervalIntegrable f volume L' p :=
    (hf_cont.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable f volume p q :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩))).intervalIntegrable
  have hint3 : IntervalIntegrable f volume q R' :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩) Set.right_mem_uIcc)).intervalIntegrable
  have hfull_eq : ∫ t in L'..R', f t = ∫ t in p..q, f t := by
    rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
        ← integral_add_adjacent_intervals hint1 hint2]
    have h01 : ∫ t in L'..p, f t = 0 := by rw [integral_congr hf_zero_lo]; simp
    have h03 : ∫ t in q..R', f t = 0 := by rw [integral_congr hf_zero_hi]; simp
    linarith
  have hpq_eq : ∫ t in p..q, f t = Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
    rcases le_total (x / a) (y / b) with hle | hle
    · have hp : p = x / a := min_eq_left hle
      have hq : q = y / b := max_eq_right hle
      rw [hp, hq]
      exact tri_div_sq_integral_ordered ha hb hab hx hy hle
    · have hp : p = y / b := min_eq_right hle
      have hq : q = x / a := max_eq_left hle
      rw [hp, hq]
      have hswap : (fun t : ℝ => f t) = (fun t : ℝ => tri (b * t - y) (a * t - x) / t ^ 2) := by
        funext t; dsimp [f]; unfold tri; ring_nf
      rw [hswap, tri_div_sq_integral_ordered hb ha (by linarith) hy hx hle]
      have hz_pos : 0 < b * x / (a * y) := by positivity
      have hrec : a * y / (b * x) = (b * x / (a * y))⁻¹ := by field_simp
      rw [hrec, Real.log_inv]
      have harg : b * (b * x / (a * y))⁻¹ + a = (a * (b * x / (a * y)) + b) / (b * x / (a * y)) := by
        field_simp [hz_pos.ne']; ring
      rw [harg, Real.log_div (by positivity) hz_pos.ne']
      linear_combination Real.log (b * x / (a * y)) * hab
  exact hsub_int.trans (by rw [hfull_eq, hpq_eq])

/-- Combined exact `Φ`-cost integral bound for the two triangles of a mark `(x, h)`. -/
private lemma two_tri_div_sq_integral_le {x h L R : ℝ} (hx : 0 < x) (hh : 0 < h) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2 ≤
      Phi (x / (s2 * h)) := by
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hadd : (fun t : ℝ => (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2) =
      (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2 + tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) := by
    funext t; ring
  rw [hadd, integral_add hint1 hint2]
  have hb1 := tri_div_sq_integral_le v0_pos u0_pos (by linarith [u0_add_v0]) hx hh hL hLR
  have hb2 := tri_div_sq_integral_le u0_pos v0_pos u0_add_v0 hx (show 0 < 2 * h by linarith) hL hLR
  have hz1 : u0 * x / (v0 * h) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']
  have hz2 : v0 * x / (u0 * (2 * h)) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']; nlinarith [s2_sq]
  rw [hz1] at hb1; rw [hz2] at hb2
  let z := x / (s2 * h)
  have hz_pos : 0 < z := by dsimp [z]; have := s2_pos; positivity
  have hprod : (v0 * z + u0) * (u0 * z + v0) / z = 1 + u0 * v0 * (z - 1) ^ 2 / z := by
    have huv : u0 ^ 2 + v0 ^ 2 = 1 - 2 * u0 * v0 := by linear_combination (u0 + v0 + 1) * u0_add_v0
    field_simp [hz_pos.ne']
    nlinarith [huv]
  have hcomb : (Real.log (v0 * z + u0) - v0 * Real.log z) + (Real.log (u0 * z + v0) - u0 * Real.log z) = Phi z := by
    unfold Phi
    rw [← hprod, Real.log_div (by have := u0_pos; have := v0_pos; positivity) hz_pos.ne',
        Real.log_mul (by have := u0_pos; have := v0_pos; positivity) (by have := u0_pos; have := v0_pos; positivity)]
    linear_combination - Real.log z * u0_add_v0
  dsimp [z] at hcomb
  linarith

/-- Replacing a late label `x ≥ R` by `max R (s2 * h)` leaves both triangles unchanged on `[0, R]`. -/
private lemma two_tri_trunc_eq {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hh : 0 ≤ h) (hxR : R ≤ x) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) =
      tri (v0 * t - max R (s2 * h)) (u0 * t - h) + tri (u0 * t - max R (s2 * h)) (v0 * t - 2 * h) := by
  have hx' : R ≤ max R (s2 * h) := le_max_left _ _
  have hv1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have hv2 : v0 * t - max R (s2 * h) ≤ 0 := by nlinarith [v0_lt_one]
  have hu1 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have hu2 : u0 * t - max R (s2 * h) ≤ 0 := by nlinarith [u0_lt_one]
  have hs1 : (v0 * t - x) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - x) + (u0 * t - h) = t - x - h := by linear_combination t * u0_add_v0
    linarith
  have hs2 : (v0 * t - max R (s2 * h)) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - max R (s2 * h)) + (u0 * t - h) = t - max R (s2 * h) - h := by linear_combination t * u0_add_v0
    linarith
  have hs3 : (u0 * t - x) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - x) + (v0 * t - 2 * h) = t - x - 2 * h := by linear_combination t * u0_add_v0
    linarith
  have hs4 : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) = t - max R (s2 * h) - 2 * h := by linear_combination t * u0_add_v0
    linarith
  unfold tri
  rw [max_eq_left hv1, max_eq_left hv2, max_eq_left hu1, max_eq_left hu2,
      max_eq_left hs1, max_eq_left hs2, max_eq_left hs3, max_eq_left hs4]

/-- Marks with BOTH `x ≥ R` and `h ≥ R` contribute identically zero to both triangles on `[0, R]`. -/
private lemma two_tri_zero_of_ge {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hx : R ≤ x) (hh : R ≤ h) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) = 0 := by
  have h1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have h2 : u0 * t - h ≤ 0 := by nlinarith [u0_lt_one]
  have h3 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have h4 : v0 * t - 2 * h ≤ 0 := by nlinarith [v0_lt_one]
  unfold tri
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith),
      max_eq_left h3, max_eq_left h4, max_eq_left (by linarith)]; ring

/-- `Hsum U` is continuous on `[0, R]` for any `R ≥ 0`. -/
private lemma Hsum_continuousOn (U : ℕ → Prop) [DecidablePred U] (R : ℝ) (_hR : 0 ≤ R) :
    ContinuousOn (Hsum U) (Set.Icc 0 R) := by
  have hcont : ContinuousOn (fun t : ℝ => ∑ x ∈ (range (⌊R⌋₊ + 1)).filter U, max 0 (t - (x : ℝ))) (Set.Icc 0 R) := by
    apply Continuous.continuousOn
    apply continuous_finsetSum; intro x _
    exact continuous_const.max (continuous_id.sub continuous_const)
  refine hcont.congr ?_
  intro t ht
  exact Hsum_eq_sum_range_max U ht.1 (Nat.lt_succ_of_le (Nat.floor_mono ht.2))

/-- Upper bound on `Hsum U s - s² / (2 √2)` from an early-count upper bound on `[0, N]`. -/
private lemma D_upper_of_cnt (U : ℕ → Prop) [DecidablePred U] (N A : ℝ) (_hN : 0 ≤ N) (_hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s := by
  let m : ℕ := ⌊s⌋₊
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hnat_ub (k : ℕ) (hk : (k : ℝ) ≤ N) :
      Hsum U (k : ℝ) ≤ (k : ℝ) ^ 2 / (2 * s2) + (A / s2 + 1) * (k : ℝ) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : Hsum U 0 = 0 := by
        simpa using Hsum_nat U 0
      rw [h0]; norm_num
    | succ k ih =>
      have hk1 : (k : ℝ) ≤ N := by push_cast at hk; linarith
      have hih := ih hk1
      rw [Hsum_nat_succ]
      have hc := hcnt (k : ℝ) (Nat.cast_nonneg k) hk1
      rw [Nat.floor_natCast] at hc
      have hstep : (k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * s2) := by
        push_cast
        have : ((k : ℝ) + 1) ^ 2 / (2 * s2) - ((k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2) = 1 / (2 * s2) := by
          field_simp [s2_pos.ne']; ring
        have : 0 ≤ 1 / (2 * s2) := by have := s2_pos; positivity
        linarith
      push_cast at hstep ⊢
      linarith
  have hm_ub := hnat_ub m (hm_le.trans hsN)
  have hdiff : Hsum U s = Hsum U (m : ℝ) + (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) := by
    rw [Hsum_eq_sum_range_max U hs0 (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max U (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter U, max 0 (s - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter U, (max 0 ((m : ℝ) - (x : ℝ)) + (s - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hcm : (((range (m + 1)).filter U).card : ℝ) ≤ (m : ℝ) / s2 + A / s2 + 1 := by
    simpa [Nat.floor_natCast] using hcnt (m : ℝ) (Nat.cast_nonneg m) (hm_le.trans hsN)
  have hfm_nn : 0 ≤ s - (m : ℝ) := sub_nonneg.mpr hm_le
  have hfm_lt : s - (m : ℝ) < 1 := by linarith [Nat.lt_floor_add_one s]
  have hmul : (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) ≤
      (s - (m : ℝ)) * ((m : ℝ) / s2 + A / s2 + 1) :=
    mul_le_mul_of_nonneg_left hcm hfm_nn
  have hquad : (m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2) ≤ s ^ 2 / (2 * s2) := by
    have : s ^ 2 / (2 * s2) - ((m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2)) =
        (s - (m : ℝ)) ^ 2 / (2 * s2) := by field_simp [s2_pos.ne']; ring
    have : 0 ≤ (s - (m : ℝ)) ^ 2 / (2 * s2) := by have := s2_pos; positivity
    linarith
  have hlin : (A / s2 + 1) * (m : ℝ) + (s - (m : ℝ)) * (A / s2 + 1) = (A / s2 + 1) * s := by ring
  nlinarith [hdiff, hm_ub, hmul, hquad, hlin, hs0]

/-- Exact change-of-variables telescoping bound for `∫_{H₁}^N (D(t) - D(u0 t) - D(v0 t)) / t² dt`. -/
private lemma D_integral_tel (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) :
    let D (t : ℝ) := Hsum U t - t ^ 2 / (2 * s2)
    ∫ t in H₁..N, (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 ≤
      (muLog / s2) * A + 2 * muLog + (2 * H₁ + 4) := by
  intro D
  have hN_nn : 0 ≤ N := by linarith
  have hD_cont : ContinuousOn D (Set.Icc 0 N) :=
    (Hsum_continuousOn U N hN_nn).sub ((continuous_pow 2).div_const _).continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ => D s / s ^ 2) (Set.Icc (u0 * H₁) N) := by
    refine ContinuousOn.div (hD_cont.mono (fun s hs => ⟨by nlinarith [u0_pos, hs.1], hs.2⟩))
      (continuous_pow 2).continuousOn ?_
    intro s hs; have : 0 < s := lt_of_lt_of_le (by nlinarith [u0_pos]) hs.1; positivity
  have hint_g {a b : ℝ} (ha : u0 * H₁ ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => D s / s ^ 2) volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable
  have hscale (c : ℝ) (hc : 0 < c) :
      ∫ t in H₁..N, D (c * t) / t ^ 2 = c * ∫ s in (c * H₁)..(c * N), D s / s ^ 2 := by
    have heq : (fun t : ℝ => D (c * t) / t ^ 2) = (fun t : ℝ => c ^ 2 * (D (c * t) / (c * t) ^ 2)) := by
      funext t; field_simp [hc.ne']
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s : ℝ => D s / s ^ 2) hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  have hiu := hscale u0 u0_pos
  have hiv := hscale v0 v0_pos
  have hint0 : IntervalIntegrable (fun t : ℝ => D t / t ^ 2) volume H₁ N :=
    hint_g (by nlinarith [u0_lt_one]) le_rfl hHN
  have hintu : IntervalIntegrable (fun t : ℝ => D (u0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [u0_pos, ht.1, hH₁], by nlinarith [u0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hintv : IntervalIntegrable (fun t : ℝ => D (v0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [v0_pos, ht.1, hH₁], by nlinarith [v0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hrew : (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) =
      (fun t : ℝ => D t / t ^ 2 - D (u0 * t) / t ^ 2 - D (v0 * t) / t ^ 2) := by
    funext t; ring
  rw [hrew, integral_sub (hint0.sub hintu) hintv, integral_sub hint0 hintu, hiu, hiv]
  -- Split `∫_{c H₁}^{c N} = ∫_{c H₁}^{H₁} + ∫_{H₁}^{N} - ∫_{c N}^{N}` via `integral_add_adjacent_intervals`!
  have hsplit_c (c : ℝ) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      ∫ s in (c * H₁)..(c * N), D s / s ^ 2 =
        (∫ s in (c * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) -
          (∫ s in (c * N)..N, D s / s ^ 2) := by
    have h1 := integral_add_adjacent_intervals (a := c * H₁) (b := H₁) (c := N)
      (hint_g (by nlinarith) (by linarith) (by nlinarith))
      (hint_g (by nlinarith [u0_lt_one]) le_rfl hHN)
    have h2 := integral_add_adjacent_intervals (a := c * H₁) (b := c * N) (c := N)
      (hint_g (by nlinarith) (by nlinarith [hc_le]) (by nlinarith [u0_pos, hc_ge]))
      (hint_g (by nlinarith [u0_pos, hc_ge, hHN]) le_rfl (by nlinarith [hc_le]))
    linarith
  rw [hsplit_c u0 le_rfl u0_lt_one.le,
      hsplit_c v0 (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le]
  have hcancel : (∫ s in H₁..N, D s / s ^ 2) -
      u0 * ((∫ s in (u0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (u0 * N)..N, D s / s ^ 2)) -
      v0 * ((∫ s in (v0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (v0 * N)..N, D s / s ^ 2)) =
      u0 * (∫ s in (u0 * N)..N, D s / s ^ 2) + v0 * (∫ s in (v0 * N)..N, D s / s ^ 2) -
      u0 * (∫ s in (u0 * H₁)..H₁, D s / s ^ 2) - v0 * (∫ s in (v0 * H₁)..H₁, D s / s ^ 2) := by
    linear_combination - (∫ s in H₁..N, D s / s ^ 2) * u0_add_v0
  rw [hcancel]
  -- Bound the two upper integrals `[c N, N]` using `D s ≤ (A / s2 + 2) * s`!
  have hup_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      c * (∫ s in (c * N)..N, D s / s ^ 2) ≤ (A / s2 + 2) * (- c * Real.log c) := by
    have hle : ∫ s in (c * N)..N, D s / s ^ 2 ≤ ∫ s in (c * N)..N, (A / s2 + 2) * s⁻¹ := by
      refine integral_mono_on (by nlinarith)
        (hint_g (by nlinarith [hc_ge, hHN]) le_rfl (by nlinarith))
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by nlinarith)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => (lt_of_lt_of_le (by nlinarith) hs.1).ne')))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hDu := D_upper_of_cnt U N A hN_nn hA hcnt hs_pos.le hs.2
      have h1 : D s / s ^ 2 ≤ ((A / s2 + 2) * s) / s ^ 2 :=
        div_le_div_of_nonneg_right hDu (sq_nonneg s)
      have h2 : ((A / s2 + 2) * s) / s ^ 2 = (A / s2 + 2) * s⁻¹ := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by nlinarith : 0 < c * N) (by linarith : 0 < N)] at hle
    have hlog : Real.log (N / (c * N)) = - Real.log c := by
      have hNpos : 0 < N := by linarith
      have : N / (c * N) = c⁻¹ := by field_simp [hc.ne', hNpos.ne']
      rw [this, Real.log_inv]
    rw [hlog] at hle
    have := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  -- Bound the two lower integrals `[c H₁, H₁]` using `- s² / (2 s2) ≤ D s` (since `Hsum U s ≥ 0`!)!
  have hlo_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      - (c * ∫ s in (c * H₁)..H₁, D s / s ^ 2) ≤ H₁ := by
    have hge : ∫ s in (c * H₁)..H₁, (- (1 / (2 * s2)) : ℝ) ≤ ∫ s in (c * H₁)..H₁, D s / s ^ 2 := by
      refine integral_mono_on (by nlinarith)
        intervalIntegrable_const
        (hint_g (by nlinarith) (by linarith) (by nlinarith))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hH_nn : 0 ≤ Hsum U s := Hsum_nonneg U hs_pos.le
      have hD_ge : - (s ^ 2 / (2 * s2)) ≤ D s := by dsimp [D]; linarith
      have h1 : (- (s ^ 2 / (2 * s2))) / s ^ 2 ≤ D s / s ^ 2 :=
        div_le_div_of_nonneg_right hD_ge (sq_nonneg s)
      have h2 : (- (s ^ 2 / (2 * s2))) / s ^ 2 = - (1 / (2 * s2)) := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    have h1 : c * ((H₁ - c * H₁) * (1 / (2 * s2))) ≤ H₁ := by
      have h12 : 1 / (2 * s2) ≤ 1 := by
        rw [div_le_one (by linarith [s2_pos])]; linarith [s2_gt]
      have hsub : 0 ≤ H₁ - c * H₁ := by nlinarith
      have hstep1 : (H₁ - c * H₁) * (1 / (2 * s2)) ≤ H₁ - c * H₁ := by nlinarith
      nlinarith
    linarith
  have hu_up := hup_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_up := hup_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hu_lo := hlo_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_lo := hlo_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hmu_eq : (A / s2 + 2) * (- u0 * Real.log u0) + (A / s2 + 2) * (- v0 * Real.log v0) =
      (muLog / s2) * A + 2 * muLog := by unfold muLog; ring
  linarith

end Sec_LogCostElem

section Sec_LogCostMain

/-- Real-valued exact-tail identity at ANY omitted column `c` for ALL real `t ≥ H₁`:
`Hsum U t - Hsum M t - Hsum Y t = q₀ * t + z₀`. -/
private lemma single_omission_real_line {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ (H₁ : ℕ) (q₀ z₀ : ℤ), 1 ≤ q₀ ∧ ∀ t : ℝ, (H₁ : ℝ) ≤ t →
      Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := by
  intro J C U M Y
  have miss (i : ℕ) : r i + C ≠ i + J := fun e =>
    mc (occurs_at_Y r hr c i (by dsimp [J, C] at e; omega))
  obtain ⟨H₁, q₀, z₀, hq₀, hex1, hline, _⟩ := single_omission_props r hr J C miss
  refine ⟨H₁, q₀, z₀, hq₀, fun t ht => ?_⟩
  have hnat (n : ℕ) (hn : H₁ ≤ n) :
      Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) = (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by
    have hl := hline n hn
    have hU : Hsum U (n : ℝ) = ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rfl
    have hM : Hsum M (n : ℝ) = ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hY : Hsum Y (n : ℝ) = ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hl' : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
        (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = q₀ * n + z₀ := by
      have hl_cast : 2 * (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          2 * (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
          2 * (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = 2 * q₀ * n + 2 * z₀ := by
        simpa only [U, M, Y, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hl
      linarith [hl_cast]
    have hlR : ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
        (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by exact_mod_cast hl'
    linarith
  let m : ℕ := ⌊t⌋₊
  have hm_ge : H₁ ≤ m := Nat.le_floor ht
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) H₁])
  have hlin_P (P : ℕ → Prop) [DecidablePred P] :
      Hsum P t = Hsum P (m : ℝ) + (t - (m : ℝ)) * (((range (m + 1)).filter P).card : ℝ) := by
    rw [Hsum_eq_sum_range_max P (by linarith [Nat.cast_nonneg (α := ℝ) H₁]) (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max P (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter P, max 0 (t - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter P, (max 0 ((m : ℝ) - (x : ℝ)) + (t - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hslope : (((range (m + 1)).filter U).card : ℝ) - (((range (m + 1)).filter M).card : ℝ) -
      (((range (m + 1)).filter Y).card : ℝ) = (q₀ : ℝ) := by
    have h0 := hnat m hm_ge
    have h1 := hnat (m + 1) (by omega)
    rw [Hsum_nat_succ, Hsum_nat_succ, Hsum_nat_succ] at h1
    push_cast at h1; linarith
  have h0 := hnat m hm_ge
  rw [hlin_P U, hlin_P M, hlin_P Y]
  nlinarith [h0, hslope]

/-- **UNCONDITIONAL LOGARITHMIC `Φ`-COST BOUND** at ANY least omitted column `c` for ANY value `v : ℕ`
(zero finite search, zero two-omission assumption, exact `O(1)` error!). -/
private theorem least_omission_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
            else 0) + K := by
  intro J C U h
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ h i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hle, hV⟩ := hleft (c - (k : ℤ)) (by omega)
      have habs := abs_le.mp hle
      let i : ℕ := (n + (c - (k : ℤ))).toNat
      have hi_int : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := by dsimp [i]; omega
      have hi_le : i ≤ 2 * n := by omega
      have hr_eq : r i = n := by
        have ha_eq : a (n * n + i) = v := by
          have hV' := hV; unfold V at hV'
          have heq : ((n : ℤ) ^ 2 + (n : ℤ) + (c - (k : ℤ))).toNat = n * n + i := by
            rw [sq]; omega
          rw [heq] at hV'; exact hV'
        exact actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      refine ⟨i, fun _ => ⟨?_, ?_⟩⟩
      · dsimp [U, J, C]; omega
      · dsimp [h, J, C]; omega
    · exact ⟨0, fun h1 => False.elim (hk h1)⟩
  choose invH hinvH using hsurj
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x + J
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
  have hM_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + h i₁ = i₂ + h i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U, h] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M x ↔ ∃ i, U i ∧ i + h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  have hY_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + 2 * h i₁ = i₂ + 2 * h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U, h] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  obtain ⟨H₁, q₀, z₀, hq₀, hline⟩ := single_omission_real_line r hr c mc
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  -- Pointwise master inequality on `[H₀, N]`:
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 ≤
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_H1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := by
      have : ⌊t⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono ht.2
      rwa [Nat.floor_natCast] at this
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U M h invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U Y h invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL : Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hcore : (1 / 2 : ℝ) * t + (z₀ : ℝ) ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, hq1, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  -- Integrate `hpt` over `[H₀, N]`:
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  -- Compute LHS integral exactly: `(1/2) * log(N / H₀) + z₀ * (1/H₀ - 1/N)`
  have hlhs_eval : (1 / 2 : ℝ) * Real.log (N : ℝ) - (1 / 2 : ℝ) * Real.log (H₀ : ℝ) - |(z₀ : ℝ)| ≤
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 := by
    have hrew : (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) =
        (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹ + (z₀ : ℝ) * t ^ (-2 : ℤ)) := by
      funext t; by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [zpow_neg, zpow_two]; field_simp [ht0]
    rw [hrew]
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    have hi2 : IntervalIntegrable (fun t : ℝ => (z₀ : ℝ) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)]
    have hlog : Real.log ((N : ℝ) / (H₀ : ℝ)) = Real.log (N : ℝ) - Real.log (H₀ : ℝ) :=
      Real.log_div hN_pos.ne' hH₀_pos.ne'
    have hinv_bd : (0 : ℝ) ≤ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ∧ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ 1 := by
      constructor
      · have := inv_anti₀ hH₀_pos hHN; linarith
      · have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
        have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        linarith
    have hz_eval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
        (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      norm_num [zpow_neg_one]; ring
    rw [hlog, hz_eval]
    have hab := abs_le.mp (le_refl |(z₀ : ℝ)|)
    nlinarith [hinv_bd.1, hinv_bd.2, hab.1, hab.2]
  -- Bound the `D` integral by `D_integral_tel`:
  have hD_bd := D_integral_tel U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  -- Bound the triangle sum integral term-by-term!
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
        else 0) + (if U 0 then 3 * (h 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    -- Any `i ∈ (range N_big).filter U \ Active` has `i ≥ N` and `h i > N`, hence zero integral!
    have hsplit : ∑ i ∈ (range N_big).filter U,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h i := by
        by_contra! hle
        have hh1 : 1 ≤ h i := hh_pos i hUi
        have hinv_eq : invH (h i) = i := hh_inj _ _ (hinvH (h i) hh1).1 hUi (hinvH (h i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) +
        (if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) := by
      have hUi : U i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤
            (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri
            rw [max_eq_right ha]
            have h1 : a + b ≤ max 0 (a + b) := le_max_right _ _
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) ≤ (h 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ)) ≤ 2 * (h 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤ (3 * (h 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h 0 : ℝ)) / t ^ 2 = (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) ≤
        if U 0 then 3 * (h 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Immediate refutation corollary: if under a least omitted column `c` for value `v`,
early counts satisfy `A ≤ (1 / 2) log N` (which is >2× weaker than `WideOnes` and >4× weaker
than `LRC07`) AND along infinitely many scales `N` the truncated `Φ`-cost sum satisfies
`≤ (1 / 4) log N`, we reach a contradiction. -/
private theorem least_omission_refuted_by_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (hsmall : ∀ N₁ : ℕ, ∃ N : ℕ, N₁ ≤ N ∧
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let h (i : ℕ) := r i + C - (i + J)
      (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
        (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + ((1 / 2 : ℝ) * Real.log (N : ℝ)) / s2 + 1) ∧
      (∀ invH : ℕ → ℕ, (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) →
        (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
          if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
        (1 / 4 : ℝ) * Real.log (N : ℝ))) :
    False := by
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  let N₁ : ℕ := max H₀ (Nat.ceil (Real.exp (200 * (|K| + 1))) + 2)
  obtain ⟨N, hN, hcnt, hphi⟩ := hsmall N₁
  have hN_ge0 : H₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : Real.exp (200 * (|K| + 1)) < (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (200 * (|K| + 1))) + 2 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Real.exp (200 * (|K| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_big : 200 * (|K| + 1) < Real.log (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hN_big
    rw [← Real.log_exp (200 * (|K| + 1))]
    exact Real.log_lt_log (Real.exp_pos _) hN_big
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith [abs_nonneg K]
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hcost := hlog N ((1 / 2 : ℝ) * Real.log (N : ℝ)) hN_ge0 hA_nn hcnt
  have hphi' := hphi invH hinvH
  have hmu := muLog_div_s2_lt
  have hK_le : K ≤ |K| := le_abs_self K
  nlinarith

end Sec_LogCostMain

end Sec_LogCostAll

section Sec_ShiftFreeElem

private lemma u0_mul_v0_lt_quarter : u0 * v0 < 1 / 4 := by
  have h1 : u0 * v0 = 3 * s2 - 4 := by
    unfold u0 v0; nlinarith [s2_sq]
  linarith [s2_lt_1415]

/-- Elementary bound `Phi z ≤ u0 * v0 * (z - 1)² / z` for all `z > 0`. -/
private lemma Phi_le_quad {z : ℝ} (hz : 0 < z) :
    Phi z ≤ u0 * v0 * (z - 1) ^ 2 / z := by
  unfold Phi
  have hnn : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u0 * v0 * (z - 1) ^ 2 / z by linarith)
  linarith

/-- Elementary `log x ≤ 4 √(√x)` for all `x > 0` (avoids `rpow`). -/
private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hsq1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsq1
  have hle := Real.log_le_sub_one_of_pos hsq2
  rw [Real.log_sqrt hsq1.le, Real.log_sqrt hx.le] at hle
  linarith

/-- Elementary `log² x ≤ 16 √x` for all `1 ≤ x`. -/
private lemma log_sq_le_16_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 := log_le_four_sqrt_sqrt hx0
  have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg (Real.sqrt x)]

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / k² ≤ 1 - 1 / max 1 M` (hence `≤ 1`). -/
private lemma sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 - 1 / ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
        push_cast; nlinarith
      linarith

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / (k √k) ≤ 2 - 2 / √(max 1 M)` (hence `≤ 2`). -/
private lemma sum_inv_mul_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 - 2 / Real.sqrt ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hsm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        push_cast at h1 ⊢; nlinarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
        have hnum : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
          field_simp [hsm_pos.ne', hsm1_pos.ne', hsum_pos.ne']
          linarith [hsq_diff]
        rw [hnum]
        have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by positivity
        have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1_pos.le
          have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hsm_le, hsm1_pos, hsq1]
          have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            linarith
          nlinarith [h1, h2, hsm_pos, hsm1_pos]
        rw [div_le_div_iff₀ (mul_pos hm1_pos hsm1_pos) hden_pos]
        linarith
      linarith

private lemma log_six_le_two : Real.log 6 ≤ 2 := by
  have h3 : Real.log 3 ≤ 6 / 5 := by
    have : (3 : ℝ) ≤ Real.exp (6 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h2 : Real.log 2 ≤ 4 / 5 := by
    have : (2 : ℝ) ≤ Real.exp (4 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end Sec_ShiftFreeElem

section Sec_CesaroHelpers

/-- `Phi` is monotone increasing on `[1, ∞)`, by `(b - 1)²/b - (a - 1)²/a = (b - a)(a b - 1)/(a b) ≥ 0`. -/
private lemma Phi_mono_ge_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Phi a ≤ Phi b := by
  unfold Phi
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have h1a : 0 < 1 + u0 * v0 * (a - 1) ^ 2 / a := by
    have : 0 ≤ u0 * v0 * (a - 1) ^ 2 / a := by positivity
    linarith
  apply Real.log_le_log h1a
  have hdiff : (b - 1) ^ 2 / b - (a - 1) ^ 2 / a = (b - a) * (a * b - 1) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) := by
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ a * b - 1 := by nlinarith
    positivity
  have hle : (a - 1) ^ 2 / a ≤ (b - 1) ^ 2 / b := by linarith
  have hmul : u0 * v0 * ((a - 1) ^ 2 / a) ≤ u0 * v0 * ((b - 1) ^ 2 / b) :=
    mul_le_mul_of_nonneg_left hle huv_nn
  have heq1 : u0 * v0 * (a - 1) ^ 2 / a = u0 * v0 * ((a - 1) ^ 2 / a) := by ring
  have heq2 : u0 * v0 * (b - 1) ^ 2 / b = u0 * v0 * ((b - 1) ^ 2 / b) := by ring
  linarith

/-- Truncation `z_cut(i, N)` never increases `Phi` relative to `i / (s2 * k)`. -/
private lemma Phi_zcut_le_Phi {i k : ℕ} {N : ℝ} (_hi : 1 ≤ i) (hk : 1 ≤ k) :
    Phi (min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ))) ≤
      Phi ((i : ℝ) / (s2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  by_cases hle : (i : ℝ) ≤ s2 * (k : ℝ)
  · have hmin : min (i : ℝ) (max N (s2 * (k : ℝ))) = (i : ℝ) :=
      min_eq_left (hle.trans (le_max_right _ _))
    rw [hmin]
  · push Not at hle
    have hge1 : 1 ≤ min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) := by
      rw [one_le_div hsk_pos]
      exact le_min hle.le (le_max_right _ _)
    have hle2 : min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) ≤ (i : ℝ) / (s2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsk_pos.le
    exact Phi_mono_ge_one hge1 hle2

/-- Universal two-sided shift-free pointwise `Φ`-bound for ALL `1 ≤ i`, ALL `k ≥ 20 * |c|`
(both early `i < √2 k` AND late `i > √2 k`, with ZERO upper-slope or pointwise early assumption!). -/
private lemma phi_shift_free_two_sided {k g i : ℕ} {c : ℤ}
    (hi : 1 ≤ i) (hg : 1 ≤ g) (hk_abs : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) +
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hk_pos_n : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hc_abs : |(c : ℝ)| = (c.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h20c : 20 * |(c : ℝ)| ≤ (k : ℝ) := by rw [hc_abs]; exact_mod_cast hk_abs
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have hneg := neg_le_abs (c : ℝ)
    linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have harg_eq : u0 * v0 * ((i : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 / ((i : ℝ) / (s2 * (k : ℝ))) =
      u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
    field_simp [hsk_pos.ne', hi_pos.ne', s2_pos.ne', hk_pos.ne']
  have hlog_nn : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg
    have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hshift : (i : ℝ) - s2 * (k : ℝ) = ((i : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  by_cases hsmall : |(i : ℝ) - s2 * (g : ℝ)| ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `|i - √2 k| ≤ 11 √2 |c|` and `i ≥ (9/20) √2 k`, giving `≤ 100 c² / k²`!
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ 11 * s2 * |(c : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith
    have hi_ge : (9 / 20 : ℝ) * (s2 * (k : ℝ)) ≤ (i : ℝ) := by
      have h1 := (abs_le.mp hdiff_le).1
      have h2 : 11 * s2 * |(c : ℝ)| ≤ (11 / 20 : ℝ) * (s2 * (k : ℝ)) := by nlinarith [s2_pos]
      linarith
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by nlinarith [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg (c : ℝ), s2_pos]) hdiff_le
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    have hden_ge : (9 / 10 : ℝ) * (k : ℝ) ^ 2 ≤ s2 * (k : ℝ) * (i : ℝ) := by
      have h1 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) ≤ s2 * (k : ℝ) * (i : ℝ) := by
        nlinarith [hsk_pos]
      have h2 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) = (9 / 10 : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith [s2_sq]
      linarith
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (sq_pos_of_pos hk_pos)]
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 61 * (c : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) - s2 * (k : ℝ)), sq_nonneg (c : ℝ)]
      have hc2_nn : 0 ≤ (c : ℝ) ^ 2 := sq_nonneg _
      have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      nlinarith
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith
  · -- Large deviation: `|i - √2 k| ≤ (11/10) |i - √2 g|` and `k ≥ (20/21) g`!
    push Not at hsmall
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ (11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith only [h1, hsmall]
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by linarith only [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg ((i : ℝ) - s2 * (g : ℝ))]) hdiff_le
      have h2 : ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 = (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      linarith only [h1, h2]
    have hsk_ge : (g : ℝ) ≤ s2 * (k : ℝ) := by
      have hgk : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
      nlinarith only [hgk, s2_gt, hg_pos]
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (mul_pos hg_pos hi_pos)]
      have hsq_nn : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := sq_nonneg _
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        have h1 : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * ((121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2) :=
          mul_le_mul huv_lt.le hsq_le (sq_nonneg _) (by norm_num)
        linarith only [h1, hsq_nn]
      have hden : (g : ℝ) * (i : ℝ) ≤ s2 * (k : ℝ) * (i : ℝ) :=
        mul_le_mul_of_nonneg_right hsk_ge hi_pos.le
      exact mul_le_mul hnum hden (mul_nonneg hg_pos.le hi_pos.le) hsq_nn
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith only [this]
      exact Real.log_le_log hpos (by linarith only [hfrac])
    have htail_nn : 0 ≤ 100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
    linarith only [hphi_le, htail_nn]

/-- Arithmetic progression upper bound: `∑_{k ∈ Icc 1 m} max 0 (s - √2 k) ≤ s² / (2 √2)` with ZERO error! -/
private lemma sum_max_sub_s2_le (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) ≤ s ^ 2 / (2 * s2) := by
  let m₀ : ℕ := min m ⌊s / s2⌋₊
  have hsub : ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
    have hsplit : Icc 1 m = Icc 1 m₀ ∪ Icc (m₀ + 1) m := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) m) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h1 : ∑ k ∈ Icc 1 m₀, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
      apply sum_congr rfl; intro k hk
      have hk_le : k ≤ ⌊s / s2⌋₊ := le_trans (mem_Icc.mp hk).2 (min_le_right _ _)
      have hkR : (k : ℝ) ≤ s / s2 := le_trans (by exact_mod_cast hk_le) (Nat.floor_le (div_nonneg hs s2_pos.le))
      have hsk : s2 * (k : ℝ) ≤ s := by
        have := (le_div_iff₀ s2_pos).mp hkR; linarith
      exact max_eq_right (by linarith)
    have h2 : ∑ k ∈ Icc (m₀ + 1) m, max 0 (s - s2 * (k : ℝ)) = 0 := by
      apply sum_eq_zero; intro k hk
      have hkm := mem_Icc.mp hk
      have hlt : ⌊s / s2⌋₊ < k := by dsimp [m₀] at hkm; omega
      have hgt : s / s2 < (k : ℝ) := (Nat.floor_lt (div_nonneg hs s2_pos.le)).mp hlt
      have hsk : s < s2 * (k : ℝ) := by
        have := (div_lt_iff₀ s2_pos).mp hgt; linarith
      exact max_eq_left (by linarith)
    rw [h1, h2, add_zero]
  rw [hsub]
  have hsum_k : (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2 := by
    have h1 : ∑ k ∈ Icc 1 m₀, k = ∑ k ∈ range (m₀ + 1), k := by
      have : range (m₀ + 1) = insert 0 (Icc 1 m₀) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), zero_add]
    have h2 : 2 * (∑ k ∈ range (m₀ + 1), k) = m₀ * (m₀ + 1) := by
      have := Finset.sum_range_id_mul_two (m₀ + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    have h3 : (2 : ℝ) * (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) := by
      have hcast : ((2 * ∑ k ∈ Icc 1 m₀, k : ℕ) : ℝ) = ((m₀ * (m₀ + 1) : ℕ) : ℝ) := by
        rw [h1, h2]
      push_cast at hcast; linarith
    linarith
  have heval : ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) =
      (m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, hsum_k]
    have hcard : ((m₀ + 1 - 1 : ℕ) : ℝ) = (m₀ : ℝ) := by simp
    rw [hcard]
  rw [heval]
  have hid : s ^ 2 / (2 * s2) - ((m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2)) =
      (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    field_simp [s2_pos.ne']
    nlinarith [s2_sq]
  have hnn : 0 ≤ (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    have := s2_pos; positivity
  linarith

/-- Pure shift-free Cesàro-average early bound implies the exact `D(s) ≤ (A / √2 + 2) * s` upper bound
needed by the FTC telescoping integral! -/
private lemma D_upper_from_cesaro {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ)) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
    ∀ (N : ℕ) (s : ℝ), 10 ≤ N → u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) →
      Hsum U s - s ^ 2 / (2 * s2) ≤ ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
  intro J C U K_ces N s hN10 hs_lo hs_hi
  let h (i : ℕ) : ℕ := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_ge2 : (2 : ℝ) ≤ s := by
    have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
    have hu0 : (4 / 10 : ℝ) < u0 := by unfold u0; linarith [s2_gt_1414]
    nlinarith
  have hs_nn : 0 ≤ s := by linarith
  let n : ℕ := ⌊s⌋₊ + 1
  have hn_gt : ⌊s⌋₊ < n := by dsimp [n]; omega
  have hn_ge2 : 2 ≤ n := by
    have : 2 ≤ ⌊s⌋₊ := Nat.le_floor hs_ge2
    dsimp [n]; omega
  have hn_le_s1 : (n : ℝ) ≤ s + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le hs_nn]
  have hn_le_2s : (n : ℝ) ≤ 2 * s := by linarith
  have hH_eq := Hsum_eq_sum_range_max U hs_nn hn_gt
  -- Split `max 0 (s - i) ≤ max 0 (s - √2 h i) + max 0 (√2 h i - i)`
  have hpt (i : ℕ) : max 0 (s - (i : ℝ)) ≤ max 0 (s - s2 * (h i : ℝ)) + max 0 (s2 * (h i : ℝ) - (i : ℝ)) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith only [le_max_right (0 : ℝ) (s - s2 * (h i : ℝ)), le_max_right (0 : ℝ) (s2 * (h i : ℝ) - (i : ℝ))])
  have hsum_split : Hsum U s ≤
      (∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))) +
      (∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ))) := by
    rw [hH_eq, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => hpt i)
  -- First sum `≤ s² / (2 √2)` via injectivity of `h` and `sum_max_sub_s2_le`!
  have hsum1 : ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ)) ≤ s ^ 2 / (2 * s2) := by
    let M : ℕ := ((range n).filter U).sup h
    have hsub : ((range n).filter U).image h ⊆ Icc 1 M := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨hh_pos i (mem_filter.mp hi).2, le_sup (f := h) hi⟩
    calc ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))
        = ∑ k ∈ ((range n).filter U).image h, max 0 (s - s2 * (k : ℝ)) := by
          rw [sum_image (fun i₁ hi₁ i₂ hi₂ heq =>
            hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq)]
      _ ≤ ∑ k ∈ Icc 1 M, max 0 (s - s2 * (k : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
      _ ≤ s ^ 2 / (2 * s2) := sum_max_sub_s2_le s hs_nn M
  -- Second sum: split `U` into `i < r i` (zero-cut) vs `r i ≤ i` (at most `C` elements with `h i ≤ C`)!
  let S_neg := (range n).filter (fun i => U i ∧ i < r i)
  let S_pos := (range n).filter (fun i => U i ∧ ¬ (i < r i))
  have hpart : (range n).filter U = S_neg ∪ S_pos := by
    ext i; simp only [S_neg, S_pos, mem_filter, mem_union]; tauto
  have hdisj : Disjoint S_neg S_pos := by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hS_neg_bd : ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
      s2 * |(c : ℝ)| * (n : ℝ) := by
    have hpt_n (i : ℕ) (hi : i ∈ S_neg) :
        max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
          max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)| := by
      have ⟨hUi, hilt⟩ := (mem_filter.mp hi).2
      have hhi : (h i : ℝ) = ((r i - i : ℕ) : ℝ) + (c : ℝ) := by
        have hint : ((h i : ℕ) : ℤ) = (((r i - i : ℕ) : ℤ)) + c := by
          dsimp [h, J, C, U] at hUi ⊢; omega
        exact_mod_cast hint
      rw [hhi]
      have hc_le : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      exact max_le (by linarith [le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
        (by nlinarith [s2_pos, le_max_right (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
    calc ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ i ∈ S_neg, (max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)|) :=
          sum_le_sum hpt_n
      _ = (∑ i ∈ S_neg, max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) + (S_neg.card : ℝ) * (s2 * |(c : ℝ)|) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
          (n : ℝ) * (s2 * |(c : ℝ)|) := by
          have hsub1 : S_neg ⊆ (range n).filter (fun i => i < r i) := fun i hi =>
            mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
          have hle1 := sum_le_sum_of_subset_of_nonneg hsub1 (fun i _ _ => le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)))
          have hcard : (S_neg.card : ℝ) ≤ (n : ℝ) := by
            have : S_neg.card ≤ (range n).card := card_le_card (filter_subset _ _)
            rw [card_range] at this; exact_mod_cast this
          have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hcard hnn
          linarith only [hle1, hmul]
      _ = _ := by ring
  have hS_pos_bd : ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) ^ 2 := by
    have hcard_le : S_pos.card ≤ C := by
      have himg : S_pos.image h ⊆ Icc 1 C := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
        refine mem_Icc.mpr ⟨hh_pos i hUi, ?_⟩
        dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have h1 := card_le_card himg
      rw [card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq =>
        hh_inj i₁ i₂ (mem_filter.mp hi₁).2.1 (mem_filter.mp hi₂).2.1 heq), Nat.card_Icc] at h1
      omega
    have hpt_p (i : ℕ) (hi : i ∈ S_pos) : max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) := by
      have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
      have hhiC : h i ≤ C := by dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have hhiR : (h i : ℝ) ≤ (C : ℝ) := by exact_mod_cast hhiC
      exact max_le (mul_nonneg s2_pos.le (Nat.cast_nonneg C)) (by nlinarith [s2_pos, Nat.cast_nonneg (α := ℝ) i])
    calc ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ _i ∈ S_pos, (s2 * (C : ℝ)) := sum_le_sum hpt_p
      _ = (S_pos.card : ℝ) * (s2 * (C : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C : ℝ) * (s2 * (C : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (mul_nonneg s2_pos.le (Nat.cast_nonneg C))
      _ = s2 * (C : ℝ) ^ 2 := by ring
  -- Combine with `hces n hn_ge2`
  have hces_n := hces n hn_ge2
  have hlog_n : Real.log (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogN_le_s : Real.log (N : ℝ) / s2 ≤ s := by
    have h1' : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 2 by positivity)
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hu0s2 : (1 / 2 : ℝ) < u0 * s2 := by
      have : u0 * s2 = 2 - s2 := by unfold u0; nlinarith [s2_sq]
      linarith [s2_lt]
    have hsu : u0 * (N : ℝ) * s2 ≤ s * s2 := mul_le_mul_of_nonneg_right hs_lo s2_pos.le
    rw [div_le_iff₀ s2_pos]
    nlinarith only [hsu, h1', hu0s2, hN_pos]
  have hsum2 : ∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
    rw [hpart, sum_union hdisj]
    have h1 : (Real.log (n : ℝ) / s2 + C_ces) * (n : ℝ) ≤
        (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) := by
      have hdiv : Real.log (n : ℝ) / s2 ≤ (Real.log (N : ℝ) + 1) / s2 :=
        div_le_div_of_nonneg_right hlog_n s2_pos.le
      have hnn : 0 ≤ Real.log (N : ℝ) / s2 + 1 / s2 + C_ces := by have := s2_pos; positivity
      have hrew : (Real.log (N : ℝ) + 1) / s2 = Real.log (N : ℝ) / s2 + 1 / s2 := by ring
      exact mul_le_mul (by linarith only [hdiv, hrew]) hn_le_s1 (Nat.cast_nonneg n) hnn
    have h1_s2 : (1 / s2 : ℝ) ≤ 1 := by rw [div_le_one s2_pos]; linarith [s2_gt]
    have hK_eq : (Real.log (N : ℝ) + K_ces) / s2 + 2 =
        Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6 := by
      dsimp [K_ces]; field_simp [s2_pos.ne']; ring
    rw [hK_eq]
    have h_c_extra : s2 * |(c : ℝ)| * (n : ℝ) ≤ 2 * s2 * |(c : ℝ)| * s := by
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hn_le_2s hnn
      linarith only [this]
    have h_C2_extra : s2 * (C : ℝ) ^ 2 ≤ s2 * (C : ℝ) ^ 2 * s := by
      have hnn : 0 ≤ s2 * (C : ℝ) ^ 2 := by have := s2_pos; positivity
      nlinarith only [hnn, hs_ge2]
    have h_exp : (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s := by
      nlinarith only [hlogN_le_s, h1_s2, hCces_nn, hs_ge2]
    have h_rem : (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s + 2 * s2 * |(c : ℝ)| * s + s2 * (C : ℝ) ^ 2 * s ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6) * s := by
      nlinarith only [hs_ge2]
    linarith only [hS_neg_bd, hS_pos_bd, hces_n, h1, h_c_extra, h_C2_extra, h_exp, h_rem]
  linarith

end Sec_CesaroHelpers

section Sec_CesaroLogCost

private lemma D_integral_tel_cesaro (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (_hA : 0 ≤ A)
    (hD_ub : ∀ s : ℝ, u0 * N ≤ s → s ≤ N → Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s) :
    let D (t : ℝ) := Hsum U t - t ^ 2 / (2 * s2)
    ∫ t in H₁..N, (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 ≤
      (muLog / s2) * A + 2 * muLog + (2 * H₁ + 4) := by
  intro D
  have hN_nn : 0 ≤ N := by linarith
  have hD_cont : ContinuousOn D (Set.Icc 0 N) :=
    (Hsum_continuousOn U N hN_nn).sub ((continuous_pow 2).div_const _).continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ => D s / s ^ 2) (Set.Icc (u0 * H₁) N) := by
    refine ContinuousOn.div (hD_cont.mono (fun s hs => ⟨by nlinarith [u0_pos, hs.1], hs.2⟩))
      (continuous_pow 2).continuousOn ?_
    intro s hs; have : 0 < s := lt_of_lt_of_le (by nlinarith [u0_pos]) hs.1; positivity
  have hint_g {a b : ℝ} (ha : u0 * H₁ ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => D s / s ^ 2) volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable
  have hscale (c : ℝ) (hc : 0 < c) :
      ∫ t in H₁..N, D (c * t) / t ^ 2 = c * ∫ s in (c * H₁)..(c * N), D s / s ^ 2 := by
    have heq : (fun t : ℝ => D (c * t) / t ^ 2) = (fun t : ℝ => c ^ 2 * (D (c * t) / (c * t) ^ 2)) := by
      funext t; field_simp [hc.ne']
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s : ℝ => D s / s ^ 2) hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  have hiu := hscale u0 u0_pos
  have hiv := hscale v0 v0_pos
  have hint0 : IntervalIntegrable (fun t : ℝ => D t / t ^ 2) volume H₁ N :=
    hint_g (by nlinarith [u0_lt_one]) le_rfl hHN
  have hintu : IntervalIntegrable (fun t : ℝ => D (u0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [u0_pos, ht.1, hH₁], by nlinarith [u0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hintv : IntervalIntegrable (fun t : ℝ => D (v0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [v0_pos, ht.1, hH₁], by nlinarith [v0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hrew : (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) =
      (fun t : ℝ => D t / t ^ 2 - D (u0 * t) / t ^ 2 - D (v0 * t) / t ^ 2) := by
    funext t; ring
  rw [hrew, integral_sub (hint0.sub hintu) hintv, integral_sub hint0 hintu, hiu, hiv]
  -- Split `∫_{c H₁}^{c N} = ∫_{c H₁}^{H₁} + ∫_{H₁}^{N} - ∫_{c N}^{N}` via `integral_add_adjacent_intervals`!
  have hsplit_c (c : ℝ) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      ∫ s in (c * H₁)..(c * N), D s / s ^ 2 =
        (∫ s in (c * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) -
          (∫ s in (c * N)..N, D s / s ^ 2) := by
    have h1 := integral_add_adjacent_intervals (a := c * H₁) (b := H₁) (c := N)
      (hint_g (by nlinarith) (by linarith) (by nlinarith))
      (hint_g (by nlinarith [u0_lt_one]) le_rfl hHN)
    have h2 := integral_add_adjacent_intervals (a := c * H₁) (b := c * N) (c := N)
      (hint_g (by nlinarith) (by nlinarith [hc_le]) (by nlinarith [u0_pos, hc_ge]))
      (hint_g (by nlinarith [u0_pos, hc_ge, hHN]) le_rfl (by nlinarith [hc_le]))
    linarith
  rw [hsplit_c u0 le_rfl u0_lt_one.le,
      hsplit_c v0 (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le]
  have hcancel : (∫ s in H₁..N, D s / s ^ 2) -
      u0 * ((∫ s in (u0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (u0 * N)..N, D s / s ^ 2)) -
      v0 * ((∫ s in (v0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (v0 * N)..N, D s / s ^ 2)) =
      u0 * (∫ s in (u0 * N)..N, D s / s ^ 2) + v0 * (∫ s in (v0 * N)..N, D s / s ^ 2) -
      u0 * (∫ s in (u0 * H₁)..H₁, D s / s ^ 2) - v0 * (∫ s in (v0 * H₁)..H₁, D s / s ^ 2) := by
    linear_combination - (∫ s in H₁..N, D s / s ^ 2) * u0_add_v0
  rw [hcancel]
  -- Bound the two upper integrals `[c N, N]` using `D s ≤ (A / s2 + 2) * s`!
  have hup_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      c * (∫ s in (c * N)..N, D s / s ^ 2) ≤ (A / s2 + 2) * (- c * Real.log c) := by
    have hle : ∫ s in (c * N)..N, D s / s ^ 2 ≤ ∫ s in (c * N)..N, (A / s2 + 2) * s⁻¹ := by
      refine integral_mono_on (by nlinarith)
        (hint_g (by nlinarith [hc_ge, hHN]) le_rfl (by nlinarith))
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by nlinarith)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => (lt_of_lt_of_le (by nlinarith) hs.1).ne')))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hDu : D s ≤ (A / s2 + 2) * s := hD_ub s (by nlinarith [hc_ge, hs.1]) hs.2
      have h1 : D s / s ^ 2 ≤ ((A / s2 + 2) * s) / s ^ 2 :=
        div_le_div_of_nonneg_right hDu (sq_nonneg s)
      have h2 : ((A / s2 + 2) * s) / s ^ 2 = (A / s2 + 2) * s⁻¹ := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by nlinarith : 0 < c * N) (by linarith : 0 < N)] at hle
    have hlog : Real.log (N / (c * N)) = - Real.log c := by
      have hNpos : 0 < N := by linarith
      have : N / (c * N) = c⁻¹ := by field_simp [hc.ne', hNpos.ne']
      rw [this, Real.log_inv]
    rw [hlog] at hle
    have := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  -- Bound the two lower integrals `[c H₁, H₁]` using `- s² / (2 s2) ≤ D s` (since `Hsum U s ≥ 0`!)!
  have hlo_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      - (c * ∫ s in (c * H₁)..H₁, D s / s ^ 2) ≤ H₁ := by
    have hge : ∫ s in (c * H₁)..H₁, (- (1 / (2 * s2)) : ℝ) ≤ ∫ s in (c * H₁)..H₁, D s / s ^ 2 := by
      refine integral_mono_on (by nlinarith)
        intervalIntegrable_const
        (hint_g (by nlinarith) (by linarith) (by nlinarith))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hH_nn : 0 ≤ Hsum U s := Hsum_nonneg U hs_pos.le
      have hD_ge : - (s ^ 2 / (2 * s2)) ≤ D s := by dsimp [D]; linarith
      have h1 : (- (s ^ 2 / (2 * s2))) / s ^ 2 ≤ D s / s ^ 2 :=
        div_le_div_of_nonneg_right hD_ge (sq_nonneg s)
      have h2 : (- (s ^ 2 / (2 * s2))) / s ^ 2 = - (1 / (2 * s2)) := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    have h1 : c * ((H₁ - c * H₁) * (1 / (2 * s2))) ≤ H₁ := by
      have h12 : 1 / (2 * s2) ≤ 1 := by
        rw [div_le_one (by linarith [s2_pos])]; linarith [s2_gt]
      have hsub : 0 ≤ H₁ - c * H₁ := by nlinarith
      have hstep1 : (H₁ - c * H₁) * (1 / (2 * s2)) ≤ H₁ - c * H₁ := by nlinarith
      nlinarith
    linarith
  have hu_up := hup_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_up := hup_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hu_lo := hlo_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_lo := hlo_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hmu_eq : (A / s2 + 2) * (- u0 * Real.log u0) + (A / s2 + 2) * (- v0 * Real.log v0) =
      (muLog / s2) * A + 2 * muLog := by unfold muLog; ring
  linarith

theorem least_omission_log_cost_cesaro {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) → Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s) →
        (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
            else 0) + K := by
  intro J C U h
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ h i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hle, hV⟩ := hleft (c - (k : ℤ)) (by omega)
      have habs := abs_le.mp hle
      let i : ℕ := (n + (c - (k : ℤ))).toNat
      have hi_int : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := by dsimp [i]; omega
      have hi_le : i ≤ 2 * n := by omega
      have hr_eq : r i = n := by
        have ha_eq : a (n * n + i) = v := by
          have hV' := hV; unfold V at hV'
          have heq : ((n : ℤ) ^ 2 + (n : ℤ) + (c - (k : ℤ))).toNat = n * n + i := by
            rw [sq]; omega
          rw [heq] at hV'; exact hV'
        exact actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      refine ⟨i, fun _ => ⟨?_, ?_⟩⟩
      · dsimp [U, J, C]; omega
      · dsimp [h, J, C]; omega
    · exact ⟨0, fun h1 => False.elim (hk h1)⟩
  choose invH hinvH using hsurj
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x + J
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
  have hM_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + h i₁ = i₂ + h i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U, h] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M x ↔ ∃ i, U i ∧ i + h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  have hY_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + 2 * h i₁ = i₂ + 2 * h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U, h] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  obtain ⟨H₁, q₀, z₀, hq₀, hline⟩ := single_omission_real_line r hr c mc
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hD_ub => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  -- Pointwise master inequality on `[H₀, N]`:
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 ≤
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_H1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := by
      have : ⌊t⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono ht.2
      rwa [Nat.floor_natCast] at this
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U M h invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U Y h invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL : Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hcore : (1 / 2 : ℝ) * t + (z₀ : ℝ) ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, hq1, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  -- Integrate `hpt` over `[H₀, N]`:
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  -- Compute LHS integral exactly: `(1/2) * log(N / H₀) + z₀ * (1/H₀ - 1/N)`
  have hlhs_eval : (1 / 2 : ℝ) * Real.log (N : ℝ) - (1 / 2 : ℝ) * Real.log (H₀ : ℝ) - |(z₀ : ℝ)| ≤
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 := by
    have hrew : (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) =
        (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹ + (z₀ : ℝ) * t ^ (-2 : ℤ)) := by
      funext t; by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [zpow_neg, zpow_two]; field_simp [ht0]
    rw [hrew]
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    have hi2 : IntervalIntegrable (fun t : ℝ => (z₀ : ℝ) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)]
    have hlog : Real.log ((N : ℝ) / (H₀ : ℝ)) = Real.log (N : ℝ) - Real.log (H₀ : ℝ) :=
      Real.log_div hN_pos.ne' hH₀_pos.ne'
    have hinv_bd : (0 : ℝ) ≤ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ∧ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ 1 := by
      constructor
      · have := inv_anti₀ hH₀_pos hHN; linarith
      · have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
        have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        linarith
    have hz_eval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
        (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      norm_num [zpow_neg_one]; ring
    rw [hlog, hz_eval]
    have hab := abs_le.mp (le_refl |(z₀ : ℝ)|)
    nlinarith [hinv_bd.1, hinv_bd.2, hab.1, hab.2]
  -- Bound the `D` integral by `D_integral_tel`:
  have hD_bd := D_integral_tel_cesaro U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hD_ub
  -- Bound the triangle sum integral term-by-term!
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
        else 0) + (if U 0 then 3 * (h 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    -- Any `i ∈ (range N_big).filter U \ Active` has `i ≥ N` and `h i > N`, hence zero integral!
    have hsplit : ∑ i ∈ (range N_big).filter U,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h i := by
        by_contra! hle
        have hh1 : 1 ≤ h i := hh_pos i hUi
        have hinv_eq : invH (h i) = i := hh_inj _ _ (hinvH (h i) hh1).1 hUi (hinvH (h i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) +
        (if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) := by
      have hUi : U i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤
            (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri
            rw [max_eq_right ha]
            have h1 : a + b ≤ max 0 (a + b) := le_max_right _ _
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) ≤ (h 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ)) ≤ 2 * (h 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤ (3 * (h 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h 0 : ℝ)) / t ^ 2 = (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) ≤
        if U 0 then 3 * (h 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

end Sec_CesaroLogCost

section Sec_CesaroMain

/-- **UNCONDITIONAL CESÀRO + TWO-SIDED `Φ`-ENERGY REFUTATION FOR ANY `v ≥ 1`**:
Refutes any least omitted column `c` for any `v ≥ 1` using ONLY:
1. Shift-free Cesàro-average one-sided early bound (`∑_{i < s, i < r i} max 0 (√2(r i - i) - i) ≤ (log s / √2 + C_ces) * s`),
2. Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy (`o(log M)` along arbitrarily large `M`). -/
theorem least_omission_cesaro_phi_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ) (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (hphi_small : ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
          (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
      (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
        ε * Real.log (M : ℝ)) :
    False := by
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  obtain ⟨invH, K0, H₀, hinvH, hmaster⟩ := least_omission_log_cost_cesaro r hr c mc hleft
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  have hD_ub_all := D_upper_from_cesaro r hr c C_ces hCces_nn hces
  let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
  have hKces_nn : 0 ≤ K_ces := by dsimp [K_ces]; have := s2_pos; positivity
  let K_cut : ℕ := max g₀ (20 * c.natAbs + 1) + c.natAbs + 1
  let K_small : ℝ := ∑ i ∈ (Icc 1 K_cut).image invH,
    if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0
  have hKsmall_nn : 0 ≤ K_small := by
    apply sum_nonneg; intro i _; split_ifs with hi
    · exact Phi_nonneg (div_pos (by exact_mod_cast hi) (mul_pos s2_pos (by
        have : 1 ≤ h i := by
          obtain ⟨k, hk, rfl⟩ := mem_image.mp ‹_›
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          exact hh_pos _ (hinvH k hk1).1
        exact_mod_cast this)))
    · exact le_rfl
  let K_tot : ℝ := (muLog / s2) * K_ces + K_small + 200 * (c : ℝ) ^ 2 + 1 + K0
  let N_min : ℕ := max (max H₀ 10) (max (c.natAbs + 1) (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1))
  obtain ⟨M, hM_ge, hM_phi⟩ := hphi_small (1 / 500 : ℝ) (by norm_num) (N_min + c.natAbs)
  let N : ℕ := M - c.natAbs
  have hN_ge : N_min ≤ N := by dsimp [N]; omega
  have hN_H0 : H₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_c : c.natAbs + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hM_eq : M = N + c.natAbs := by
    dsimp [N]
    exact (Nat.sub_add_cancel (le_trans (Nat.le_add_left c.natAbs N_min) hM_ge)).symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hA_nn : 0 ≤ Real.log (N : ℝ) + K_ces := add_nonneg hlogN_nn hKces_nn
  have hmain := hmaster N (Real.log (N : ℝ) + K_ces) hN_H0 hA_nn
    (fun s hs_lo hs_hi => hD_ub_all N s hN_10 hs_lo hs_hi)
  -- Bound the truncated `Φ`-sum over `Active = (range N).filter U ∪ (Icc 1 N).image invH`!
  let Active : Finset ℕ := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with h1 | h2
    · exact (mem_filter.mp h1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let SmallK := Active.filter (fun i => h i < K_cut)
  let BigK := Active.filter (fun i => K_cut ≤ h i)
  have hpart1 : Active = SmallK ∪ BigK := by
    ext i; simp only [SmallK, BigK, mem_filter, mem_union]
    by_cases hk : h i < K_cut
    · simp [hk]
    · simp [hk, show K_cut ≤ h i by omega]
  have hdisj1 : Disjoint SmallK BigK := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hSmall_bd : (∑ i ∈ SmallK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤ K_small := by
    have hsub : SmallK ⊆ (Icc 1 K_cut).image invH := by
      intro i hi
      have hUi := hAct_U i (mem_filter.mp hi).1
      have hhi1 := hh_pos i hUi
      have hhilt := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hhi1, le_of_lt hhilt⟩, hinv_eq i hUi⟩
    calc (∑ i ∈ SmallK, if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0)
        ≤ ∑ i ∈ SmallK, (if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0) := by
          apply sum_le_sum; intro i hi; split_ifs with hi1
          · exact Phi_zcut_le_Phi hi1 (hh_pos i (hAct_U i (mem_filter.mp hi).1))
          · exact le_rfl
      _ ≤ K_small := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _; split_ifs with hi1
          · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
            exact Phi_nonneg (div_pos (by exact_mod_cast hi1)
              (mul_pos s2_pos (by exact_mod_cast hh_pos _ (hinvH k (mem_Icc.mp hk).1).1)))
          · exact le_rfl
  -- Bound `BigK`: split `BigK` into `BigK1 = {i ∈ BigK | 1 ≤ i}` then `i < N` vs `N ≤ i`!
  let BigK1 := BigK.filter (fun i => 1 ≤ i)
  have hBig_eq : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) =
      ∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) :=
    (Finset.sum_filter (fun i => 1 ≤ i) _).symm
  have hBig_pt (i : ℕ) (hi : i ∈ BigK1) :
      Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) +
          100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2 := by
    have hi1 : 1 ≤ i := (mem_filter.mp hi).2
    have hBig_m := (mem_filter.mp hi).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hhi_abs : 20 * c.natAbs ≤ h i := by dsimp [K_cut] at hK_le; omega
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    have hg1 : 1 ≤ r i - i := by omega
    have hg_int : ((r i - i : ℕ) : ℤ) = ((h i : ℕ) : ℤ) - c := by
      dsimp [h, U, J, C] at hUi ⊢; omega
    exact (Phi_zcut_le_Phi hi1 (hh_pos i hUi)).trans (phi_shift_free_two_sided hi1 hg1 hhi_abs hg_int)
  have hBig_tail : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) ≤ 200 * (c : ℝ) ^ 2 := by
    let Mh : ℕ := BigK1.sup h
    have himg : BigK1.image h ⊆ Icc 2 Mh := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hK_le : K_cut ≤ h i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hge2 : 2 ≤ h i := by dsimp [K_cut] at hK_le; omega
      exact mem_Icc.mpr ⟨hge2, le_sup (f := h) hi⟩
    have hrew : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) =
        100 * (c : ℝ) ^ 2 * ∑ k ∈ BigK1.image h, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [sum_image (fun i₁ h₁ i₂ h₂ heq =>
        hh_inj i₁ i₂ (hAct_U i₁ (mem_filter.mp (mem_filter.mp h₁).1).1)
          (hAct_U i₂ (mem_filter.mp (mem_filter.mp h₂).1).1) heq), mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [hrew]
    have hsub_le := sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ)))
    have h2 := sum_inv_sq_le Mh
    have hinv_nn : (0 : ℝ) ≤ 1 / ((max 1 Mh : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (c : ℝ), hsub_le, h2, hinv_nn]
  -- Split `BigK1` into `BigK_lt` (`i < N`) and `BigK_ge` (`N ≤ i`, hence `h i ≤ N`)!
  let BigK_lt := BigK1.filter (fun i => i < N)
  let BigK_ge := BigK1.filter (fun i => ¬ (i < N))
  have hpart2 : BigK1 = BigK_lt ∪ BigK_ge := by
    ext i; simp only [BigK_lt, BigK_ge, mem_filter, mem_union]; tauto
  have hdisj2 : Disjoint BigK_lt BigK_ge := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hlog_nn (g i : ℕ) : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg; have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hlt_bd : (∑ i ∈ BigK_lt,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hlog_nn _ _)
    intro i hi
    have hi_lt : i < N := (mem_filter.mp hi).2
    have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi1, hilt_r⟩
  have hge_bd : (∑ i ∈ BigK_ge,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
    have hx_eq (i : ℕ) (hi : i ∈ BigK_ge) : x (r i - i) = i := by
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hUi := hAct_U i (mem_filter.mp hBig_m).1
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hV := hx (r i - i) hg_ge
      have ha_x : a ((x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i)) = v := by
        unfold V at hV
        have heq : (((x (r i - i) + (r i - i) : ℕ) : ℤ) ^ 2 + ((x (r i - i) + (r i - i) : ℕ) : ℤ) +
            -((r i - i : ℕ) : ℤ)).toNat =
            (x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i) := by
          rw [sq]; omega
        rwa [heq] at hV
      have hr_x : r (x (r i - i)) = x (r i - i) + (r i - i) :=
        actual_left_injective (hr (x (r i - i))).1 (by omega) ((hr (x (r i - i))).2.trans ha_x.symm)
      have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      exact projection_inj_Y r hr (x (r i - i)) i (Or.inl (by omega))
    have hinj : Set.InjOn (fun i => r i - i) ↑BigK_ge := by
      intro i₁ h₁ i₂ h₂ heq
      dsimp only at heq
      rw [← hx_eq i₁ h₁, ← hx_eq i₂ h₂, heq]
    have himg : BigK_ge.image (fun i => r i - i) ⊆ (Icc g₀ M).filter (fun g => 1 ≤ x g) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have hnlt : ¬ (i < N) := (mem_filter.mp hi).2
      have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hAct_m := (mem_filter.mp hBig_m).1
      have hUi := hAct_U i hAct_m
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hh_le_N : h i ≤ N := by
        rcases mem_union.mp hAct_m with h1 | h2
        · exact (hnlt (mem_range.mp (mem_filter.mp h1).1)).elim
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
          have hkeq : h (invH k) = k := (hinvH k (mem_Icc.mp hk).1).2
          rw [hkeq]
          exact (mem_Icc.mp hk).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hg_le : r i - i ≤ M := by dsimp [h, U, J, C] at hUi hh_le_N ⊢; omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_ge, hg_le⟩, ?_⟩
      rw [hx_eq i hi]; exact hi1
    calc (∑ i ∈ BigK_ge,
            Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))))
        = ∑ i ∈ BigK_ge,
            Real.log (1 + ((x (r i - i) : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
              (((r i - i : ℕ) : ℝ) * (x (r i - i) : ℝ))) := by
          apply sum_congr rfl; intro i hi; rw [hx_eq i hi]
      _ = ∑ g ∈ BigK_ge.image (fun i => r i - i),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
          rw [sum_image hinj]
      _ ≤ ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg himg (fun g _ _ => hlog_nn _ _)
  have hBig_bd : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (1 / 500 : ℝ) * Real.log (M : ℝ) + 200 * (c : ℝ) ^ 2 := by
    rw [hBig_eq]
    have h1 : (∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))) ≤
        (∑ i ∈ BigK1, Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) := by
      rw [← sum_add_distrib]; exact sum_le_sum hBig_pt
    have hsplit_log : (∑ i ∈ BigK1,
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) =
        (∑ i ∈ BigK_lt,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK_ge,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) := by
      rw [hpart2, sum_union hdisj2]
    linarith [h1, hsplit_log, hlt_bd, hge_bd, hM_phi, hBig_tail]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show M ≤ 2 * N by omega)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_small + (1 / 500 : ℝ) * Real.log (N : ℝ) + 200 * (c : ℝ) ^ 2 + 1 := by
    rw [hpart1, sum_union hdisj1]
    linarith [hSmall_bd, hBig_bd, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hlogN_big : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
      have hceil : ⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
      have hceilR : (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (Real.exp (200 * (|K_tot| + 1)))]
    rw [Real.lt_log_iff_exp_lt hN_pos]; exact h1
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  dsimp [K_tot] at hlogN_big hK_le ⊢
  linarith [hmain, hphi_tot, hmu_log, hlogN_big, hK_le, abs_nonneg K_tot]

end Sec_CesaroMain



section Sec_CesaroPhiUnified

/-- Hypothesis 1 (Shift-Free Cesàro-Average One-Sided Early Bound — no pointwise bound required!):
For every `v >= 1` whose smaller values `w < v` cover every column, for the `v`-rays `r`,
there exists `C : ℝ` such that for every `s >= 2`, the cumulative early excess over negative-column
occurrences with left ray `< s` satisfies
`∑_{i < s, i < r i} max 0 (√2 * (r i - i) - i) <= (log s / √2 + C) * s`. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∃ C : ℝ, ∀ s : ℕ, 2 ≤ s →
    (∑ i ∈ (range s).filter (fun i => i < r i),
      max 0 (Real.sqrt 2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
      (Real.log (s : ℝ) / Real.sqrt 2 + C) * (s : ℝ)

/-- Hypothesis 2 (Constant-Free, Shift-Free, Upper-Slope-Free Two-Sided Logarithmic `Φ`-Energy):
For every `v >= 1` whose smaller values `w < v` cover every column, for the `v`-rays `r`, every `g₀ : ℕ`,
and every negative-column sequence `x : ℕ → ℕ` with `V (x g + g) (-g) = v` for all `g >= g₀`,
the combined two-sided logarithmic `Φ`-energy is `o(log M)` along arbitrarily large `M`
(no worst-case upper slope `x(g) <= (1 + δ) √2 g` and no fixed numerical threshold required). -/
def H2 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
      Real.log (1 + ((i : ℝ) - Real.sqrt 2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
        (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
    (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
      Real.log (1 + ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
      ε * Real.log (M : ℝ)

/-- Unconditional Cesàro + two-sided `Φ`-energy refutation exported for downstream references. -/
theorem unified_cesaro_phi_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (Real.sqrt 2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / Real.sqrt 2 + C_ces) * (s : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ) (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (hphi_small : ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - Real.sqrt 2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
          (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
      (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
        ε * Real.log (M : ℝ)) :
    False :=
  least_omission_cesaro_phi_refuted r hr c mc hleft C_ces hCces_nn hces g₀ x hx hphi_small

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1.H2 := by
  intro h₁ h₂
  have all_cols : ∀ v : ℕ, ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c = v := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hv0 : v = 0
      · subst hv0; exact all_zero_columns_Q
      have hv1 : 1 ≤ v := by omega
      intro c₀
      by_contra hmiss0
      have hleast : ∃ c : ℤ, (¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) ∧
          (∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) := by
        by_cases hall : ∀ t : ℤ, t < c₀ → ∃ n : ℕ, |t| ≤ n ∧ V n t = v
        · exact ⟨c₀, hmiss0, hall⟩
        · push Not at hall
          obtain ⟨c₁, hc₁_lt, hmiss1⟩ := hall
          have hmiss1' : ¬ ∃ n : ℕ, |c₁| ≤ n ∧ V n c₁ = v := by
            rintro ⟨n, h1, h2⟩; exact hmiss1 n h1 h2
          refine ⟨c₁, hmiss1', fun t ht => ?_⟩
          exact (three_columns_Y v t c₁ c₀ ht hc₁_lt).resolve_right (not_or.mpr ⟨hmiss1', hmiss0⟩)
      obtain ⟨c, mc, hleft⟩ := hleast
      choose r hr using fun i => actual_left_rays i v
      obtain ⟨C_raw, hces_raw⟩ := h₁ v hv1 ih r hr
      let C_ces : ℝ := max 0 C_raw
      have hCces_nn : 0 ≤ C_ces := le_max_left 0 C_raw
      have hces : ∀ s : ℕ, 2 ≤ s →
          (∑ i ∈ (range s).filter (fun i => i < r i),
            max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
            (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ) := by
        intro s hs
        have h1 := hces_raw s hs
        have hle : C_raw ≤ C_ces := le_max_right 0 C_raw
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        dsimp [s2]; nlinarith
      let g₀ : ℕ := (-c).toNat + 1
      have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
        by_cases hg : g₀ ≤ g
        · have hlt_c : -(g : ℤ) < c := by dsimp [g₀] at hg; omega
          obtain ⟨n, hle, hV⟩ := hleft (-(g : ℤ)) hlt_c
          have hg_le_n : g ≤ n := by have habs := abs_le.mp hle; omega
          refine ⟨n - g, fun _ => ?_⟩
          rwa [Nat.sub_add_cancel hg_le_n]
        · exact ⟨0, fun h => False.elim (hg h)⟩
      choose x hx using hx_ex
      have hphi_small := h₂ v hv1 ih r hr g₀ x hx
      exact least_omission_cesaro_phi_refuted r hr c mc hleft C_ces hCces_nn hces g₀ x hx hphi_small
  exact ⟨fun c v _ => all_cols v c, fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
    fun s hs => (actual_left_diagonals s hs).2.2⟩

end Sec_CesaroPhiUnified

end OMA.R_oeis_a286297_R1_H2_R6
