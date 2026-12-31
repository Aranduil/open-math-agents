import OMAStatements.S_oeis_a384618
import Mathlib

/-!
# A finite window discrepancy estimate for the prime gap quotient

Source: https://oeis.org/A384618. Move a window one cell to the left or
right while keeping its length fixed. Only two signed sums of changes
in the empty-window counts are needed in each direction. The argument
does not assume a distribution function or independence of the gaps.
For a given accuracy the number of windows stays bounded as x grows.
-/

namespace OMA.R_oeis_a384618_R2

open OMA.S_oeis_a384618 Filter Finset
open scoped Topology

private def windows (S : Finset ℕ) (b c : ℕ → ℕ) (w i j : ℕ) : ℤ :=
  ∑ p ∈ S, if i*w < b p ∧ j*w < c p then 1 else 0

private def tailCount (S : Finset ℕ) (b c : ℕ → ℕ) (w i : ℕ) : ℤ :=
  ∑ p ∈ S, if i*w < b p ∧ 2*b p < c p then 1 else 0

private def loss (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := F i j - F i (j+1)

private def slide (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := F i (j+1) - F (i+1) j

private def cost (F : ℕ → ℕ → ℤ) (N : ℕ) : ℤ :=
  F N (2*N) + loss F 0 0 + |∑ i ∈ range N, (slide F i (2*i) - slide F i (2*i+2))| +
    |∑ i ∈ range N, (slide F i (2*i) + slide F i (2*i+1))|

private def centers (x : ℕ) := (Nat.primesLE x).filter (fun p => 3 ≤ p)

private noncomputable def err (x w N : ℕ) : ℤ :=
  cost (windows (centers x) gapBefore gapAfter w) N +
  cost (windows (centers x) gapAfter gapBefore w) N

/-- A finite inequality for arbitrary pairs, in one orientation. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (b c : ℕ → ℕ) (N w : ℕ),
    (∀ p ∈ S, 0 < b p ∧ 0 < c p) →
    |3 * tailCount S b c w 0 - (S.card : ℤ)| ≤ 3 * cost (windows S b c w) N

/-- For each tolerance choose a fixed number of cells. The mesh w may
vary with x. The cost charges both extreme tails and two signed slide
sums, with cancellation allowed across the cells. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ x : ℕ in atTop,
  ∃ w : ℕ, 0 < w ∧ (err x w N : ℝ) ≤ ε * Nat.primeCounting x

variable {S : Finset ℕ} {b c : ℕ → ℕ} {w N : ℕ}

/-- The tail decrement is squeezed between the two horizontal strips. -/
private lemma strips (S : Finset ℕ) (b c : ℕ → ℕ) (w i : ℕ) :
    let F := windows S b c w
    let R := tailCount S b c w i - tailCount S b c w (i+1)
    F i (2*i+2) - F (i+1) (2*i+2) ≤ R ∧ R ≤ F i (2*i) - F (i+1) (2*i) := by
  dsimp only [windows,tailCount]
  simp only [← sum_sub_distrib]
  have h : (2*i+2)*w = 2*((i+1)*w) := by ring
  have h' : 2*i*w = 2*(i*w) := by ring
  constructor <;> apply sum_le_sum <;> intro p _ <;> split_ifs <;> omega

/-- A vertical strip narrows as the left radius increases. For fixed
left radius, the second strip need not be smaller than the first. -/
private lemma narrow (S : Finset ℕ) (b c : ℕ → ℕ) (w i j : ℕ) :
    loss (windows S b c w) (i+1) j ≤ loss (windows S b c w) i j := by
  simp only [loss,windows,← sum_sub_distrib]
  have h : i*w ≤ (i+1)*w := Nat.mul_le_mul_right w (Nat.le_succ i)
  have h' : j*w ≤ (j+1)*w := Nat.mul_le_mul_right w (Nat.le_succ j)
  apply sum_le_sum
  intro p _
  split_ifs <;> omega

private lemma across (S : Finset ℕ) (b c : ℕ → ℕ) (w i j : ℕ) :
    let F := windows S b c w
    F i (j+1) - F (i+1) (j+1) ≤ F i j - F (i+1) j := by
  have h := narrow S b c w i j
  unfold loss at h
  dsimp only
  omega

private lemma cell (S : Finset ℕ) (b c : ℕ → ℕ) (w i : ℕ) :
    let F := windows S b c w
    let Q := tailCount S b c w
    let j := 2*i
    |3*(Q i - Q (i+1)) - (F i j - F (i+1) (j+2)) -
      (slide F i j + slide F i (j+1))| ≤
      3*(loss F i j - loss F (i+1) (j+2) + (slide F i j - slide F i (j+2))) := by
  have h1 := across S b c w i (2*i)
  have h2 := across S b c w i (2*i+1)
  have h3 := narrow S b c w i (2*i+2)
  have hr := strips S b c w i
  dsimp only [loss,slide] at *
  simp only [show 2*i+1+1 = 2*i+2 by omega] at *
  rw [abs_le]
  constructor <;> omega

private lemma cumulate (S : Finset ℕ) (b c : ℕ → ℕ) (w N : ℕ) :
    let F := windows S b c w
    let Q := tailCount S b c w
    |3*(Q 0 - Q N) - (F 0 0 - F N (2*N)) -
      ∑ i ∈ range N, (slide F i (2*i) + slide F i (2*i+1))| ≤
      3*(loss F 0 0 - loss F N (2*N) +
        ∑ i ∈ range N, (slide F i (2*i) - slide F i (2*i+2))) := by
  dsimp only
  induction N with
  | zero => simp
  | succ N ih =>
    have h := cell S b c w N
    dsimp only at h
    rw [sum_range_succ,sum_range_succ,show 2*(N+1) = 2*N+2 by omega]
    rw [abs_le] at ih h ⊢
    constructor <;> omega

theorem H1_holds : H1 := by
  intro S b c N w h
  have top : windows S b c w 0 0 = S.card := by
    unfold windows
    rw [sum_boole,filter_true_of_mem]
    intro p hp
    simpa only [zero_mul] using (h p hp)
  have tail : 0 ≤ tailCount S b c w N := by
    unfold tailCount
    exact sum_nonneg (fun p _ => by split_ifs <;> omega)
  have incl : tailCount S b c w N ≤ windows S b c w N (2*N) := by
    unfold tailCount windows
    rw [show 2*N*w = 2*(N*w) by ring]
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  have mon : windows S b c w N (2*N+1) ≤ windows S b c w N (2*N) := by
    have hmul : 2*N*w ≤ (2*N+1)*w := Nat.mul_le_mul_right w (by omega)
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  have e := cumulate S b c w N
  dsimp only [loss] at e
  rw [top] at e
  unfold cost loss
  rw [top]
  rw [abs_le] at e ⊢
  simp only [abs_eq_max_neg]
  constructor <;> omega

private lemma gaps {x p : ℕ} (hp : p ∈ centers x) :
    0 < gapBefore p ∧ 0 < gapAfter p ∧ gapBefore p ≤ x := by
  obtain ⟨h,hp3⟩ := mem_filter.mp hp
  have hx := (Nat.mem_primesLE.mp h).1
  have hn : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,hq,hprime⟩
  have ha := (Nat.sInf_mem hn).1
  have hb := Nat.findGreatest_le (P := Nat.Prime) (p-1)
  unfold gapBefore gapAfter
  omega

private lemma centers_card {x : ℕ} (hx : 2 ≤ x) :
    (centers x).card + 1 = Nat.primeCounting x := by
  have e : centers x = (Nat.primesLE x).erase 2 := by
    ext p
    simp only [centers,mem_filter,Nat.mem_primesLE,mem_erase]
    constructor
    · rintro ⟨h,h3⟩
      exact ⟨by omega,h⟩
    · rintro ⟨hne,h,hp⟩
      have := hp.two_le
      exact ⟨⟨h,hp⟩,by omega⟩
  rw [e,card_erase_add_one (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩),
    Nat.primesLE_eq_filter_range,← Nat.count_eq_card_filter_range]
  rfl

open Classical in
private lemma partition (x : ℕ) (w : ℕ) :
    (Nat.count P (x+1) : ℤ) =
      tailCount (centers x) gapBefore gapAfter w 0 +
      tailCount (centers x) gapAfter gapBefore w 0 := by
  have eq : (range (x+1)).filter P =
      (centers x).filter (fun p => 2 * min (gapBefore p) (gapAfter p) <
        max (gapBefore p) (gapAfter p)) := by
    ext p
    simp only [P,centers,Nat.primesLE_eq_filter_range,mem_filter,and_assoc]
  rw [Nat.count_eq_card_filter_range,eq,← sum_boole]
  unfold tailCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have h := gaps hp
  simp only [zero_mul]
  split_ifs <;> omega

open Classical in
theorem discrepancy (h1 : H1) (N w : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    |3*(Nat.count P (x+1) : ℤ) - 2*(Nat.primeCounting x : ℤ)| ≤ 3*err x w N + 2 := by
  have h := h1 (centers x) gapBefore gapAfter N w (by
    intro p hp
    obtain ⟨hb,ha,_⟩ := gaps hp
    exact ⟨hb,ha⟩)
  have h' := h1 (centers x) gapAfter gapBefore N w (by
    intro p hp
    obtain ⟨hb,ha,_⟩ := gaps hp
    exact ⟨ha,hb⟩)
  rw [partition x w,← centers_card hx]
  unfold err
  rw [abs_le] at h h' ⊢
  constructor <;> omega

open Classical in
private lemma prefixLimit (h1 : H1) (h2 : H2) :
    Tendsto (fun x : ℕ => (Nat.count P (x+1) : ℝ) / Nat.primeCounting x)
      atTop (𝓝 (2/3 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := h2 (ε/2) (by linarith)
  have lg := (tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [eventually_ge_atTop (2 : ℕ),hN,lg.eventually (eventually_gt_atTop (2/ε))]
    with x hx hmesh hbig
  obtain ⟨w,_,he'⟩ := hmesh
  change 2/ε < (Nat.primeCounting x : ℝ) at hbig
  have hp : 0 < (Nat.primeCounting x : ℝ) := by rw [← centers_card hx];positivity
  have hh : |3*(Nat.count P (x+1) : ℝ) - 2*(Nat.primeCounting x : ℝ)| ≤
      3*(err x w N : ℝ) + 2 := by exact_mod_cast discrepancy h1 N w hx
  rw [abs_le] at hh
  rw [div_lt_iff₀ he] at hbig
  rw [Real.dist_eq,abs_lt]
  constructor <;> field_simp <;> linarith

/-- A convenient sufficient condition for the discrepancy bound. If the
limiting empty-window frequency depends only on total length, the two
signed corrections vanish. This uses only finitely many limits. -/
private lemma radialCost (F : ℕ → ℕ → ℕ → ℤ) (g : ℕ → ℝ) (N : ℕ)
    (h : ∀ i j, i+j ≤ 3*N+1 →
      Tendsto (fun x : ℕ => (F x i j : ℝ) / Nat.primeCounting x) atTop (𝓝 (g (i+j)))) :
    Tendsto (fun x : ℕ => (cost (F x) N : ℝ) / Nat.primeCounting x)
      atTop (𝓝 (g (3*N) + (g 0 - g 1))) := by
  have shift (i j : ℕ) (hij : i+j ≤ 3*N) :
      Tendsto (fun x : ℕ => (slide (F x) i j : ℝ) / Nat.primeCounting x) atTop (𝓝 0) := by
    have a := (h i (j+1) (by omega)).sub (h (i+1) j (by omega))
    rw [show i+(j+1) = i+1+j by omega, sub_self] at a
    simpa only [slide,Int.cast_sub,sub_div] using a
  have hd : Tendsto (fun x : ℕ => ∑ i ∈ range N,
      ((slide (F x) i (2*i) : ℝ) - slide (F x) i (2*i+2)) / Nat.primeCounting x)
      atTop (𝓝 (∑ _i ∈ range N, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i hi
    have := mem_range.mp hi
    simpa only [sub_div, sub_zero] using
      (shift i (2*i) (by omega)).sub (shift i (2*i+2) (by omega))
  have hs : Tendsto (fun x : ℕ => ∑ i ∈ range N,
      ((slide (F x) i (2*i) : ℝ) + slide (F x) i (2*i+1)) / Nat.primeCounting x)
      atTop (𝓝 (∑ _i ∈ range N, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i hi
    have := mem_range.mp hi
    simpa only [add_div, add_zero] using
      (shift i (2*i) (by omega)).add (shift i (2*i+1) (by omega))
  have ht := h N (2*N) (by omega)
  rw [show N+2*N = 3*N by omega] at ht
  have hu := (h 0 0 (by omega)).sub (h 0 1 (by omega))
  have ans := ((ht.add hu).add hd.abs).add hs.abs
  simp only [sum_const_zero,abs_zero,add_zero,abs_div,← Finset.sum_div,
    Nat.abs_cast] at ans
  simpa only [cost,loss,Int.cast_add,Int.cast_sub,Int.cast_abs,Int.cast_sum,
    add_div,sub_div] using ans

/-- For each accuracy a radial profile on a finite grid suffices.
There is no requirement that the profiles on different grids coincide. -/
theorem radial_suffices (hyp : ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℝ), (∀ x, 0 < w x) ∧
      g (3*N) + (g 0 - g 1) < ε ∧
      ∀ i j, i+j ≤ 3*N+1 →
        Tendsto (fun x : ℕ =>
          (windows (centers x) gapBefore gapAfter (w x) i j : ℝ) /
            Nat.primeCounting x) atTop (𝓝 (g (i+j)))) : H2 := by
  intro ε he
  obtain ⟨N,w,g,hw,hg,h⟩ := hyp (ε/2) (by linarith)
  let A := fun x => windows (centers x) gapBefore gapAfter (w x)
  let B := fun x => windows (centers x) gapAfter gapBefore (w x)
  have ha := radialCost A g N h
  have hb := radialCost B g N (by
    intro i j hij
    have eq : ∀ x, B x i j = A x j i := by
      intro x
      simp only [A,B,windows,and_comm]
    simp_rw [eq]
    rw [add_comm i j]
    exact h j i (by omega))
  have he' : Tendsto (fun x : ℕ => (err x (w x) N : ℝ) / Nat.primeCounting x)
      atTop (𝓝 ((g (3*N) + (g 0 - g 1)) + (g (3*N) + (g 0 - g 1)))) := by
    simpa only [err,Int.cast_add,add_div,A,B] using ha.add hb
  refine ⟨N,?_⟩
  filter_upwards [he'.eventually (gt_mem_nhds (show _ < ε by linarith)),
    eventually_ge_atTop (2 : ℕ)] with x hx hx2
  have hp : 0 < (Nat.primeCounting x : ℝ) := by rw [← centers_card hx2];positivity
  exact ⟨w x, hw x, (div_le_iff₀ hp).mp (le_of_lt hx)⟩

/- Pass from prefix density to the one-based enumeration, as in the
rank argument of #259537. Positivity forces the count to be unbounded. -/
open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384618.main := by
  intro h1 h2
  have h := prefixLimit h1 h2
  have hInf : {p | P p}.Infinite := by
    intro hf
    have upper := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hf.toFinset.card : ℝ)).comp
      Nat.tendsto_primeCounting
    have bad : (2/3 : ℝ) ≤ 0 := by
      apply le_of_tendsto_of_tendsto' h upper
      intro x
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf (x+1))
        (Nat.cast_nonneg _)
    norm_num at bad
  have ha : Tendsto a atTop atTop :=
    (Nat.nth_strictMono hInf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (h.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Function.comp_apply,a,Nat.count_nth_succ_of_infinite hInf,Nat.sub_add_cancel hn]

end OMA.R_oeis_a384618_R2
